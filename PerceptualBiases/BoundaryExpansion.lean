import PerceptualBiases.TruncatedMoments

/-! # The general boundary expansion (main Theorem 3)

Keep the effective boundary distance D fixed: an observation y+σz sees a
posterior cutoff at d=D-z. For inverse encoding G, the normalized stimulus
is [G(y+σ(z+w))-G(y)]/σ. The unnormalized posterior in w is proportional to
Q(y+σ(z+w)) exp(-w²/2), w≤d, with Q=(prior ∘ G)·G′ for increasing G.
-/

noncomputable section
open Real MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace PerceptualBiases.Boundary

def boundaryScore (n : ℕ) (r : ℝ → ℝ) (X W : ℝ → ℝ → ℝ) (h w : ℝ) :=
  (r h-X h w)^(2*n+1)*W h w*bell w

/-- Differentiating the expected even-power loss at a minimizing decision
gives the truncated score equation. The moment bound dominates the
derivative in a unit neighborhood of the decision. -/
theorem balance_of_bayes_action (n : ℕ) (d a : ℝ) (X W : ℝ → ℝ)
    (hX : Measurable X) (hW : Measurable W)
    (hopt : ∀ b, (∫ w in Iic d, (a-X w)^(2*n+2)*W w*bell w) ≤
      ∫ w in Iic d, (b-X w)^(2*n+2)*W w*bell w)
    (hi : IntegrableOn (fun w => (a-X w)^(2*n+2)*W w*bell w) (Iic d))
    (hbound : IntegrableOn (fun w => (2*n+2:ℝ)*(|a-X w|+1)^(2*n+1)*|W w*bell w|) (Iic d)) :
    (∫ w in Iic d, (a-X w)^(2*n+1)*W w*bell w) = 0 := by
  let k := 2*n+1
  have hb : Measurable bell := (show Continuous bell by unfold bell; fun_prop).measurable
  let F := fun (b w : ℝ) => (b-X w)^(k+1)*W w*bell w
  let V := fun (b w : ℝ) => (k+1:ℝ)*((b-X w)^k*W w*bell w)
  have hk : (k+1:ℝ) = 2*n+2 := by dsimp [k]; push_cast; ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := V)
    (x₀ := a) (ε := 1) (by norm_num)
    (.of_forall fun b => (show Measurable (F b) by dsimp [F]; fun_prop).aestronglyMeasurable) hi
    (show Measurable (V a) by dsimp [V]; fun_prop).aestronglyMeasurable
    (.of_forall fun w b hbw => by
      have hba : |b-a| ≤ 1 := (show |b-a| < 1 from hbw).le
      have he : |b-X w| ≤ |a-X w|+1 := (abs_sub_le b a _).trans (by linarith)
      simp only [V, Real.norm_eq_abs, abs_mul, abs_pow, hk, abs_of_nonneg (by positivity : 0 ≤ (2*n+2:ℝ))]
      simp only [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) he k) (by positivity))
        (abs_nonneg _)) (abs_nonneg _))
    hbound (.of_forall fun w b _ => by
      convert (((((hasDerivAt_id b).sub_const (X w)).pow (k+1)).mul_const (W w)).mul_const (bell w)) using 1
      simp [V]; ring)
  have he := (show IsLocalMin (fun b => ∫ w in Iic d, F b w) a from .of_forall hopt).hasDerivAt_eq_zero h.2
  simp only [V, integral_const_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

/-- Variation of the truncated Bayes equation at zero noise. Here B=G′(y),
C=G″(y), and q,q' are the value and derivative of Q. -/
theorem boundary_score_derivative (n : ℕ) (d z B C q q' : ℝ) (hB : 0 < B) (hq : 0 < q)
    (r : ℝ → ℝ) (X W : ℝ → ℝ → ℝ) (r' : ℝ)
    (hr : HasDerivAt r r' 0) (hr0 : r 0 = B*(z+root n d))
    (hX : ∀ w, X 0 w = B*(z+w) ∧ HasDerivAt (fun h => X h w) (C/2*(z+w)^2) 0)
    (hW : ∀ w, W 0 w = q ∧ HasDerivAt (fun h => W h w) (q'*(z+w)) 0)
    (balance : (fun h => ∫ w in Iic d, boundaryScore n r X W h w) =ᶠ[𝓝[≥] 0] (fun _ => 0))
    (differentiate : HasDerivAt (fun h => ∫ w in Iic d, boundaryScore n r X W h w)
      (∫ w in Iic d, deriv (fun h => boundaryScore n r X W h w) 0) 0)
    :
    r' = C/2*(z^2+2*z*root n d+curvatureFactor n d) + B*(q'/q)*priorFactor n d := by
  let u := root n d
  let k := 2*n
  let f := fun j l w => (u + -1*w)^j * (w^l * bell w)
  let M := fun j l => tiltedMoment (Iic d) j l u (-1)
  have hM : M (k+1) 0 = 0 := root_spec n d
  have hd : 0 < M k 0 := denominator_pos n d
  have hcross : M k 1 = u*M k 0 := by
    have := tilt_succ (Iic d) k 0 u (-1)
    change M (k+1) 0 = u*M k 0 + -1*M k 1 at this
    linarith
  let A := (k+1:ℝ)*B^k*q
  let E := B^(k+1)*q'
  have H (w : ℝ) : deriv (fun h => boundaryScore n r X W h w) 0 =
      ((A*(r'-C/2*z^2)*f k 0 w - A*C*z*f k 1 w) - A*C/2*f k 2 w) +
      (E*z*f (k+1) 0 w + E*f (k+1) 1 w) := by
    unfold boundaryScore
    rw [ (((((hr.sub (hX w).2).pow (k+1)).mul (hW w).2).mul_const (bell w))).deriv,
      hr0, (hX w).1, (hW w).1]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_zero, pow_one]
    rw [show B*(z+root n d) - B*(z+w) = B*(u + -1*w) by dsimp [u]; ring]
    simp only [mul_pow, pow_succ]
    unfold A E f
    simp only [pow_zero, pow_one, pow_succ]
    ring
  have zero := differentiate.hasDerivWithinAt.congr_of_eventuallyEq_of_mem balance.symm left_mem_Ici
  have hz := (uniqueDiffOn_Ici (0:ℝ) 0 left_mem_Ici).eq_deriv _ zero
    (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt
  simp_rw [H] at hz
  have hi (j l : ℕ) (a : ℝ) : IntegrableOn (fun w => a * f j l w) (Iic d) :=
    ((tilt_int j l u (-1)).const_mul a).integrableOn
  have h01 : IntegrableOn (fun w => A*(r'-C/2*z^2)*f k 0 w - A*C*z*f k 1 w) (Iic d) :=
    (hi ..).sub (hi ..)
  have h012 : IntegrableOn (fun w => (A*(r'-C/2*z^2)*f k 0 w - A*C*z*f k 1 w) -
      A*C/2*f k 2 w) (Iic d) := h01.sub (hi ..)
  have h34 : IntegrableOn (fun w => E*z*f (k+1) 0 w + E*f (k+1) 1 w) (Iic d) :=
    (hi ..).add (hi ..)
  rw [integral_add h012 h34, integral_sub h01 (hi ..), integral_sub (hi ..) (hi ..),
    integral_add (hi ..) (hi ..)] at hz
  simp only [integral_const_mul] at hz
  change A*(r'-C/2*z^2)*M k 0 - A*C*z*M k 1 - A*C/2*M k 2 +
    (E*z*M (k+1) 0 + E*M (k+1) 1) = 0 at hz
  rw [hM, hcross] at hz
  unfold priorFactor
  rw [show (2*n+1:ℝ) = (k:ℝ)+1 by dsimp [k]; push_cast; ring]
  change r' = C/2*(z^2+2*z*u+M k 2/M k 0) +
    B*(q'/q)*(-M (k+1) 1/((k+1:ℝ)*M k 0))
  dsimp only [A,E] at hz
  simp only [pow_succ B k] at hz
  have hk : (k+1:ℝ) ≠ 0 := by positivity
  field_simp [hd.ne', hq.ne', hk]
  apply (mul_left_cancel₀ (pow_ne_zero k hB.ne'))
  linear_combination 2 * M k 0 * hz

/-- Magnitude of regression, attenuation of prior attraction, and coefficient
of inverse-Fisher repulsion, all averaged over the noisy measurement. -/
def C₁ (n : ℕ) (D : ℝ) := -(∫ z, root n (D-z) ∂standard)
def C₂ (n : ℕ) (D : ℝ) := ∫ z, priorFactor n (D-z) ∂standard
def C₃ (n : ℕ) (D : ℝ) := (∫ z, (z^2 + 2*z*root n (D-z) + curvatureFactor n (D-z) +
  2*priorFactor n (D-z)) ∂standard) / (2*n+4:ℝ)

theorem C₁_pos (n : ℕ) (D : ℝ) (hi : Integrable (fun z => root n (D-z)) standard) :
    0 < C₁ n D := by
  unfold C₁
  rw [← integral_neg]
  have hp (z : ℝ) : 0 < -root n (D-z) := neg_pos.mpr (root_neg ..)
  apply (integral_pos_iff_support_of_nonneg (fun z => (hp z).le) hi.neg).2
  have hs : Function.support (fun z => -root n (D-z)) = univ :=
    eq_univ_of_forall (fun z => (hp z).ne')
  change 0 < standard (Function.support (fun z => -root n (D-z)))
  simp [hs]

/-- Passing the far-boundary limits through the outer Gaussian expectation
requires an integrable majorant. The pointwise limits follow from the
truncated-moment calculation. -/
theorem boundary_factors_limit_of_dominated (n : ℕ)
    (dom : ∃ H : ℝ → ℝ, Integrable H standard ∧ ∀ᶠ D in atTop, ∀ᵐ z ∂standard,
      |root n (D-z)| ≤ H z ∧ |priorFactor n (D-z)| ≤ H z ∧
      |z^2+2*z*root n (D-z)+curvatureFactor n (D-z)+2*priorFactor n (D-z)| ≤ H z)
    (meas : ∀ D, AEStronglyMeasurable (fun z => root n (D-z)) standard ∧
      AEStronglyMeasurable (fun z => priorFactor n (D-z)) standard ∧
      AEStronglyMeasurable (fun z => curvatureFactor n (D-z)) standard) :
    Tendsto (C₁ n) atTop (𝓝 0) ∧ Tendsto (C₂ n) atTop (𝓝 1) ∧ Tendsto (C₃ n) atTop (𝓝 1) := by
  obtain ⟨H,hi,hh⟩ := dom
  have ha (z : ℝ) : Tendsto (fun D : ℝ => D-z) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-z) tendsto_id
  have hr := tendsto_integral_filter_of_dominated_convergence H
    (.of_forall fun D => (meas D).1) (hh.mono fun D h => h.mono fun z hz => hz.1) hi
    (.of_forall fun z => (root_limit n).comp (ha z))
  have hp := tendsto_integral_filter_of_dominated_convergence H
    (.of_forall fun D => (meas D).2.1) (hh.mono fun D h => h.mono fun z hz => hz.2.1) hi
    (.of_forall fun z => (priorFactor_limit n).comp (ha z))
  refine ⟨by simpa [C₁] using hr.neg, by simpa [C₂] using hp, ?_⟩
  have hk := tendsto_integral_filter_of_dominated_convergence H
    (F := fun D z => z^2+2*z*root n (D-z)+curvatureFactor n (D-z)+2*priorFactor n (D-z))
    (f := fun z : ℝ => z^2+(2*n+3:ℝ))
    (.of_forall fun D => (((by fun_prop : AEStronglyMeasurable (fun z : ℝ => z^2) standard).add
      ((by fun_prop : AEStronglyMeasurable (fun z : ℝ => 2*z) standard).mul (meas D).1)).add
        (meas D).2.2).add (aestronglyMeasurable_const.mul (meas D).2.1))
    (hh.mono fun D h => h.mono fun z hz => hz.2.2) hi (.of_forall fun z => by
      convert (((tendsto_const_nhds (x := z^2)).add (((root_limit n).comp (ha z)).const_mul (2*z))).add
        ((curvatureFactor_limit n).comp (ha z))).add (((priorFactor_limit n).comp (ha z)).const_mul 2)
        using 1
      ring_nf)
  have hc : (∫ z : ℝ, (z^2+(2*n+3:ℝ)) ∂standard) = (2*n+4:ℝ) := by
    rw [integral_add (standard_integrable_pow 2) (integrable_const _), standard_four_moments.2.1]
    simp; ring
  rw [hc] at hk
  simpa only [C₃, div_self (by positivity : (2*n+4:ℝ) ≠ 0)] using hk.div_const (2*n+4:ℝ)


def scaledStimulus (G : ℝ → ℝ) (y z h w : ℝ) :=
  if h = 0 then deriv G y*(z+w) else (G (y+h*(z+w))-G y)/h

/-- Density in the increasing sensory coordinate before truncation. -/
def sensoryWeight (G prior : ℝ → ℝ) (u : ℝ) := prior (G u)*deriv G u

def boundaryWeight (G prior : ℝ → ℝ) (y z h w : ℝ) := sensoryWeight G prior (y+h*(z+w))

/-- The rescaled response r has a second-order Taylor bound with an integrable
majorant. The balance and interchange conditions concern the truncated
posterior score itself. They determine the first derivative of r. -/
structure BoundaryTaylorAt (n : ℕ) (D y : ℝ) (G prior : ℝ → ℝ) (r : ℝ → ℝ → ℝ) where
  smooth : ∀ z, DifferentiableAt ℝ (r z) 0
  inverse_taylor : ∀ z w, HasDerivAt (fun h => scaledStimulus G y z h w)
    (deriv (deriv G) y/2*(z+w)^2) 0
  interchange : ∀ z,
    let S := boundaryScore n (r z) (scaledStimulus G y z) (boundaryWeight G prior y z)
    HasDerivAt (fun h => ∫ w in Iic (D-z), S h w)
                        (∫ w in Iic (D-z), deriv (fun h => S h w) 0) 0
  measurable : ∀ᶠ h in 𝓝[>] (0:ℝ), AEStronglyMeasurable (fun z => r z h) standard
  majorant : ℝ → ℝ
  integrable : Integrable majorant standard
  remainder : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᵐ z ∂standard,
    |r z h-r z 0-h*deriv (r z) 0| ≤ majorant z*h^2

structure BoundaryRegularAt (n : ℕ) (D y : ℝ) (G prior : ℝ → ℝ) (r : ℝ → ℝ → ℝ)
    extends BoundaryTaylorAt n D y G prior r where
  balance : ∀ z, (fun h => ∫ w in Iic (D-z), boundaryScore n (r z)
    (scaledStimulus G y z) (boundaryWeight G prior y z) h w) =ᶠ[𝓝[≥] 0] (fun _ => 0)

theorem BoundaryRegularAt.center {n D y G prior r} (reg : BoundaryRegularAt n D y G prior r)
    (hB : 0 < deriv G y) (hp : 0 < prior (G y)) (z : ℝ) :
    r z 0 = deriv G y*(z+root n (D-z)) := by
  let B := deriv G y
  let u := r z 0/B-z
  let q := sensoryWeight G prior y
  have hu : B*u = r z 0-B*z := by dsimp [u]; field_simp [hB.ne']
  have he (w : ℝ) : boundaryScore n (r z) (scaledStimulus G y z) (boundaryWeight G prior y z) 0 w =
      (B^(2*n+1)*q)*((u + -1*w)^(2*n+1)*(w^0*bell w)) := by
    simp only [boundaryScore, scaledStimulus, if_true, boundaryWeight, zero_mul, add_zero,
      pow_zero, one_mul]
    rw [show r z 0 - deriv G y*(z+w) = B*(u + -1*w) by change _ - B*_ = _; linarith only [hu],
      mul_pow]
    change _ * q * _ = _
    ring
  have hb := (reg.balance z).eq_of_nhdsWithin left_mem_Ici
  simp only [he, integral_const_mul] at hb
  have hq : 0 < q := mul_pos hp hB
  have hu0 : score n (D-z) u = 0 := (mul_eq_zero.mp hb).resolve_left (by positivity)
  rw [← eq_root_of_score_zero hu0]
  linarith only [hu]

/-- Main Theorem 3, at fixed standardized distance D. With B=G′(y)>0 and
C=G″(y), the identities J⁻½=σB, J⁻¹=σ²B² and (J⁻¹)′=2σ²C give Eq. (117).
The decision rule at measurement y+σz is G(y)+σ r(z,σ). -/
theorem boundary_expansion_of_integrable (n : ℕ) (D y : ℝ) (G prior : ℝ → ℝ) (r : ℝ → ℝ → ℝ)
    (reg : BoundaryRegularAt n D y G prior r)
    (hG : DifferentiableAt ℝ G y) (hG' : DifferentiableAt ℝ (deriv G) y) (hB : 0 < deriv G y)
    (hp : DifferentiableAt ℝ prior (G y)) (hp₀ : 0 < prior (G y))
    (hu : Integrable (fun z => root n (D-z)) standard)
    (hP : Integrable (fun z => priorFactor n (D-z)) standard)
    (hK : Integrable (fun z => z^2+2*z*root n (D-z)+curvatureFactor n (D-z)+2*priorFactor n (D-z)) standard) :
    (fun σ : ℝ => (∫ z, (G y+σ*r z σ) ∂standard) - G y -
      (-C₁ n D*σ*deriv G y +
        C₂ n D*σ^2*deriv G y^2*deriv (fun x => log (prior x)) (G y) +
        C₃ n D*((2*n+4:ℝ)/4)*(2*σ^2*deriv (deriv G) y)))
      =O[𝓝[>] 0] (fun σ => σ^3) := by
  let B := deriv G y
  let C := deriv (deriv G) y
  let L := deriv (fun x => log (prior x)) (G y)
  let U := fun z => root n (D-z)
  let P := fun z => priorFactor n (D-z)
  let V := fun z : ℝ => z^2+2*z*U z+curvatureFactor n (D-z)+2*P z
  have hw := (hp.hasDerivAt.comp y hG.hasDerivAt).mul hG'.hasDerivAt
  have hw' : HasDerivAt (sensoryWeight G prior)
      (deriv prior (G y)*B*B + prior (G y)*C) y := hw
  have hq : 0 < sensoryWeight G prior y := mul_pos hp₀ hB
  have hd (z : ℝ) : deriv (r z) 0 = C/2*V z + B^2*L*P z := by
    have H := boundary_score_derivative n (D-z) z B C (sensoryWeight G prior y)
      (deriv prior (G y)*B*B + prior (G y)*C) hB hq (r z)
      (scaledStimulus G y z) (boundaryWeight G prior y z) _ (reg.smooth z).hasDerivAt (reg.center hB hp₀ z)
      (fun w => ⟨by simp [scaledStimulus,B], reg.inverse_taylor z w⟩)
      (fun w => ⟨by simp [boundaryWeight], by
        have harg : HasDerivAt (fun h : ℝ => y+h*(z+w)) (z+w) 0 := by
          simpa using (((hasDerivAt_id (0:ℝ)).mul_const (z+w)).const_add y)
        have hw'' : HasDerivAt (sensoryWeight G prior)
            (deriv prior (G y)*B*B + prior (G y)*C) (y+0*(z+w)) := by simpa using hw'
        exact hw''.comp 0 harg⟩)
      (reg.balance z) (reg.interchange z)
    rw [H]
    unfold V U P L
    rw [(hp.hasDerivAt.log hp₀.ne').deriv]
    change _ + B*((deriv prior (G y)*B*B+prior (G y)*C)/(prior (G y)*B))*_ = _
    field_simp [hp₀.ne', hB.ne']
    ring
  have hz : Integrable (fun z : ℝ => z) standard := by simpa using standard_integrable_pow 1
  have h0i : Integrable (fun z => r z 0) standard := by
    simp_rw [reg.center hB hp₀]
    exact (hz.add hu).const_mul _
  have h1i : Integrable (fun z => deriv (r z) 0) standard := by
    simp_rw [hd]
    exact (hK.const_mul _).add (hP.const_mul _)
  have h0 : (∫ z, r z 0 ∂standard) = -B*C₁ n D := by
    simp_rw [reg.center hB hp₀, integral_const_mul, integral_add hz hu, standard_four_moments.1]
    unfold C₁ B; ring
  have h1 : (∫ z, deriv (r z) 0 ∂standard) =
      C/2*((2*n+4:ℝ)*C₃ n D) + B^2*L*C₂ n D := by
    simp_rw [hd]
    rw [integral_add (hK.const_mul _) (hP.const_mul _), integral_const_mul, integral_const_mul]
    dsimp only [C₃, C₂, V, P, U]
    field_simp
  apply IsBigO.of_bound (∫ z, reg.majorant z ∂standard)
  filter_upwards [self_mem_nhdsWithin, reg.remainder, reg.measurable] with σ hσ hr hm
  change 0 < σ at hσ
  let Δ := fun z => r z σ-r z 0-σ*deriv (r z) 0
  have hΔ : Integrable Δ standard := (reg.integrable.mul_const (σ^2)).mono'
    ((hm.sub h0i.aestronglyMeasurable).sub (h1i.const_mul σ).aestronglyMeasurable) hr
  have hri : Integrable (fun z => r z σ) standard := by
    convert (hΔ.add h0i).add (h1i.const_mul σ) using 1
    funext z; dsimp [Δ]; ring
  have hb := norm_integral_le_of_norm_le (f := Δ) (reg.integrable.mul_const (σ^2)) hr
  unfold Δ at hb
  have hdiff : Integrable (fun z => r z σ-r z 0) standard := hri.sub h0i
  rw [integral_sub hdiff (h1i.const_mul σ), integral_sub hri h0i, integral_const_mul, integral_mul_const,
    h0,h1,Real.norm_eq_abs] at hb
  rw [integral_add (integrable_const _) (hri.const_mul σ), integral_const_mul]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    Real.norm_eq_abs, abs_of_pos (pow_pos hσ 3)]
  have he := mul_le_mul_of_nonneg_left hb hσ.le
  rw [← abs_of_pos hσ, ← abs_mul] at he
  simp only [abs_of_pos hσ, B, C, L] at he
  convert he using 1
  · congr 1; ring
  · ring

end PerceptualBiases.Boundary
