import PerceptualBiases.BoundaryExpansion

/-! # Bounds for the universal upper-boundary coefficients

Translating the truncated Gaussian gives a linear bound on its optimal
decision. An integration by parts bounds the prior-attraction factor by one.
Together these bounds control the outer Gaussian expectation.
-/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace PerceptualBiases.Boundary

private def kernel (k : ℕ) (u w : ℝ) := (u-w)^k*bell w

private lemma kernel_int (k : ℕ) (u : ℝ) : Integrable (kernel k u) := by
  simpa [kernel, sub_eq_add_neg] using tilt_int k 0 u (-1)

private lemma score_eq (n : ℕ) (d u : ℝ) :
    score n d u = ∫ w in Iic d, kernel (2*n+1) u w := by simp [score, tiltedMoment, kernel, sub_eq_add_neg]

theorem root_lt_cutoff (n : ℕ) (d : ℝ) : root n d < d := by
  apply (score_strict n d).lt_iff_lt.mp
  rw [root_spec, score_eq]
  exact pos_on_Iic (kernel_int _ _).integrableOn fun w hw =>
    mul_pos (pow_pos (sub_pos.mpr hw) _) (exp_pos _)

theorem root_mono (n : ℕ) : Monotone (root n) := by
  intro d e hde
  apply (score_strict n e).le_iff_le.mp
  rw [root_spec]
  let f := kernel (2*n+1) (root n d)
  have hi : Integrable f := kernel_int ..
  have he := intervalIntegral.integral_Iic_sub_Iic (f := f) (a := d) (b := e) hi.integrableOn hi.integrableOn
  rw [intervalIntegral.integral_of_le hde] at he
  have hnon : (∫ w in Ioc d e, f w) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with w hw
    have hk : Odd (2*n+1) := ⟨n,rfl⟩
    exact mul_nonpos_of_nonpos_of_nonneg (hk.pow_nonpos (sub_nonpos.mpr ((root_lt_cutoff n d).le.trans hw.1.le)))
      (exp_pos _).le
  rw [← score_eq, ← score_eq, root_spec, sub_zero] at he
  exact he.trans_le hnon

private lemma integral_Iic_shift (f : ℝ → ℝ) (d : ℝ) :
    (∫ w in Iic d, f w) = ∫ w in Iic (0:ℝ), f (d+w) := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
    ← integral_add_left_eq_self d (f := (Iic d).indicator f) (μ := volume)]
  congr 1; ext w
  by_cases hw : w ≤ 0 <;> simp [indicator, mem_Iic, hw]

theorem root_lower (n : ℕ) (d : ℝ) : min d 0 + root n 0 ≤ root n d := by
  rcases le_or_gt 0 d with hd | hd
  · simpa [min_eq_right hd] using root_mono n hd
  rw [min_eq_left hd.le]
  let u := root n 0
  let k := 2*n+1
  apply (score_strict n d).le_iff_le.mp
  rw [root_spec, score_eq, integral_Iic_shift]
  let g := kernel k u
  let a := bell d * exp (-d*u)
  have h0 : (∫ w in Iic (0:ℝ), a*g w) = 0 := by
    rw [integral_const_mul, ← score_eq, root_spec, mul_zero]
  apply le_trans _ h0.le
  have hi : Integrable (fun w => kernel k (d+u) (d+w)) := (kernel_int k (d+u)).comp_add_left d
  apply setIntegral_mono_on hi.integrableOn ((kernel_int k u).const_mul a).integrableOn measurableSet_Iic
  intro w _
  have he : kernel k (d+u) (d+w) = (bell d*exp (-d*w))*g w := by
    dsimp [kernel,g,bell]
    rw [show d+u-(d+w)=u-w by ring]
    rw [show -(1/2:ℝ)*(d+w)^2 = (-(1/2:ℝ)*d^2 + -d*w) + -(1/2:ℝ)*w^2 by ring, exp_add, exp_add]
    ring
  rw [he]
  rcases le_total w u with hw | hw
  · apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg (sub_nonneg.mpr hw) _) (exp_pos _).le)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw (neg_nonneg.mpr hd.le))) (exp_pos _).le
  · have hk : Odd k := ⟨n,rfl⟩
    apply mul_le_mul_of_nonpos_right _ (mul_nonpos_of_nonpos_of_nonneg
      (hk.pow_nonpos (sub_nonpos.mpr hw)) (exp_pos _).le)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw (neg_nonneg.mpr hd.le))) (exp_pos _).le

private lemma kernel_atBot (k : ℕ) (u : ℝ) : Tendsto (kernel k u) atBot (𝓝 0) := by
  have h (j : ℕ) : Tendsto (fun w : ℝ => w^j*bell w) atBot (𝓝 0) := by
    have e := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1/2) (by norm_num) (j:ℝ)
    simp only [Real.rpow_natCast] at e
    have e' := e.tendsto_zero_of_tendsto (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num)))
    have e'' := (e'.comp tendsto_neg_atBot_atTop).const_mul ((-1:ℝ)^j)
    convert e'' using 1
    · ext w; simp [bell, Function.comp_def, ← mul_assoc, ← mul_pow]
    · simp
  have H (k j : ℕ) : Tendsto (fun w : ℝ => (u-w)^k*(w^j*bell w)) atBot (𝓝 0) := by
    induction k generalizing j with
    | zero => simpa using h j
    | succ k ih =>
      have H := ((ih j).const_mul u).sub (ih (j+1))
      convert H using 1
      · ext w; simp only [pow_succ]; ring
      · simp
  simpa [kernel] using H k 0

private lemma boundary_ibp (n : ℕ) (d : ℝ) :
    -(2*n+1:ℝ)*denominator n d - tiltedMoment (Iic d) (2*n+1) 1 (root n d) (-1) =
      kernel (2*n+1) (root n d) d := by
  let u := root n d
  let k := 2*n
  let f := fun w : ℝ => -(k+1:ℝ)*kernel k u w - (u-w)^(k+1)*(w*bell w)
  have hf (w : ℝ) : HasDerivAt (kernel (k+1) u) (f w) w := by
    have h := ((((hasDerivAt_id w).const_sub u).pow (k+1)).mul
      (((hasDerivAt_pow 2 w).const_mul (-(1/2:ℝ))).exp))
    convert h using 1
    simp [f,kernel,bell]
    ring
  have ha := (kernel_int k u).const_mul (-(k+1:ℝ))
  have hb : Integrable (fun w => (u-w)^(k+1)*(w*bell w)) := by simpa [sub_eq_add_neg] using tilt_int (k+1) 1 u (-1)
  have e := integral_Iic_of_hasDerivAt_of_tendsto' (a := d) (fun w _ => hf w)
    (ha.sub hb).integrableOn (kernel_atBot (k+1) u)
  simp only [f, integral_sub ha.integrableOn hb.integrableOn, integral_const_mul, sub_zero] at e
  simpa [denominator, tiltedMoment, kernel, u, k, sub_eq_add_neg] using e

theorem priorFactor_pos (n : ℕ) (d : ℝ) : 0 < priorFactor n d := by
  let u := root n d
  let k := 2*n+1
  have hroot : tiltedMoment (Iic d) k 0 u (-1) = 0 := root_spec n d
  have he := tilt_succ (Iic d) k 0 u (-1)
  rw [hroot, mul_zero, zero_add, neg_one_mul] at he
  have hpos : 0 < tiltedMoment (Iic d) (k+1) 0 u (-1) := by
    let f := fun w : ℝ => (u + -1*w)^(k+1)*(w^0*bell w)
    have hEven : Even (k+1) := ⟨n+1,by dsimp [k]; omega⟩
    have hf (w : ℝ) : 0 ≤ f w := mul_nonneg (hEven.pow_nonneg _) (by simp [bell, (exp_pos _).le])
    apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hf) (tilt_int _ _ _ _).integrableOn).2
    have hs : Iio (min d u) ⊆ Function.support f ∩ Iic d := by
      intro w hw
      obtain ⟨hw₁,hw₂⟩ := lt_min_iff.mp (show w < min d u from hw)
      exact ⟨(mul_pos (pow_pos (by linarith : 0 < u + -1*w) _)
        (by rw [pow_zero,one_mul]; exact exp_pos _ : 0 < w^0*bell w)).ne',hw₁.le⟩
    exact lt_of_lt_of_le (by rw [volume_Iio]; exact ENNReal.zero_lt_top) (measure_mono hs)
  exact div_pos (he.symm ▸ hpos) (mul_pos (by positivity) (denominator_pos n d))

theorem priorFactor_bounds (n : ℕ) (d : ℝ) : 0 ≤ priorFactor n d ∧ priorFactor n d ≤ 1 := by
  have hden := mul_pos (by positivity : 0 < (2*n+1:ℝ)) (denominator_pos n d)
  have hibp := boundary_ibp n d
  have hk : Odd (2*n+1) := ⟨n,rfl⟩
  have hboundary : kernel (2*n+1) (root n d) d ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hk.pow_nonpos (sub_nonpos.mpr (root_lt_cutoff n d).le)) (exp_pos _).le
  unfold priorFactor
  exact ⟨(priorFactor_pos n d).le, (div_le_one hden).2 (by linarith)⟩

/-- The raw curvature factor is a second moment about zero. Centering it
at the truncated decision expresses it in terms of the prior factor. -/
theorem curvatureFactor_eq (n : ℕ) (d : ℝ) :
    curvatureFactor n d = (root n d)^2+(2*n+1:ℝ)*priorFactor n d := by
  let u := root n d
  let k := 2*n
  let M := fun i j => tiltedMoment (Iic d) i j u (-1)
  have h1 := tilt_succ (Iic d) k 0 u (-1)
  have h0 : M (k+1) 0 = 0 := root_spec n d
  change M (k+1) 0 = u*M k 0 + -1*M k 1 at h1
  have h2 := tilt_succ (Iic d) k 1 u (-1)
  change M (k+1) 1 = u*M k 1 + -1*M k 2 at h2
  have hn : M k 0 ≠ 0 := (denominator_pos n d).ne'
  change M k 2/M k 0 = u^2+(2*n+1:ℝ)*(-M (k+1) 1/((2*n+1:ℝ)*M k 0))
  have hfirst : M k 1 = u*M k 0 := by linarith
  rw [hfirst] at h2
  rw [show (2*n+1:ℝ)*(-M (k+1) 1/((2*n+1:ℝ)*M k 0)) = -M (k+1) 1/M k 0 by
    field_simp [hn, show (2*n+1:ℝ) ≠ 0 by positivity]; ring]
  field_simp [hn]
  linarith

private lemma tilt_measurable (n j k : ℕ) :
    Measurable (fun d => tiltedMoment (Iic d) k j (root n d) (-1)) := by
  have hr := (root_mono n).measurable
  have hb : Measurable bell := (show Continuous bell by unfold bell; fun_prop).measurable
  let f := fun (e : ℝ × ℝ) => if e.2 ≤ e.1 then (root n e.1 + -1*e.2)^k*(e.2^j*bell e.2) else 0
  have hf : Measurable f := Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    (by fun_prop) measurable_const
  have he (d : ℝ) : tiltedMoment (Iic d) k j (root n d) (-1) = ∫ w, f (d,w) := by
    rw [tiltedMoment, ← integral_indicator measurableSet_Iic]
    rfl
  simp_rw [he]
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem priorFactor_measurable (n : ℕ) : Measurable (priorFactor n) :=
  (tilt_measurable n 1 (2*n+1)).neg.div (measurable_const.mul (tilt_measurable n 0 (2*n)))

theorem curvatureFactor_measurable (n : ℕ) : Measurable (curvatureFactor n) :=
  (tilt_measurable n 2 (2*n)).div (tilt_measurable n 0 (2*n))

private def combined (n : ℕ) (D z : ℝ) :=
  z^2+2*z*root n (D-z)+curvatureFactor n (D-z)+2*priorFactor n (D-z)

private lemma combined_measurable (n : ℕ) (D : ℝ) : Measurable (combined n D) := by
  have hr := (root_mono n).measurable
  have hP := priorFactor_measurable n
  have hC := curvatureFactor_measurable n
  unfold combined; fun_prop

private theorem universal_majorant (n : ℕ) (D₀ : ℝ) :
    ∃ H : ℝ → ℝ, Integrable H standard ∧ ∀ D ≥ D₀, ∀ z,
      |root n (D-z)| ≤ H z ∧ |priorFactor n (D-z)| ≤ H z ∧ |combined n D z| ≤ H z := by
  let A := |D₀| + |root n 0|
  let H := fun z : ℝ => 6*z^2 + (4*(A+1)^2+(2*n+4:ℝ))
  refine ⟨H, ((standard_integrable_pow 2).const_mul 6).add (integrable_const _), ?_⟩
  intro D hD z
  let u := root n (D-z)
  let P := priorFactor n (D-z)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hl := root_lower n (D-z)
  have hmin : -|D₀|-|z| ≤ min (D-z) 0 :=
    le_min (by linarith [neg_abs_le D₀, le_abs_self z]) (by linarith [abs_nonneg D₀, abs_nonneg z])
  have hu : |u| ≤ A+|z| := by
    rw [abs_of_neg (root_neg ..)]; dsimp [A,u]; linarith [neg_abs_le (root n 0)]
  have hu2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at hu2
  obtain ⟨hP,hP'⟩ := priorFactor_bounds n (D-z)
  have hcomb : combined n D z = (z+u)^2+(2*n+3:ℝ)*P := by
    unfold combined; rw [curvatureFactor_eq]; dsimp [u,P]; ring
  rw [hcomb, abs_of_nonneg (by dsimp [P]; positivity : 0 ≤ (z+u)^2+(2*n+3:ℝ)*P),
    abs_of_nonneg hP]
  change |u| ≤ 6*z^2+(4*(A+1)^2+(2*n+4:ℝ)) ∧ _ ∧ _
  dsimp only [H]
  refine ⟨?_,?_,?_⟩
  · nlinarith [sq_nonneg (|z|-1), sq_abs z, sq_nonneg A, Nat.cast_nonneg (α := ℝ) n]
  · nlinarith [sq_nonneg z, sq_nonneg (A+1), Nat.cast_nonneg (α := ℝ) n]
  · have hp := mul_le_mul_of_nonneg_left hP' (by positivity : 0 ≤ (2*n+3:ℝ))
    change (2*n+3:ℝ)*P ≤ _ at hp
    nlinarith [sq_nonneg (A-|z|),sq_abs z,sq_nonneg (z-u)]

private theorem boundary_integrable (n : ℕ) (D : ℝ) :
    Integrable (fun z => root n (D-z)) standard ∧
    Integrable (fun z => priorFactor n (D-z)) standard ∧ Integrable (combined n D) standard := by
  obtain ⟨H,hi,hu⟩ := universal_majorant n D
  have hd : Measurable (fun z : ℝ => D-z) := measurable_const.sub measurable_id
  exact ⟨hi.mono' (((root_mono n).measurable.comp hd).aestronglyMeasurable) (.of_forall fun z => (hu D le_rfl z).1),
    hi.mono' (((priorFactor_measurable n).comp hd).aestronglyMeasurable) (.of_forall fun z => (hu D le_rfl z).2.1),
    hi.mono' (combined_measurable n D).aestronglyMeasurable (.of_forall fun z => (hu D le_rfl z).2.2)⟩

theorem regression_coefficient_pos (n : ℕ) (D : ℝ) : 0 < C₁ n D :=
  C₁_pos n D (boundary_integrable n D).1

theorem attraction_and_repulsion_pos (n : ℕ) (D : ℝ) :
    0 < C₂ n D ∧ C₂ n D ≤ 1 ∧ 0 < C₃ n D := by
  obtain ⟨_,hP,hV⟩ := boundary_integrable n D
  have ip {f : ℝ → ℝ} (hi : Integrable f standard) (hf : ∀ z, 0 < f z) : 0 < ∫ z, f z ∂standard := by
    apply (integral_pos_iff_support_of_nonneg (fun z => (hf z).le) hi).2
    rw [show Function.support f = univ from eq_univ_of_forall (fun z => (hf z).ne')]
    simp
  refine ⟨ip hP (fun z => priorFactor_pos n (D-z)),?_,div_pos (ip hV ?_) (by positivity)⟩
  · have H := integral_mono hP (g := fun _ => (1:ℝ)) (integrable_const _) (fun z => (priorFactor_bounds n (D-z)).2)
    simpa [C₂] using H
  · intro z
    have hP' := priorFactor_pos n (D-z)
    change 0 < z^2+2*z*root n (D-z)+curvatureFactor n (D-z)+2*priorFactor n (D-z)
    rw [curvatureFactor_eq]
    nlinarith [sq_nonneg (z+root n (D-z)),mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hP'.le]

/-- The boundary coefficients approach their interior values for every
positive even exponent. The Gaussian majorant is uniform over D≥0. -/
theorem boundary_factors_limit (n : ℕ) :
    Tendsto (C₁ n) atTop (𝓝 0) ∧ Tendsto (C₂ n) atTop (𝓝 1) ∧ Tendsto (C₃ n) atTop (𝓝 1) := by
  obtain ⟨H,hi,hu⟩ := universal_majorant n 0
  apply boundary_factors_limit_of_dominated n ⟨H,hi,(eventually_ge_atTop (0:ℝ)).mono
    fun D hD => .of_forall (hu D hD)⟩
  intro D
  have hd : Measurable (fun z : ℝ => D-z) := measurable_const.sub measurable_id
  exact ⟨((root_mono n).measurable.comp hd).aestronglyMeasurable,
    ((priorFactor_measurable n).comp hd).aestronglyMeasurable,
    ((curvatureFactor_measurable n).comp hd).aestronglyMeasurable⟩

/-- Theorem 3, Eq. (117), for p=2n+2 at fixed standardized distance D. -/
theorem theorem3_boundary (n : ℕ) (D y : ℝ) (G prior : ℝ → ℝ) (r : ℝ → ℝ → ℝ)
    (reg : BoundaryRegularAt n D y G prior r)
    (hG : DifferentiableAt ℝ G y) (hG' : DifferentiableAt ℝ (deriv G) y) (hB : 0 < deriv G y)
    (hp : DifferentiableAt ℝ prior (G y)) (hp₀ : 0 < prior (G y)) :
    (fun σ : ℝ => (∫ z, (G y+σ*r z σ) ∂standard) - G y -
      (-C₁ n D*σ*deriv G y +
        C₂ n D*σ^2*deriv G y^2*deriv (fun x => log (prior x)) (G y) +
        C₃ n D*((2*n+4:ℝ)/4)*(2*σ^2*deriv (deriv G) y)))
      =O[𝓝[>] 0] (fun σ => σ^3) := by
  obtain ⟨hu,hP,hC⟩ := boundary_integrable n D
  exact boundary_expansion_of_integrable n D y G prior r reg hG hG' hB hp hp₀ hu hP hC

end PerceptualBiases.Boundary
