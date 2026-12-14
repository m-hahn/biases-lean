import PerceptualBiases.BoundaryBounds
import PerceptualBiases.Observer

/-! # The truncated Bayes equation in the observer's original coordinates

Change variables in the posterior risk at measurement y+σz. The normalized
score used in Theorem 3 follows from minimizing the original truncated
posterior risk.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped NNReal Topology
namespace PerceptualBiases.Boundary

def upperPrior (prior : ℝ → ℝ) (cutoff : ℝ) := (Iic cutoff).indicator prior

theorem truncated_risk (n : ℕ) (G : ℝ ≃ₜ ℝ) (prior : ℝ → ℝ) (D y z σ a : ℝ)
    (hσ : 0 < σ) (hG : Differentiable ℝ G) (hg : StrictMono G) :
    (∫ x, |x-(G y+σ*a)|^(2*n+2) * posterior G.symm (upperPrior prior (G (y+σ*D)))
      ⟨σ^2,sq_nonneg _⟩ 0 (y+σ*z) x) =
      (σ^(2*n+2)*σ*(√(2*π*σ^2))⁻¹) * ∫ w in Iic (D-z),
       (a-scaledStimulus G y z σ w)^(2*n+2) * boundaryWeight G prior y z σ w * bell w := by
  let χ := fun w => G (y+σ*(z+w))
  let m := y+σ*z
  let N := (√(2*π*σ^2))⁻¹
  let f := fun x => |x-(G y+σ*a)|^(2*n+2)*prior x*gaussianPDFReal (G.symm x) ⟨σ^2,sq_nonneg _⟩ m
  have hχ : StrictMono χ := hg.comp (fun w v hw => add_lt_add_left
    (mul_lt_mul_of_pos_left (add_lt_add_left hw z) hσ) y)
  have himg : χ '' Iic (D-z) = Iic (G (y+σ*D)) := by
    have hcut : χ (D-z) = G (y+σ*D) := by dsimp [χ]; congr 2; ring
    ext x; constructor
    · rintro ⟨w,hw,rfl⟩; rw [← hcut]; exact hχ.monotone hw
    · intro hx
      let w := (G.symm x-y)/σ-z
      have he : χ w = x := by dsimp [χ,w]; rw [show y+σ*(z+((G.symm x-y)/σ-z)) = G.symm x by field_simp; ring,
        G.apply_symm_apply]
      exact ⟨w,hχ.le_iff_le.mp (by rw [he,hcut]; exact hx),he⟩
  have hχ' (w : ℝ) : HasDerivAt χ (deriv G (y+σ*(z+w))*σ) w := by
    apply (hG _).hasDerivAt.comp w
    simpa using ((((hasDerivAt_id w).const_add z).const_mul σ).const_add y)
  have hrestrict (x : ℝ) : |x-(G y+σ*a)|^(2*n+2) *
      posterior G.symm (upperPrior prior (G (y+σ*D))) ⟨σ^2,sq_nonneg _⟩ 0 m x =
      (Iic (G (y+σ*D))).indicator f x := by
    simp only [posterior, likelihood, gaussianReal_zero_var, integral_dirac, add_zero, upperPrior]
    by_cases hx : x ∈ Iic (G (y+σ*D)) <;> simp [hx,f,mul_assoc]
  change (∫ x, |x-(G y+σ*a)|^(2*n+2) * posterior _ _ _ _ m x) = _
  simp_rw [hrestrict]
  rw [integral_indicator measurableSet_Iic, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Iic (fun w _ => (hχ' w).hasDerivWithinAt)
      hχ.injective.injOn, ← integral_const_mul]
  congr 1; ext w
  have hpdf : gaussianPDFReal (G.symm (χ w)) ⟨σ^2,sq_nonneg _⟩ m = N*bell w := by
    simp only [χ,G.symm_apply_apply,gaussianPDFReal,NNReal.coe_mk,bell,N,m]
    congr 2; field_simp; ring
  have hp : Even (2*n+2) := ⟨n+1,by omega⟩
  have hpow : |χ w-(G y+σ*a)|^(2*n+2) = σ^(2*n+2)*(a-scaledStimulus G y z σ w)^(2*n+2) := by
    rw [hp.pow_abs, ← mul_pow, show χ w-(G y+σ*a) = -(σ*(a-scaledStimulus G y z σ w)) by
      simp [scaledStimulus,hσ.ne',χ]; field_simp; ring, hp.neg_pow]
  have hg₀ (s : ℝ) : 0 ≤ deriv G s := by
    apply ge_of_tendsto (hG s).hasDerivAt.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with u hu
    change 0 < u at hu
    exact mul_nonneg (inv_nonneg.mpr hu.le) (sub_nonneg.mpr (hg.monotone (le_add_of_nonneg_right hu.le)))
  simp only [smul_eq_mul,f,hpow,hpdf,abs_of_nonneg (mul_nonneg (hg₀ _) hσ.le)]
  dsimp [χ,N,boundaryWeight,sensoryWeight]; ring

/-- Posterior Bayes optimality implies the balance condition for a positive
noise scale. At zero the balance extends by continuity of the score. -/
theorem truncated_bayes_balance (n : ℕ) (G : ℝ ≃ₜ ℝ) (prior : ℝ → ℝ) (D y z σ a : ℝ)
    (hσ : 0 < σ) (hG : Differentiable ℝ G) (hg : StrictMono G)
    (hopt : IsBayesAction (posterior G.symm (upperPrior prior (G (y+σ*D))) ⟨σ^2,sq_nonneg _⟩ 0
      (y+σ*z)) (2*n+2) (G y+σ*a))
    (hm : Measurable (boundaryWeight G prior y z σ))
    (hi : IntegrableOn (fun w => (a-scaledStimulus G y z σ w)^(2*n+2)*boundaryWeight G prior y z σ w*bell w) (Iic (D-z)))
    (hdom : IntegrableOn (fun w => (2*n+2:ℝ)*(|a-scaledStimulus G y z σ w|+1)^(2*n+1)*
      |boundaryWeight G prior y z σ w*bell w|) (Iic (D-z))) :
    (∫ w in Iic (D-z), (a-scaledStimulus G y z σ w)^(2*n+1)*boundaryWeight G prior y z σ w*bell w) = 0 := by
  refine balance_of_bayes_action n (D-z) a (scaledStimulus G y z σ) (boundaryWeight G prior y z σ)
    ?_ hm ?_ hi hdom
  · have hmeas : Measurable (fun w : ℝ => (G (y+σ*(z+w))-G y)/σ) := by fun_prop (disch := exact G.continuous.measurable)
    change Measurable (fun w => scaledStimulus G y z σ w)
    simpa only [scaledStimulus,if_neg hσ.ne'] using hmeas
  · intro b
    have h := hopt (G y+σ*b)
    rw [truncated_risk n G prior D y z σ a hσ hG hg, truncated_risk n G prior D y z σ b hσ hG hg] at h
    exact le_of_mul_le_mul_left h (by positivity)

/-- Smoothness and a minimizing decision for the actual truncated posterior
supply the hypotheses of the boundary expansion. -/
def BoundaryTaylorAt.of_bayes {n : ℕ} {D y : ℝ} {G : ℝ ≃ₜ ℝ} {prior : ℝ → ℝ}
    {r : ℝ → ℝ → ℝ} (taylor : BoundaryTaylorAt n D y G prior r)
    (hG : Differentiable ℝ G) (hg : StrictMono G)
    (hbayes : ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ z, IsBayesAction
      (posterior G.symm (upperPrior prior (G (y+σ*D))) ⟨σ^2,sq_nonneg _⟩ 0 (y+σ*z)) (2*n+2)
      (G y+σ*r z σ))
    (hmom : ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ z,
      let X := scaledStimulus G y z σ
      let W := boundaryWeight G prior y z σ
      Measurable W ∧ IntegrableOn (fun w => (r z σ-X w)^(2*n+2)*W w*bell w) (Iic (D-z)) ∧
      IntegrableOn (fun w => (2*n+2:ℝ)*(|r z σ-X w|+1)^(2*n+1)*|W w*bell w|) (Iic (D-z))) :
    BoundaryRegularAt n D y G prior r where
  toBoundaryTaylorAt := taylor
  balance z := by
    let f := fun σ => ∫ w in Iic (D-z), boundaryScore n (r z) (scaledStimulus G y z)
      (boundaryWeight G prior y z) σ w
    have hpos : f =ᶠ[𝓝[>] (0:ℝ)] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin,hbayes,hmom] with σ hσ hb hm
      exact truncated_bayes_balance n G prior D y z σ (r z σ) hσ hG hg (hb z)
        (hm z).1 (hm z).2.1 (hm z).2.2
    have h0 : f 0 = 0 := tendsto_nhds_unique_of_eventuallyEq
      ((taylor.interchange z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hpos
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp hpos] with σ hs
    intro hσ
    change 0 ≤ σ at hσ
    rcases eq_or_lt_of_le hσ with e | e
    · subst σ
      exact h0
    · exact hs e

/-- The boundary law for frequentist bias under the same Gaussian measurement
distribution as Theorem 1. The rescaled decision is evaluated at m=y+σz.
`BoundaryTaylorAt.of_bayes` derives the score balance from Bayes optimality. -/
theorem theorem3_boundary_observer (n : ℕ) (D y : ℝ) (G : ℝ ≃ₜ ℝ) (prior : ℝ → ℝ)
    (estimate : ℝ → ℝ → ℝ) (r : ℝ → ℝ → ℝ)
    (reg : BoundaryRegularAt n D y G prior r)
    (hG : DifferentiableAt ℝ G y) (hG' : DifferentiableAt ℝ (deriv G) y) (hB : 0 < deriv G y)
    (hp : DifferentiableAt ℝ prior (G y)) (hp₀ : 0 < prior (G y))
    (hm : ∀ᶠ σ in 𝓝[>] (0:ℝ), Measurable (estimate σ))
    (hr : ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ z, estimate σ (y+σ*z) = G y+σ*r z σ) :
    (fun σ : ℝ => bias (response G.symm (G y) ⟨σ^2,sq_nonneg _⟩ 0) (estimate σ) (G y) -
      (-C₁ n D*σ*deriv G y + C₂ n D*σ^2*deriv G y^2*priorScore prior (G y) +
        C₃ n D*((2*n+4:ℝ)/4)*(2*σ^2*deriv (deriv G) y))) =O[𝓝[>] 0] (fun σ => σ^3) := by
  apply (theorem3_boundary n D y G prior r reg hG hG' hB hp hp₀).congr' _ EventuallyEq.rfl
  filter_upwards [hm,hr] with σ hm hr
  rw [bias,response_sensory_only,G.symm_apply_apply,
    integral_map (φ := fun z : ℝ => y+σ*z) (by fun_prop) hm.aestronglyMeasurable]
  simp only [hr,priorScore]

end PerceptualBiases.Boundary
