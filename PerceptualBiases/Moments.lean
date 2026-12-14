import Mathlib

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace PerceptualBiases

/-- Unnormalized standard Gaussian kernel; normalizations cancel in Bayes actions. -/
def bell (z : ℝ) := exp (-(1 / 2 : ℝ) * z ^ 2)
def moment (n : ℕ) := ∫ z in Ioi (0 : ℝ), z ^ n * bell z

lemma integrable_bell_pow (n : ℕ) : Integrable fun z : ℝ => z ^ n * bell z := by
  simpa [bell] using (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2)
    (s := (n : ℝ)) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n]))

lemma moment_pos (n : ℕ) : 0 < moment n := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ (integrable_bell_pow n).integrableOn).2
  · have hs : Ioi (0 : ℝ) ⊆ Function.support (fun z : ℝ => z ^ n * bell z) :=
      fun z hz => (mul_pos (pow_pos hz _) (exp_pos _)).ne'
    rw [inter_eq_self_of_subset_right hs]
    simp
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with z hz
    exact (mul_pos (pow_pos hz _) (exp_pos _)).le

/-- Half-normal moment recurrence by integration of the derivative of
`z^(n+1) exp(-z²/2)`. This works for both parities, including the median score. -/
theorem moment_step (n : ℕ) : moment (n + 2) = (n + 1 : ℝ) * moment n := by
  let f := fun z : ℝ => z ^ (n + 1) * bell z
  let df := fun z : ℝ => (n + 1 : ℝ) * (z ^ n * bell z) - z ^ (n+2) * bell z
  have hd (z : ℝ) : HasDerivAt f (df z) z := by
    have h := (hasDerivAt_pow (n+1) z).mul (((hasDerivAt_pow 2 z).const_mul (-(1/2 : ℝ))).exp)
    convert h using 1
    simp [df, bell, pow_succ]
    ring
  have hi : Integrable df := ((integrable_bell_pow n).const_mul _).sub (integrable_bell_pow _)
  have ht : Tendsto f atTop (𝓝 0) := by
    have h := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1 / 2) (by norm_num) (n+1 : ℕ)
    simp only [Real.rpow_natCast] at h
    exact h.tendsto_zero_of_tendsto (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num)))
  have hi' := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun z _ => hd z) hi.integrableOn ht
  simp only [df, f, zero_pow (Nat.succ_ne_zero n), zero_mul, sub_zero, integral_sub
    (((integrable_bell_pow n).const_mul _).integrableOn) (integrable_bell_pow _).integrableOn,
    integral_const_mul] at hi'
  unfold moment
  linarith


abbrev standard := ProbabilityTheory.gaussianReal 0 1

lemma pdf_weight (z : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 z = (√(2*π))⁻¹ * bell z := by
  simp [ProbabilityTheory.gaussianPDFReal, bell, div_eq_mul_inv, mul_comm]

lemma standard_integrable_pow (n : ℕ) : Integrable (fun z : ℝ => z^n) standard := by
  rw [standard, ProbabilityTheory.gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (ProbabilityTheory.measurable_gaussianPDF _ _)
      (.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
  simp_rw [ProbabilityTheory.toReal_gaussianPDF, pdf_weight, smul_eq_mul]
  convert (integrable_bell_pow n).const_mul (√(2*π))⁻¹ using 1
  ext; ring

lemma bell_moment (n : ℕ) : (∫ z : ℝ, z^n * bell z) = ((-1:ℝ)^n + 1) * moment n := by
  rw [← integral_add_compl measurableSet_Iic (integrable_bell_pow n) (s := Iic 0),
    compl_Iic]
  have he := integral_comp_neg_Ioi 0 (fun z : ℝ => z^n * bell z)
  simp only [neg_zero] at *
  rw [← he]
  have h (z : ℝ) : (-z)^n * bell (-z) = (-1:ℝ)^n * (z^n*bell z) := by
    rw [neg_eq_neg_one_mul z, mul_pow]
    simp [bell, mul_assoc]
  simp_rw [h, integral_const_mul]
  unfold moment
  ring

lemma standard_moment (n : ℕ) : (∫ z, z^n ∂standard) =
    (√(2*π))⁻¹ * (((-1:ℝ)^n + 1) * moment n) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [pdf_weight, smul_eq_mul, show ∀ z : ℝ, (√(2*π))⁻¹ * bell z * z^n =
      (√(2*π))⁻¹ * (z^n * bell z) from fun z => by ring, integral_const_mul]
  rw [bell_moment]

lemma standard_four_moments :
    (∫ z : ℝ, z ∂standard) = 0 ∧ (∫ z : ℝ, z^2 ∂standard) = 1 ∧
    (∫ z : ℝ, z^3 ∂standard) = 0 ∧ (∫ z : ℝ, z^4 ∂standard) = 3 := by
  have h0 := standard_moment 0
  have h2 := moment_step 0
  have h4 := moment_step 2
  norm_num at h0 h2 h4
  refine ⟨by simpa using standard_moment 1, ?_, by convert standard_moment 3 using 1; norm_num, ?_⟩
  · rw [standard_moment, h2]
    norm_num
    linarith only [h0]
  · rw [standard_moment, h4, h2]
    norm_num
    nlinarith only [h0]

def cubic (a b c d z : ℝ) := ((a+b*z)+c*z^2)+d*z^3

lemma cubic_int (a b c d : ℝ) : Integrable (cubic a b c d) standard := by
  have h1 : Integrable (fun z : ℝ => z) standard := by simpa using standard_integrable_pow 1
  exact (((integrable_const a).add (h1.const_mul b)).add
    ((standard_integrable_pow 2).const_mul c)).add ((standard_integrable_pow 3).const_mul d)

lemma cubic_mean (a b c d : ℝ) : (∫ z, cubic a b c d z ∂standard) = a+c := by
  have h1 : Integrable (fun z : ℝ => z) standard := by simpa using standard_integrable_pow 1
  have hab : Integrable (fun z : ℝ => a+b*z) standard := (integrable_const a).add (h1.const_mul _)
  have habc : Integrable (fun z : ℝ => a+b*z+c*z^2) standard :=
    hab.add ((standard_integrable_pow 2).const_mul _)
  obtain ⟨hm1, hm2, hm3, _⟩ := standard_four_moments
  unfold cubic
  rw [integral_add habc ((standard_integrable_pow 3).const_mul _),
    integral_add hab ((standard_integrable_pow 2).const_mul _),
    integral_add (integrable_const _) (h1.const_mul _)]
  rw [integral_const_mul b (fun z : ℝ => z)]
  simp [integral_const_mul, hm1, hm2, hm3]

end PerceptualBiases
