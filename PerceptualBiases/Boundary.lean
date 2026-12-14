import PerceptualBiases.Model
import PerceptualBiases.Moments

/-! # Upper truncation and the regression term of Theorem 3

For quadratic loss, conditioning a Gaussian posterior on an upper cutoff
gives an explicit Bayes action. We integrate it over sensory noise. The
boundary coefficient is strictly positive and disappears as the standardized
distance grows. This calculation includes observations above the cutoff.
-/

noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace PerceptualBiases.Boundary

def mass (d : ℝ) := ∫ z in Iic d, bell z
def mills (d : ℝ) := bell d / mass d

private lemma bell_int : Integrable bell := integrable_exp_neg_mul_sq (by norm_num)
private lemma first_int : Integrable fun z => z * bell z :=
  integrable_mul_exp_neg_mul_sq (by norm_num)

lemma mass_pos (d : ℝ) : 0 < mass d := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ => (exp_pos _).le)
    bell_int.integrableOn).2
  have hs : Function.support bell = univ := eq_univ_of_forall fun _ => (exp_pos _).ne'
  change 0 < volume (Function.support bell ∩ Iic d)
  simp [hs]

lemma mass_mono : Monotone mass := fun _ _ hab => setIntegral_mono_set bell_int.integrableOn
  (.of_forall fun _ => (exp_pos _).le) (.of_forall (Iic_subset_Iic.mpr hab))

lemma mills_pos (d : ℝ) : 0 < mills d := div_pos (exp_pos _) (mass_pos d)
lemma mills_measurable : Measurable mills := by
  exact (show Continuous bell by unfold bell; fun_prop).measurable.div mass_mono.measurable

private lemma bell_limit : Tendsto bell atTop (𝓝 0) :=
  tendsto_exp_atBot.comp ((tendsto_pow_atTop (n := 2) (by decide : 2 ≠ 0)).const_mul_atTop_of_neg
    (by norm_num : -(1/2 : ℝ) < 0))

theorem mills_limit : Tendsto mills atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun x => (mills_pos x).le) _ (by simpa using bell_limit.div_const (mass 0))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact div_le_div_of_nonneg_left (exp_pos _).le (mass_pos 0) (mass_mono hx)

/-- The numerator of the truncated Gaussian mean, by the fundamental theorem of calculus. -/
theorem firstMoment (d : ℝ) : (∫ z in Iic d, z * bell z) = -bell d := by
  have hd (z : ℝ) : HasDerivAt (fun x => -bell x) (z * bell z) z := by
    convert (((hasDerivAt_pow 2 z).const_mul (-(1/2 : ℝ))).exp.neg) using 1
    unfold bell
    ring
  have hb : Tendsto bell atBot (𝓝 0) := by
    have := bell_limit.comp tendsto_neg_atBot_atTop
    apply this.congr' (.of_forall fun x => ?_)
    simp [bell, Function.comp_def]
  simpa using integral_Iic_of_hasDerivAt_of_tendsto' (a := d) (fun x _ => hd x)
    first_int.integrableOn hb.neg

/-- Exact conditional minimization of squared loss. The posterior stimulus
is `m+h*z` for standard normal z truncated at `d`. -/
theorem quadratic_action (m h d b : ℝ) :
    (∫ z in Iic d, (m+h*z-(m-h*mills d))^2 * bell z) ≤
      ∫ z in Iic d, (m+h*z-b)^2 * bell z := by
  have risk (a : ℝ) : (∫ z in Iic d, (m+h*z-a)^2 * bell z) =
      h^2 * (∫ z in Iic d, z^2 * bell z) +
        (2*h*(m-a)) * (-bell d) + (m-a)^2 * mass d := by
    have he (z : ℝ) : (m+h*z-a)^2 * bell z =
        h^2*(z^2*bell z) + (2*h*(m-a))*(z*bell z) + (m-a)^2*bell z := by ring
    simp_rw [he]
    have h1 := (integrable_bell_pow 2).const_mul (h^2)
    have h2 := first_int.const_mul (2*h*(m-a))
    have h3 := bell_int.const_mul ((m-a)^2)
    have h12 : IntegrableOn (fun z => h^2*(z^2*bell z) + (2*h*(m-a))*(z*bell z)) (Iic d) :=
      h1.integrableOn.add h2.integrableOn
    rw [integral_add h12 h3.integrableOn,
      integral_add h1.integrableOn h2.integrableOn, integral_const_mul, integral_const_mul,
      integral_const_mul, firstMoment]
    rfl
  rw [risk, risk, ← sub_nonneg]
  have he : bell d = mills d * mass d := by unfold mills; field_simp [(mass_pos d).ne']
  rw [he]
  nlinarith only [mul_nonneg (sq_nonneg (b - (m-h*mills d))) (mass_pos d).le]

/-- An elementary tail estimate, also valid to the right of the cutoff. -/
lemma mills_le (y : ℝ) : mills y ≤ exp (max (-y) 0 + 1/2) := by
  let c := bell y / exp (max (-y) 0 + 1/2)
  have hc : ∀ z ∈ Icc (y-1) y, c ≤ bell z := by
    intro z ⟨hl, hr⟩
    unfold c bell
    rw [← exp_sub, exp_le_exp]
    have hu : 0 ≤ y-z := by linarith
    have hv : y-z ≤ 1 := by linarith
    have hq : (y-z)^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 1+(y-z) by linarith)]
    rcases le_or_gt 0 y with hy | hy
    · nlinarith [le_max_right (-y) 0, mul_nonneg hy hu]
    · nlinarith [le_max_left (-y) 0, mul_nonneg (neg_nonneg.mpr hy.le) (sub_nonneg.mpr hv)]
  have hi := setIntegral_mono_on (μ := volume) (s := Icc (y-1) y)
    ((integrableOn_const (C := c)).2 (Or.inr measure_Icc_lt_top)) bell_int.integrableOn measurableSet_Icc hc
  rw [setIntegral_const, Measure.real, Real.volume_Icc] at hi
  simp at hi
  have hm : (∫ z in Icc (y-1) y, bell z) ≤ mass y :=
    setIntegral_mono_set bell_int.integrableOn (.of_forall fun _ => (exp_pos _).le)
      (.of_forall Icc_subset_Iic_self)
  apply (div_le_iff₀ (mass_pos y)).2
  have := (div_le_iff₀ (exp_pos _)).1 (hi.trans hm)
  linarith

/-- Gaussian normalization, shared by the outer expectation and regression coefficient. -/
def total := ∫ z, bell z
private lemma total_pos : 0 < total := integral_exp_pos bell_int

/-- Positive magnitude of the regression after averaging over noisy observations. -/
def regression (D : ℝ) := (∫ z, mills (D-z) * bell z) / total

private lemma dominated (D z : ℝ) :
    mills (D-z) * bell z ≤ exp (|D| + 3/2) * exp (-(1/4 : ℝ)*z^2) := by
  calc
    _ ≤ exp (max (-(D-z)) 0 + 1/2) * bell z :=
      mul_le_mul_of_nonneg_right (mills_le _) (exp_pos _).le
    _ ≤ _ := by
      unfold bell
      rw [← exp_add, ← exp_add, exp_le_exp]
      have h : max (-(D-z)) 0 ≤ |D| + |z| :=
        max_le (by linarith [neg_abs_le D, le_abs_self z]) (by positivity)
      nlinarith [sq_nonneg (|z|-2), sq_abs z]

private lemma mills_integrable (D : ℝ) : Integrable fun z => mills (D-z)*bell z := by
  apply ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).const_mul
    (exp (|D|+3/2))).mono'
  · exact ((mills_measurable.comp (measurable_const.sub measurable_id)).mul
      (show Continuous bell by unfold bell; fun_prop).measurable).aestronglyMeasurable
  · apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (mills_pos (D-z)) (show 0 < bell z from exp_pos _))]
    exact dominated D z

theorem regression_pos (D : ℝ) : 0 < regression D := by
  apply div_pos _ total_pos
  apply (integral_pos_iff_support_of_nonneg (fun _ => (mul_pos (mills_pos _) (exp_pos _)).le)
    (mills_integrable D)).2
  change 0 < volume (Function.support (fun z => mills (D-z)*bell z))
  have hs : Function.support (fun z => mills (D-z)*bell z) = univ :=
    eq_univ_of_forall (fun z => (mul_pos (mills_pos (D-z)) (exp_pos _)).ne')
  rw [hs]
  simp

/-- At fixed standardized distance from the cutoff the regression is exactly
linear in the noise standard deviation for the locally flat, linear model. -/
theorem theorem3_flat_quadratic (θ σ D : ℝ) :
    (∫ z, ((θ+σ*z) - σ*mills (D-z)) * bell z) / total - θ = -σ * regression D := by
  have he (z : ℝ) : ((θ+σ*z) - σ*mills (D-z)) * bell z =
      (θ*bell z + σ*(z*bell z)) - σ*(mills (D-z)*bell z) := by ring
  have hodd : (∫ z : ℝ, z * bell z) = 0 := by
    have h := integral_neg_eq_self (fun z : ℝ => z * bell z) volume
    have hn (z : ℝ) : -z * bell (-z) = -(z * bell z) := by simp [bell]
    simp_rw [hn, integral_neg] at h
    linarith
  simp_rw [he]
  have h12 : Integrable (fun z => θ*bell z + σ*(z*bell z)) :=
    (bell_int.const_mul θ).add (first_int.const_mul σ)
  rw [integral_sub h12
    ((mills_integrable D).const_mul σ), integral_add (bell_int.const_mul θ) (first_int.const_mul σ),
    integral_const_mul, integral_const_mul, integral_const_mul, hodd]
  change (θ*total+σ*0-σ*_)/total - θ = _
  unfold regression
  field_simp [total_pos.ne']
  ring

theorem regression_limit : Tendsto regression atTop (𝓝 0) := by
  let bound := fun z : ℝ => exp (3/2 : ℝ) * exp (-(1/4 : ℝ)*z^2)
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun D z : ℝ => mills (D-z)*bell z) (f := fun _ => (0:ℝ)) bound
    (.of_forall fun D => (mills_integrable D).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with D hD
      apply Eventually.of_forall
      intro z
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (mills_pos (D-z)) (show 0 < bell z from exp_pos _))]
      calc
        _ ≤ exp (max (-(D-z)) 0 + 1/2) * bell z :=
          mul_le_mul_of_nonneg_right (mills_le _) (exp_pos _).le
        _ ≤ bound z := by
          unfold bound bell
          rw [← exp_add, ← exp_add, exp_le_exp]
          have h : max (-(D-z)) 0 ≤ |z| := max_le (by linarith [le_abs_self z]) (abs_nonneg _)
          nlinarith [sq_nonneg (|z|-2), sq_abs z])
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).const_mul _)
    (.of_forall fun z => by simpa [Function.comp_def, sub_eq_add_neg] using
      (mills_limit.comp (tendsto_atTop_add_const_right atTop (-z) tendsto_id)).mul_const (bell z))
  simpa [regression] using ht.div_const total

end PerceptualBiases.Boundary
