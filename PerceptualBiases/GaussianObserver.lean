import PerceptualBiases.Model
import PerceptualBiases.Moments

/-! # Exact two-noise observer with unit Gaussian prior and identity encoding

Convolving the stimulus and sensory Gaussian noise gives variance s+t.
Completing the square makes the posterior symmetric about m/(1+s+t).
This is a Bayes action for every positive integer loss exponent and for MAP.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped NNReal Topology
namespace PerceptualBiases.GaussianObserver

private def kernel (b x : ℝ) := exp (-b*x^2)

private lemma square_split (a b u v : ℝ) (h : a+b ≠ 0) :
    a*u^2 + b*(v-u)^2 = (a+b)*(u-b*v/(a+b))^2 + a*b/(a+b)*v^2 := by
  field_simp
  ring

private lemma kernel_product (a b u v : ℝ) (h : a+b ≠ 0) :
    kernel a u * kernel b (v-u) =
      kernel (a*b/(a+b)) v * kernel (a+b) (u-b*v/(a+b)) := by
  unfold kernel
  rw [← exp_add, ← exp_add]
  congr 1
  linarith only [square_split a b u v h]

theorem likelihood_shape (t s : ℝ≥0) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ m x, likelihood id t s m x = C * kernel (1/(2*(s+t : ℝ))) (m-x) := by
  have ht' : 0 < (t:ℝ) := ht
  let T := (√(2*π*t))⁻¹
  have hT : 0 < T := by dsimp [T]; positivity
  by_cases hs : s = 0
  · subst s
    refine ⟨T, hT, fun m x => ?_⟩
    simp [likelihood, kernel, gaussianPDFReal, T, div_eq_mul_inv, mul_comm, mul_assoc]
  have hs' : 0 < (s:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  let a := 1/(2*(s:ℝ))
  let b := 1/(2*(t:ℝ))
  let S := (√(2*π*s))⁻¹
  have hab : 0 < a+b := by dsimp [a,b]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hc : a*b/(a+b) = 1/(2*(s+t:ℝ)) := by
    dsimp [a,b]; field_simp; ring
  refine ⟨S*T * (∫ e, kernel (a+b) e), mul_pos (mul_pos hS hT)
    (integral_exp_pos (integrable_exp_neg_mul_sq hab)), fun m x => ?_⟩
  rw [likelihood, integral_gaussianReal_eq_integral_smul hs]
  have he (e : ℝ) : gaussianPDFReal 0 s e • gaussianPDFReal (id (x+e)) t m =
      (S*T * kernel (a*b/(a+b)) (m-x)) * kernel (a+b) (e-b*(m-x)/(a+b)) := by
    rw [mul_assoc (S*T), ← kernel_product a b e (m-x) hab.ne']
    simp only [gaussianPDFReal, smul_eq_mul, id_eq, sub_zero, kernel, S, T, a, b]
    ring_nf
  simp_rw [he, integral_const_mul, integral_sub_right_eq_self, hc]
  ring

def prior := gaussianPDFReal 0 1
def action (t s m : ℝ) := m / (1 + (s+t))

theorem posterior_shape (t s : ℝ≥0) (ht : 0 < t) (m : ℝ) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ x, posterior id prior t s m x =
      C * kernel b (x-action t s m) := by
  obtain ⟨K,hK,hl⟩ := likelihood_shape t s ht
  let a := (1/2:ℝ)
  let b := 1/(2*(s+t:ℝ))
  have hv : 0 < (s+t:ℝ) := add_pos_of_nonneg_of_pos s.coe_nonneg ht
  have hab : 0 < a+b := by dsimp [a,b]; positivity
  have hcenter : b*m/(a+b) = action t s m := by
    dsimp [a,b,action]; field_simp [hv.ne']; ring_nf; simp
  refine ⟨(√(2*π))⁻¹*K * kernel (a*b/(a+b)) m, a+b, ?_, hab, fun x => ?_⟩
  · exact mul_pos (mul_pos (by positivity) hK) (exp_pos _)
  have hprior : prior x = (√(2*π))⁻¹ * kernel a x := by
    simp only [prior, gaussianPDFReal, kernel, a, NNReal.coe_one, mul_one, sub_zero]; ring_nf
  rw [posterior, hl, hprior, ← hcenter]
  calc
    _ = ((√(2*π))⁻¹*K) * (kernel a x * kernel b (m-x)) := by dsimp [b]; ring
    _ = _ := by rw [kernel_product a b x m hab.ne']; ring

theorem map_optimal (t s : ℝ≥0) (ht : 0 < t) (m : ℝ) :
    IsMAP (posterior id prior t s m) (action t s m) := by
  obtain ⟨C,b,hC,hb,hw⟩ := posterior_shape t s ht m
  intro x
  rw [hw, hw, sub_self]
  apply mul_le_mul_of_nonneg_left _ hC.le
  unfold kernel
  apply exp_le_exp.mpr
  nlinarith only [mul_nonneg hb.le (sq_nonneg (x-action t s m))]

private lemma shifted_int (p : ℕ) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable fun z : ℝ => |z-c|^p * kernel b z := by
  have hi : Integrable fun z : ℝ => z^p * kernel b z := by
    simpa [kernel] using integrable_rpow_mul_exp_neg_mul_sq (b := b) hb
      (s := (p:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) p])
  have hi' : Integrable fun z : ℝ => |z|^p * kernel b z := by
    convert hi.norm using 1
    ext z
    simp [Real.norm_eq_abs, abs_mul, abs_pow, kernel]
  have hc : Integrable (fun z : ℝ => |c|^p * kernel b z) := (integrable_exp_neg_mul_sq hb).const_mul _
  apply ((hi'.add hc).const_mul (2^(p-1) : ℝ)).mono' (show Continuous _ by unfold kernel; fun_prop).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  have h := (pow_le_pow_left₀ (abs_nonneg _) (abs_sub z c) p).trans
    (add_pow_le (abs_nonneg z) (abs_nonneg c) p)
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ kernel b z from (exp_pos _).le)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg (z-c)) p) (show 0 ≤ kernel b z from (exp_pos _).le))]
  dsimp only [Pi.add_apply, Pi.mul_apply]
  linarith only [h']

/-- Reflection about the posterior center and convexity of the loss. -/
theorem power_optimal (t s : ℝ≥0) (ht : 0 < t) (m : ℝ) (p : ℕ) :
    IsBayesAction (posterior id prior t s m) p (action t s m) := by
  obtain ⟨C,b,hC,hb,hw⟩ := posterior_shape t s ht m
  let a := action t s m
  intro u
  have risk (r : ℝ) : (∫ x, |x-r|^p * posterior id prior t s m x) =
      C * ∫ z : ℝ, |z-(r-a)|^p * kernel b z := by
    rw [← integral_add_right_eq_self (fun x : ℝ => |x-r|^p * posterior id prior t s m x) a]
    simp_rw [hw]
    have h (z : ℝ) : |z+a-r|^p * (C*kernel b (z+a-action t s m)) =
        C * (|z-(r-a)|^p * kernel b z) := by
      change _ = _; rw [show z+a-action t s m = z by dsimp [a]; ring,
        show z+a-r = z-(r-a) by ring]; ring
    simp_rw [h, integral_const_mul]
  rw [risk, risk, show action t s m - a = 0 from sub_self _]
  apply mul_le_mul_of_nonneg_left _ hC.le
  let d := u-a
  have hzero := shifted_int p hb 0
  have hminus := shifted_int p hb d
  have hplus := shifted_int p hb (-d)
  have href : (∫ z, |z-(-d)|^p * kernel b z) = ∫ z, |z-d|^p * kernel b z := by
    rw [← integral_neg_eq_self (fun z : ℝ => |z-d|^p * kernel b z) volume]
    congr 1; ext z
    rw [show -z-d = -(z-(-d)) by ring, abs_neg]
    simp [kernel]
  have hcv := (convexOn_univ_norm (E := ℝ)).pow (fun x _ => norm_nonneg x) p
  have hpt (z : ℝ) : 2*(|z-(0:ℝ)|^p * kernel b z) ≤
      |z-d|^p*kernel b z + |z-(-d)|^p*kernel b z := by
    have hh := hcv.2 (show z-d ∈ univ from trivial) (show z-(-d) ∈ univ from trivial)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [Pi.pow_apply, smul_eq_mul, Real.norm_eq_abs] at hh
    rw [show (1/2:ℝ)*(z-d)+1/2*(z-(-d)) = z by ring] at hh
    have := mul_le_mul_of_nonneg_right hh (show 0 ≤ kernel b z from (exp_pos _).le)
    simpa only [sub_zero] using (show 2*(|z|^p * kernel b z) ≤ _ by linarith only [this])
  have he := integral_mono (hzero.const_mul 2) (hminus.add hplus) hpt
  simp only [Pi.add_apply, integral_const_mul, integral_add hminus hplus, href] at he
  change _ ≤ ∫ z, |z-d|^p * kernel b z
  linarith


private lemma gaussian_id_integrable (v : ℝ≥0) : Integrable (fun z : ℝ => z) (gaussianReal 0 v) := by
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var]; exact integrable_dirac
  have hv' : 0 < (v:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun _ => gaussianPDF_lt_top)]
  simp_rw [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal, sub_zero]
  have hb : (0:ℝ) < 1/(2*v) := by positivity
  convert (integrable_mul_exp_neg_mul_sq hb).const_mul (√(2*π*v))⁻¹ using 1
  ext; ring_nf

private lemma gaussian_id_mean (v : ℝ≥0) : (∫ z, z ∂gaussianReal 0 v) = 0 := by
  by_cases hv : v = 0
  · simp [hv, gaussianReal_zero_var]
  rw [integral_gaussianReal_eq_integral_smul hv]
  let f := fun z : ℝ => gaussianPDFReal 0 v z • z
  have he (z : ℝ) : f (-z) = -f z := by simp [f, gaussianPDFReal]
  have h := integral_neg_eq_self f volume
  simp_rw [he, integral_neg] at h
  change (∫ z, f z) = 0
  linarith

/-- Frequentist bias at finite noise, even when either variance vanishes. -/
theorem bias_exact (θ : ℝ) (t s : ℝ≥0) :
    bias (response id θ t s) (action t s) θ = -(s+t:ℝ)*θ/(1+(s+t:ℝ)) := by
  let μ := (gaussianReal 0 s).prod (gaussianReal 0 t)
  have hf : Integrable (fun z : ℝ × ℝ => z.1) μ := by
    have h := (gaussian_id_integrable s).mul_prod (integrable_const (μ := gaussianReal 0 t) (1:ℝ))
    simpa [μ] using h
  have hg : Integrable (fun z : ℝ × ℝ => z.2) μ := by
    have h := (integrable_const (μ := gaussianReal 0 s) (1:ℝ)).mul_prod (gaussian_id_integrable t)
    simpa [μ] using h
  have hc : Integrable (fun z : ℝ × ℝ => θ+z.1) μ := (integrable_const θ).add hf
  unfold bias response
  rw [integral_map (by fun_prop) (by exact (continuous_id.div_const _).aestronglyMeasurable)]
  change (∫ z : ℝ × ℝ, (θ+z.1+z.2)/(1+(s+t:ℝ)) ∂μ) - θ = _
  rw [integral_div, integral_add hc hg, integral_add (integrable_const _) hf]
  dsimp [μ]
  rw [integral_fun_snd (fun z : ℝ => z), integral_fun_fst (fun z : ℝ => z)]
  simp only [gaussian_id_mean, smul_zero, add_zero, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul]
  have hd : 0 < 1+(s+t:ℝ) := by positivity
  field_simp
  ring

/-- A uniform two-variance bound for the remainder in main Theorems 1 and 2. -/
theorem mixed_remainder_bound (θ : ℝ) (t s : ℝ≥0) :
    |bias (response id θ t s) (action t s) θ - (s+t:ℝ)*(-θ)| ≤
      2 * |θ| * ((s:ℝ)^2+(t:ℝ)^2+(s:ℝ)*t) := by
  rw [bias_exact, show -(s+t:ℝ)*θ/(1+(s+t:ℝ)) - (s+t:ℝ)*(-θ) =
    (s+t:ℝ)^2*θ/(1+(s+t:ℝ)) by field_simp; ring,
    abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity : 0 < 1+(s+t:ℝ))]
  calc
    _ ≤ (s+t:ℝ)^2 * |θ| := div_le_self (by positivity) (by linarith [s.coe_nonneg, t.coe_nonneg])
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (s:ℝ)) (abs_nonneg θ),
      mul_nonneg (sq_nonneg (t:ℝ)) (abs_nonneg θ)]

end PerceptualBiases.GaussianObserver
