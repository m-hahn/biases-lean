import PerceptualBiases.Expansion

/-! # The posterior balance equation for integer power losses -/
noncomputable section
open Real MeasureTheory Set Filter Metric
open scoped Topology
namespace PerceptualBiases

/-- Translation and positive rescaling preserve Bayes actions. -/
theorem center_bayes {w : ℝ → ℝ} {a width : ℝ} {p : ℕ}
    (hw : IsBayesAction w p a) (hwidth : 0 < width) :
    IsBayesAction (fun z => w (a+width*z)) p 0 := by
  have risk (b : ℝ) :
      width^p * (∫ z, |z-b|^p*w (a+width*z)) =
      width⁻¹ * ∫ x, |x-(a+width*b)|^p*w x := by
    rw [← integral_const_mul]
    calc
      _ = ∫ z : ℝ, |(width*z+a)-(a+width*b)|^p*w (width*z+a) := by
        congr 1; ext z
        rw [show width*z+a-(a+width*b) = width*(z-b) by ring, abs_mul, mul_pow, abs_of_pos hwidth]
        rw [add_comm a]; ring
      _ = _ := by
        rw [Measure.integral_comp_mul_left (fun u : ℝ => |u+a-(a+width*b)|^p*w (u+a)) width,
          integral_add_right_eq_self (fun x : ℝ => |x-(a+width*b)|^p*w x) a,
          abs_of_pos (inv_pos.mpr hwidth), smul_eq_mul]
  intro b
  apply le_of_mul_le_mul_left (a := width^p) _ (pow_pos hwidth p)
  rw [risk, risk, mul_zero, add_zero]
  exact mul_le_mul_of_nonneg_left (hw _) (inv_nonneg.mpr hwidth.le)

private def lossGradient (n : ℕ) (w : ℝ → ℝ) (z : ℝ) :=
  if 0 < z then -((n+1:ℝ)*z^n*w z) else (n+1:ℝ)*(-z)^n*w z

/-- A Bayes action at the origin has balanced weighted tails. This includes
p=1, since a posterior density assigns the single kink zero mass. -/
theorem bayes_balance_zero (n : ℕ) {w : ℝ → ℝ} (hw : Measurable w)
    (hopt : IsBayesAction w (n+1) 0)
    (hrisk : Integrable fun z : ℝ => |z|^(n+1)*w z)
    (hmoment : Integrable fun z : ℝ => (n+1:ℝ)*(|z|+1)^n*|w z|) :
    Balanced n (fun z => w z-w (-z)) := by
  let f := fun b z : ℝ => |z-b|^(n+1)*w z
  let H := fun z : ℝ => (n+1:ℝ)*(|z|+1)^n*|w z|
  have hg (z : ℝ) (hz : z ≠ 0) : HasDerivAt (fun b => f b z) (lossGradient n w z) 0 := by
    have hl := (hasDerivAt_id (0:ℝ)).const_sub z
    rcases lt_or_gt_of_ne hz with hn | hp
    · have h := (hasDerivAt_abs_neg (by simpa using hn : z-0 < 0)).comp 0 hl
      convert ((h.pow (n+1)).mul_const (w z)) using 1
      simp [lossGradient, (not_lt_of_ge hn.le), abs_of_neg hn]
    · have h := (hasDerivAt_abs_pos (by simpa using hp : 0 < z-0)).comp 0 hl
      convert ((h.pow (n+1)).mul_const (w z)) using 1
      simp [lossGradient, hp, abs_of_pos hp]
  have hlim := hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume) (F := f)
    (x₀ := 0) (bound := H) (ε := 1) zero_lt_one
    (.of_forall fun b => (show Measurable (f b) by unfold f; fun_prop).aestronglyMeasurable)
    (by simpa [f] using hrisk)
    (show Measurable (lossGradient n w) by
      unfold lossGradient; apply Measurable.ite measurableSet_Ioi <;> fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro b hb c hc
      simp only [mem_ball, Real.dist_eq, sub_zero] at hb hc
      simp only [Real.dist_eq, Real.coe_nnabs, f, ← sub_mul, abs_mul]
      have h := abs_pow_sub_pow_le |z-b| |z-c| (n+1)
      simp only [abs_abs, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
      have hbc : abs (|z-b| - |z-c|) ≤ |b-c| := by
        convert abs_abs_sub_abs_le_abs_sub (z-b) (z-c) using 1
        rw [show z-b-(z-c) = -(b-c) by ring, abs_neg]
      have hmx : max |z-b| |z-c| ≤ |z|+1 := max_le
        ((abs_sub z b).trans (by linarith)) ((abs_sub z c).trans (by linarith))
      have h' := (mul_le_mul_of_nonneg_right h (abs_nonneg (w z))).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right hbc (by positivity))
            (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmx n)
            (pow_nonneg (le_max_of_le_left (abs_nonneg _)) n) (by positivity))
          (abs_nonneg _))
      have hH : 0 ≤ H z := by dsimp [H]; positivity
      rw [abs_of_nonneg hH]; dsimp only [H]; linarith only [h'])
    hmoment (by
      have hn : ∀ᵐ z : ℝ, z ≠ 0 := by simp [ae_iff]
      exact hn.mono hg)
  have he := (show IsLocalMin (fun b => ∫ z, f b z) 0 from .of_forall hopt).hasDerivAt_eq_zero hlim.2
  have hJ : IntegrableOn (fun z : ℝ => z^n*w z) (Ioi 0) := by
    apply hmoment.integrableOn.mono' (by exact (show Measurable _ by fun_prop).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    change 0 < z at hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz.le _), abs_of_pos hz]
    have h := pow_le_pow_left₀ hz.le (by linarith : z ≤ z+1) n
    gcongr
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (pow_nonneg (by linarith : 0 ≤ z+1) n)]
  have href : (∫ z in Iic (0:ℝ), lossGradient n w z) = ∫ z in Ioi 0, lossGradient n w (-z) := by
    simpa using (integral_comp_neg_Ioi 0 (lossGradient n w)).symm
  have hpos : (∫ z in Ioi (0:ℝ), lossGradient n w z) =
      -(n+1:ℝ)*(∫ z in Ioi 0, z^n*w z) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz; change 0 < z at hz
    simp [lossGradient, hz]; ring
  have hneg : (∫ z in Ioi (0:ℝ), lossGradient n w (-z)) =
      (n+1:ℝ)*(∫ z in Ioi 0, z^n*w (-z)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    change 0 < z at hz
    simp [lossGradient, not_lt_of_ge hz.le, mul_assoc]
  have hsplit := integral_add_compl (s := Iic 0) measurableSet_Iic hlim.1
  rw [compl_Iic, href, hpos, hneg, he] at hsplit
  have hJ' : IntegrableOn (fun z : ℝ => z^n*w (-z)) (Ioi 0) := by
    have h := (Measure.measurePreserving_neg volume).integrable_comp (hlim.1.aestronglyMeasurable) |>.2 hlim.1
    have h' := h.integrableOn (s := Ioi (0:ℝ))
    apply ((h'.const_mul (n+1:ℝ)⁻¹)).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    change 0 < z at hz
    simp [Function.comp_def, lossGradient, not_lt_of_ge hz.le,
      show (n+1 : ℝ) ≠ 0 by positivity]
    field_simp
    ring
  unfold Balanced
  simp_rw [mul_sub]
  rw [integral_sub hJ hJ']
  apply (mul_left_cancel₀ (show (n+1:ℝ) ≠ 0 by positivity))
  linarith


theorem bayes_balance (n : ℕ) {density : ℝ → ℝ} {a width scale : ℝ}
    (hw : Measurable density) (hw₀ : 0 < width)
    (hopt : IsBayesAction density (n+1) a)
    (hrisk : Integrable fun z : ℝ => |z|^(n+1)*density (a+width*z))
    (hmoment : Integrable fun z : ℝ => (n+1:ℝ)*(|z|+1)^n*|density (a+width*z)|) :
    Balanced n (oddPart density a width scale) := by
  have hb := bayes_balance_zero n (w := fun z : ℝ => density (a+width*z)) (by fun_prop)
    (center_bayes hopt hw₀) hrisk hmoment
  unfold Balanced at hb ⊢
  unfold oddPart
  have he (z : ℝ) : z^n*(scale*(density (a+width*z)-density (a-width*z))) =
      scale*(z^n*(density (a+width*z)-density (a+width*(-z)))) := by rw [mul_neg, ← sub_eq_add_neg]; ring
  simp_rw [he, integral_const_mul, hb, mul_zero]

end PerceptualBiases
