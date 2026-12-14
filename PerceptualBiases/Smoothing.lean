import PerceptualBiases.Model
import PerceptualBiases.Moments

/-! # Gaussian averaging and the transfer to the true stimulus

The order-four encoding estimate follows by averaging a Taylor polynomial of
the inverse encoding. Applying the same argument over the stimulus noise
gives the mixed σ²τ² error. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace PerceptualBiases

private lemma polynomial_error (f : ℝ → ℝ) (a b c d : ℝ) {H : ℝ → ℝ}
    (hi : Integrable f standard) (hH : Integrable H standard)
    (h : ∀ z, |f z-cubic a b c d z| ≤ H z) :
    |(∫ z, f z ∂standard) - (a+c)| ≤ ∫ z, H z ∂standard := by
  have he := norm_integral_le_of_norm_le (f := fun z => f z-cubic a b c d z) hH (.of_forall h)
  rwa [integral_sub hi (cubic_int ..), cubic_mean, Real.norm_eq_abs] at he

theorem smooth_fourth {f : ℝ → ℝ} (y σ a b c d K : ℝ)
    (hi : Integrable (fun z => f (y+σ*z)) standard)
    (h : ∀ v, |f (y+v)-cubic a b c d v| ≤ K*v^4) :
    |(∫ z, f (y+σ*z) ∂standard) - (a+σ^2*c)| ≤ 3*K*σ^4 := by
  have he := polynomial_error _ a (b*σ) (σ^2*c) (d*σ^3) hi
    ((standard_integrable_pow 4).const_mul (K*σ^4)) (fun z => by
      convert h (σ*z) using 1
      · congr 2; unfold cubic; ring
      · ring)
  rw [integral_const_mul, standard_four_moments.2.2.2] at he
  linarith

theorem smooth_second {f : ℝ → ℝ} (y σ a b K : ℝ)
    (hi : Integrable (fun z => f (y+σ*z)) standard)
    (h : ∀ v, |f (y+v)-(a+b*v)| ≤ K*v^2) :
    |(∫ z, f (y+σ*z) ∂standard) - a| ≤ K*σ^2 := by
  have he := polynomial_error _ a (b*σ) 0 0 hi
    ((standard_integrable_pow 2).const_mul (K*σ^2)) (fun z => by
      convert h (σ*z) using 1
      · congr 2; unfold cubic; ring
      · ring)
  simpa only [integral_const_mul, standard_four_moments.2.1, mul_one, add_zero] using he

/-- Fubini in standardized coordinates for m=F(θ+τZ)+σW. -/
theorem response_expectation (F rule : ℝ → ℝ) (θ σ τ : ℝ)
    (hF : Measurable F) (hr : Measurable rule)
    (hi : Integrable (fun e : ℝ × ℝ => rule (F (θ+τ*e.1)+σ*e.2)) (standard.prod standard)) :
    (∫ m, rule m ∂response F θ ⟨σ^2, sq_nonneg σ⟩ ⟨τ^2, sq_nonneg τ⟩) =
      ∫ z, ∫ w, rule (F (θ+τ*z)+σ*w) ∂standard ∂standard := by
  have hscale (v : ℝ) : standard.map (fun x => v*x) = gaussianReal 0 ⟨v^2, sq_nonneg v⟩ := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  rw [response, ← hscale σ, ← hscale τ, Measure.map_prod_map standard standard (by fun_prop) (by fun_prop),
    integral_map (φ := fun e : ℝ × ℝ => F (θ+e.1)+e.2) (by fun_prop) hr.aestronglyMeasurable,
    integral_map (φ := Prod.map (fun z : ℝ => τ*z) (fun w : ℝ => σ*w)) (by fun_prop)
      (by exact (show Measurable (fun e : ℝ × ℝ => rule (F (θ+e.1)+e.2)) by fun_prop).aestronglyMeasurable)]
  exact integral_prod _ hi

/-- Supplement Eqs. (102)–(103), with a finite-noise bound. Here C(x)
is the second derivative of G at F(x). All hypotheses concern the input
functions or ordinary integrability. -/
theorem encoding_error_bound (F G C : ℝ → ℝ) (θ σ τ K L : ℝ)
    (hinv : Function.LeftInverse G F) (hF : Measurable F) (hG : Measurable G)
    (hi : Integrable (fun e : ℝ × ℝ => G (F (θ+τ*e.1)+σ*e.2)) (standard.prod standard))
    (hinner : ∀ x, Integrable (fun w => G (F x+σ*w)) standard)
    (hcurv : Integrable (fun z => C (θ+τ*z)) standard)
    (htaylor : ∀ x, ∃ b d, ∀ h, |G (F x+h)-cubic (G (F x)) b (C x/2) d h| ≤ K*h^4)
    (hC : ∃ b, ∀ h, |C (θ+h)-(C θ+b*h)| ≤ L*h^2) :
    |bias (response F θ ⟨σ^2, sq_nonneg σ⟩ ⟨τ^2, sq_nonneg τ⟩) G θ - σ^2*C θ/2| ≤
      3*K*σ^4 + σ^2/2*(L*τ^2) := by
  let a := fun z : ℝ => ∫ w, G (F (θ+τ*z)+σ*w) ∂standard
  let b := fun z : ℝ => θ+τ*z+σ^2/2*C (θ+τ*z)
  have he (z : ℝ) : |a z-b z| ≤ 3*K*σ^4 := by
    obtain ⟨b₁,d,h⟩ := htaylor (θ+τ*z)
    have h' := smooth_fourth (F (θ+τ*z)) σ _ b₁ _ d K (hinner _) h
    rw [hinv] at h'
    convert h' using 1
    congr 2; dsimp [b]; ring
  have hz : Integrable (fun z : ℝ => z) standard := by simpa using standard_integrable_pow 1
  have hlin : Integrable (fun z : ℝ => θ+τ*z) standard := (integrable_const θ).add (hz.const_mul τ)
  have hb : Integrable b standard := hlin.add (hcurv.const_mul _)
  have hmean := norm_integral_le_of_norm_le (f := fun z => a z-b z) (μ := standard)
    (integrable_const (3*K*σ^4)) (.of_forall he)
  have ha : Integrable a standard := hi.integral_prod_left
  rw [integral_sub ha hb] at hmean
  obtain ⟨b₁,h⟩ := hC
  have hc := smooth_second θ τ _ b₁ L hcurv h
  have hbmean : (∫ z, b z ∂standard) = θ+σ^2/2*(∫ z, C (θ+τ*z) ∂standard) := by
    unfold b
    rw [integral_add hlin (hcurv.const_mul _), integral_add (integrable_const θ) (hz.const_mul τ),
      integral_const_mul τ (fun z : ℝ => z), integral_const_mul, standard_four_moments.1]
    simp
  rw [hbmean] at hmean
  simp only [Real.norm_eq_abs, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hmean
  rw [bias, response_expectation F G θ σ τ hF hG hi]
  change |(∫ z, a z ∂standard) - θ - σ^2*C θ/2| ≤ _
  rw [abs_le] at hc hmean ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hc.1 (sq_nonneg σ),
    mul_le_mul_of_nonneg_left hc.2 (sq_nonneg σ), hmean.1,hmean.2]

/-- Transfer a decoding coefficient from a measurement to the true stimulus.
For a coefficient of order σ²+τ², quadratic Taylor bounds of that order
in the two coordinates give a fourth-order transfer error. -/
theorem coefficient_transfer_bound (F f : ℝ → ℝ) (θ σ τ K L : ℝ)
    (hF : Measurable F) (hf : Measurable f)
    (hi : Integrable (fun e : ℝ × ℝ => f (F (θ+τ*e.1)+σ*e.2)) (standard.prod standard))
    (hinner : ∀ x, Integrable (fun w => f (F x+σ*w)) standard)
    (houter : Integrable (fun z => f (F (θ+τ*z))) standard)
    (hlocal : ∀ x, ∃ b, ∀ h, |f (F x+h)-(f (F x)+b*h)| ≤ K*h^2)
    (htrue : ∃ b, ∀ h, |f (F (θ+h))-(f (F θ)+b*h)| ≤ L*h^2) :
    |(∫ m, f m ∂response F θ ⟨σ^2, sq_nonneg σ⟩ ⟨τ^2, sq_nonneg τ⟩) - f (F θ)| ≤
      K*σ^2 + L*τ^2 := by
  let a := fun z : ℝ => ∫ w, f (F (θ+τ*z)+σ*w) ∂standard
  let g := fun z : ℝ => f (F (θ+τ*z))
  have he (z : ℝ) : |a z-g z| ≤ K*σ^2 := by
    obtain ⟨b,h⟩ := hlocal (θ+τ*z)
    exact smooth_second _ σ _ b K (hinner _) h
  have hmean := norm_integral_le_of_norm_le (f := fun z => a z-g z) (μ := standard)
    (integrable_const (K*σ^2)) (.of_forall he)
  have ha : Integrable a standard := hi.integral_prod_left
  rw [integral_sub ha houter] at hmean
  simp only [Real.norm_eq_abs, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul] at hmean
  obtain ⟨b,h⟩ := htrue
  have hout := smooth_second (f := f ∘ F) θ τ _ b L houter h
  change |(∫ z, g z ∂standard) - f (F θ)| ≤ L*τ^2 at hout
  rw [response_expectation F f θ σ τ hF hf hi]
  exact (abs_sub_le (∫ z, a z ∂standard) (∫ z, g z ∂standard) _).trans (add_le_add hmean hout)

end PerceptualBiases
