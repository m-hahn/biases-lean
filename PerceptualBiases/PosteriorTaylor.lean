import PerceptualBiases.LikelihoodTaylor

/-! # The standardized posterior density and its odd part

This identifies the marginal local profile with the original observer's
posterior, including its normalization. Taylor bounds on that profile at
positive and negative noise scale give the error used in the Bayes equation.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PerceptualBiases

def marginalProfile (F prior : ℝ → ℝ) (x r B k d c l z h : ℝ) :=
  ∫ w, localProfile F prior x r B k d z (c*z+l*w) h ∂standard

def profileScale (prior : ℝ → ℝ) (x c ρ : ℝ) := prior x * |c| * (√(2*π*ρ^2))⁻¹

private lemma affine_integral (g : ℝ → ℝ) (a c : ℝ) (hc : c ≠ 0) :
    (∫ q, g q) = |c| * (∫ w, g (a+c*w)) := by
  have h := MeasureTheory.Measure.integral_comp_mul_left (fun q => g (a+q)) c
  simp only [integral_add_left_eq_self, smul_eq_mul, abs_inv] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul]

/-- Exact marginalization over the independent orthogonal coordinate. The
stimulus noise may be zero. The sensory noise scale is nonzero. -/
theorem posterior_eq_profile (F prior : ℝ → ℝ) (x r b B k d c l z h : ℝ)
    (hF : Measurable F) (hr : r ≠ 0) (hh : h ≠ 0) (hp : prior x ≠ 0)
    (hc : c ≠ 0) (hrot : c^2+l^2 = 1) (hd : d = r*B*c+b*l) (ho : b*c = r*B*l) :
    posterior F prior ⟨(h*r)^2,sq_nonneg _⟩ ⟨(h*b)^2,sq_nonneg _⟩ (F x) (x+h*d*z+h^2*k) =
      profileScale prior x c (h*r) * bell z * marginalProfile F prior x r B k d c l z h := by
  let a := x+h*d*z+h^2*k
  let N := (√(2*π*(h*r)^2))⁻¹
  let T := (√(2*π))⁻¹
  let g := fun q => prior a * bell ((F (a+h*b*q)-F x)/(h*r)) * bell q
  have hm : standard.map (fun q : ℝ => h*b*q) = gaussianReal 0 ⟨(h*b)^2,sq_nonneg _⟩ := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  have hpdf (q : ℝ) : gaussianPDFReal (F (a+h*b*q)) ⟨(h*r)^2,sq_nonneg _⟩ (F x) =
      N*bell ((F (a+h*b*q)-F x)/(h*r)) := by
    unfold gaussianPDFReal bell
    dsimp [N]
    congr 2
    field_simp
    ring
  change prior a * (∫ e, gaussianPDFReal (F (a+e)) _ (F x) ∂_) = _
  rw [← hm, integral_map (φ := fun q : ℝ => h*b*q) (by fun_prop)
    (by unfold gaussianPDFReal; exact (show Measurable _ by fun_prop).aestronglyMeasurable)]
  simp_rw [hpdf]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [pdf_weight, smul_eq_mul]
  have hi : prior a * (∫ q, (√(2*π))⁻¹*bell q*(N*bell ((F (a+h*b*q)-F x)/(h*r)))) =
      T*N*(∫ q, g q) := by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; ext q; dsimp [g,T]; ring
  rw [hi, affine_integral g (-l*z) c hc]
  have he (w : ℝ) : g (-l*z+c*w) = prior x * bell z * bell w *
      localProfile F prior x r B k d z (c*z+l*w) h :=
    localProfile_density F prior x r b B k d c l z w h hh hp hrot hd ho
  simp_rw [he]
  unfold marginalProfile profileScale
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [pdf_weight, smul_eq_mul, mul_assoc, integral_const_mul]
  dsimp [N,T]
  ring_nf

/-- A two-sided cubic Taylor error for the marginal profile supplies an
order-four error for the odd posterior. The even Taylor terms cancel. -/
theorem posterior_odd_taylor_bound (F prior : ℝ → ℝ) (x r b B k d c l z h S C A Q H : ℝ)
    (hF : Measurable F) (hr : r ≠ 0) (hh : 0 < h) (hd₀ : 0 ≤ d) (hp : 0 < prior x)
    (hc : c ≠ 0) (hB : B ≠ 0) (hrot : c^2+l^2 = 1)
    (hd : d = r*B*c+b*l) (ho : b*c = r*B*l) (hc' : d*c = r*B)
    (htaylor : ∀ u ∈ ({h,-h} : Set ℝ),
      |marginalProfile F prior x r B k d c l z u -
        (A + u*(∫ w : ℝ, (S*d*z - k/(r*B)*(c*z+l*w) + r*C/(2*B)*(c*z+l*w)^3) ∂standard)
          + Q*u^2)| ≤ H*|u|^3) :
    |oddPart (posterior F prior ⟨(h*r)^2,sq_nonneg _⟩ ⟨(h*b)^2,sq_nonneg _⟩ (F x))
        (x+h^2*k) (h*d) (h*d/(2*profileScale prior x c (h*r))) z -
      oddApprox (h^2*(d^2*S + 3/2*r^2*C*(1-c^2) - k)) (h^2*r^2*C/2*c^2) z| ≤
      d * bell z * H * h^4 := by
  have Hplus := posterior_eq_profile F prior x r b B k d c l z h hF hr hh.ne' hp.ne' hc hrot hd ho
  have Hminus := posterior_eq_profile F prior x r b B k d c l z (-h) hF hr (neg_ne_zero.mpr hh.ne')
    hp.ne' hc hrot hd ho
  have hn : (-h)^2 = h^2 := by ring
  simp only [neg_mul, neg_sq, hn] at Hminus
  have hscale : profileScale prior x c (-(h*r)) = profileScale prior x c (h*r) := by simp [profileScale]
  rw [hscale] at Hminus
  let N := profileScale prior x c (h*r)
  have hN : 0 < N := by dsimp [N, profileScale]; positivity
  let P := marginalProfile F prior x r B k d c l z
  let L := S*d*z - k/(r*B)*c*z + r*C/(2*B)*((c*z)^3 + 3*c*z*l^2)
  have ht := htaylor h (by simp)
  have ht' := htaylor (-h) (by simp)
  simp only [profile_derivative_average, abs_neg, abs_of_pos hh, neg_sq] at ht ht'
  change |P h-(A+h*L+Q*h^2)| ≤ H*h^3 at ht
  change |P (-h)-(A+ -h*L+Q*h^2)| ≤ H*h^3 at ht'
  have hdiff : |P h-P (-h)-2*h*L| ≤ 2*(H*h^3) := by
    rw [abs_le] at ht ht' ⊢
    constructor <;> linarith [ht.1,ht.2,ht'.1,ht'.2]
  have hfac : 0 ≤ h*d*bell z/2 :=
    div_nonneg (mul_nonneg (mul_nonneg hh.le hd₀) (exp_pos _).le) (by norm_num)
  have hs := mul_le_mul_of_nonneg_left hdiff hfac
  rw [← abs_of_nonneg hfac, ← abs_mul] at hs
  rw [abs_of_nonneg hfac] at hs
  have hcoef := mixed_odd_coefficients S k r B C d c l z hr hB hc' hrot
  unfold oddPart oddApprox
  rw [show x+h^2*k+h*d*z = x+h*d*z+h^2*k by ring,
      show x+h^2*k-h*d*z = x+ -(h*d*z)+h^2*k by ring, Hplus, Hminus]
  change |h*d/(2*N)*(N*bell z*P h-N*bell z*P (-h)) - _| ≤ _
  convert hs using 1
  · congr 1
    have hpoly : h^2*(d^2*S+3/2*r^2*C*(1-c^2)-k)*z + h^2*r^2*C/2*c^2*z^3 =
        h^2*(d*L) := by
      rw [show d*L = _ from hcoef]
      ring
    rw [hpoly]
    field_simp [hN.ne']
    ring
  · ring

end PerceptualBiases
