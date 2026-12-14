import PerceptualBiases.Model
import PerceptualBiases.Moments

/-! # From the local posterior expansion to the bias

The odd part of the density around an Lᵖ Bayes action has zero (p−1)st
half-line moment. An explicit error bound on its cubic Gaussian approximation
therefore bounds the decision error. This gives one calculation for the
median and for both parities of the exponent.
-/
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
open scoped Topology
namespace PerceptualBiases

/-- Difference of posterior weights at equal distances on either side of the
action. The positive scale factor allows an unnormalized posterior. -/
def oddPart (density : ℝ → ℝ) (a width scale z : ℝ) :=
  scale * (density (a + width*z) - density (a - width*z))

/-- The Bayes first-order condition for p=n+1. For n=0 it states that the
two posterior tails about the median have equal mass. -/
def Balanced (n : ℕ) (oddDensity : ℝ → ℝ) :=
  (∫ z in Ioi (0 : ℝ), z ^ n * oddDensity z) = 0

/-- The odd Taylor polynomial in standardized stimulus coordinates, multiplied
by the Gaussian weight. The coefficients have stimulus units. -/
def oddApprox (linear cubic z : ℝ) := (linear*z + cubic*z^3) * bell z

lemma oddApprox_moment (n : ℕ) (linear cubic : ℝ) :
    (∫ z in Ioi (0:ℝ), z^n * oddApprox linear cubic z) =
       (linear + (n+2 : ℝ)*cubic) * moment (n+1) := by
  have he (z : ℝ) : z^n * oddApprox linear cubic z =
      linear * (z^(n+1) * bell z) + cubic * (z^(n+3) * bell z) := by
    simp [oddApprox, pow_succ]; ring
  simp_rw [he]
  rw [integral_add ((integrable_bell_pow _).const_mul _).integrableOn
    ((integrable_bell_pow _).const_mul _).integrableOn, integral_const_mul, integral_const_mul]
  change linear * moment (n+1) + cubic * moment ((n+1)+2) = _
  rw [moment_step]
  push_cast
  ring

/-- Quantitative decision bound from a pointwise posterior Taylor remainder.
`v=1/J`, `s=τ²`, `dv=(1/J)′`. The bound can depend on the measurement. -/
theorem decision_error (n : ℕ) {density : ℝ → ℝ} {a x width scale v s score dv : ℝ}
    (balance : Balanced n (oddPart density a width scale))
    (hi : IntegrableOn (fun z => z^n * oddPart density a width scale z) (Ioi 0))
    {envelope : ℝ → ℝ} (hE : IntegrableOn envelope (Ioi 0))
    (hTaylor : ∀ z ∈ Ioi (0:ℝ),
      |z^n * (oddPart density a width scale z -
        oddApprox ((v+s)*score + 3/4*dv*(1-v/(v+s)) - (a-x)) (dv/4*(v/(v+s))) z)|
          ≤ envelope z) :
    |a - x - (mixedTerm (n+1) v s score dv - dv/4)| ≤
      (∫ z in Ioi 0, envelope z) / moment (n+1) := by
  let L := (v+s)*score + 3/4*dv*(1-v/(v+s)) - (a-x)
  let K := dv/4*(v/(v+s))
  have happ : IntegrableOn (fun z : ℝ => z^n * oddApprox L K z) (Ioi 0) := by
    apply Integrable.integrableOn
    convert ((integrable_bell_pow (n+1)).const_mul L).add ((integrable_bell_pow (n+3)).const_mul K) using 1
    ext z
    simp [oddApprox, pow_succ]; ring
  have h := norm_integral_le_of_norm_le (f :=
    fun z : ℝ => z^n * oddPart density a width scale z - z^n * oddApprox L K z) hE (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
      simpa only [Real.norm_eq_abs, ← mul_sub] using hTaylor z hz)
  rw [integral_sub hi happ, balance, zero_sub, norm_neg, oddApprox_moment, Real.norm_eq_abs,
    abs_mul, abs_of_pos (moment_pos _)] at h
  apply (le_div_iff₀ (moment_pos _)).2
  calc
    _ = |-(L + (n+2 : ℝ)*K)| * moment (n+1) := by
      congr 2
      unfold L K mixedTerm
      ring
    _ ≤ _ := by rwa [abs_neg]

/-- Combine an inverse-encoding Taylor estimate, transfer of the local decoding
coefficient to the true stimulus, and the integrated decision error.
The filter may vary both variances jointly, including paths of unequal orders. -/
theorem expected_bias_expansion {ι : Type*} {l : Filter ι} (θ : ℝ)
    (μ : ι → Measure ℝ) (rule inv dec : ι → ℝ → ℝ) (enc target order : ι → ℝ)
    (hint : ∀ᶠ i in l, Integrable (rule i) (μ i) ∧ Integrable (inv i) (μ i) ∧ Integrable (dec i) (μ i))
    (hen : (fun i => bias (μ i) (inv i) θ - enc i) =O[l] order)
    (htr : (fun i => (∫ m, dec i m ∂μ i) - (target i - enc i)) =O[l] order)
    (hdec : (fun i => ∫ m, (rule i m - inv i m - dec i m) ∂μ i) =O[l] order) :
    (fun i => bias (μ i) (rule i) θ - target i) =O[l] order := by
  apply ((hen.add htr).add hdec).congr' _ EventuallyEq.rfl
  filter_upwards [hint] with i h
  obtain ⟨hr, hi, hd⟩ := h
  have hdiff : Integrable (fun m => rule i m - inv i m) (μ i) := hr.sub hi
  simp only [Pi.add_apply, integral_sub hdiff hd, integral_sub hr hi, bias]
  ring

/-- A positive exponent's local interior prediction for the smooth prior. -/
theorem theorem1_lp_coefficient (n : ℕ) (v score dv : ℝ) (hv : v ≠ 0) :
    mixedTerm (n+1) v 0 score dv = v * score + (Loss.power n).weight * dv := by
  rw [mixedTerm_zero_stimulus _ _ _ _ hv]
  unfold Loss.weight
  ring

/-- Local coefficients for Theorem 2 in terms of the first two derivatives
`B,C` of the inverse encoding. Eq. (111) is the independent decoding
calculation in the supplement. Its exponent q is p−1. -/
theorem theorem2_coefficients (p B C t s score : ℝ) :
    t*C/2 + ((s+t*B^2)*score + t*C*(3/2+(p-2)/2*(t*B^2/(t*B^2+s)))) =
      mixedTerm p (t*B^2) s score (2*t*C) := by
  unfold mixedTerm
  ring

end PerceptualBiases
