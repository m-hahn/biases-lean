import PerceptualBiases.Model
import PerceptualBiases.Moments

/-! # The MAP case of Theorem 1 with a controlled fourth-order remainder

`G` is the inverse encoding and `q(y) = log(prior(G(y)))`. The hypotheses
bound Taylor remainders of these input functions, independently of the noise
and the decision rule. In particular a fourth-order bound is imposed on the
third-degree Taylor polynomial of G.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped NNReal Topology
namespace PerceptualBiases

def mapDrift (G q : ℝ → ℝ) (y : ℝ) := deriv G y * deriv q y

structure MAPRegularAt (G q : ℝ → ℝ) (y K : ℝ) : Prop where
  nonneg : 0 ≤ K
  score_bound : ∀ u, |deriv q u| ≤ K
  slope_bound : ∀ u, |deriv G u| ≤ K
  score_lipschitz : ∀ u m, |deriv q u - deriv q m| ≤ K * |u-m|
  inverse_quadratic : ∀ u m, |G u - G m - deriv G m*(u-m)| ≤ K*(u-m)^2
  inverse_quartic : ∀ h, |G (y+h) - (G y + deriv G y*h + deriv (deriv G) y/2*h^2 +
    deriv (deriv (deriv G)) y/6*h^3)| ≤ K*h^4
  drift_quadratic : ∀ h, |mapDrift G q (y+h) - (mapDrift G q y + deriv (mapDrift G q) y*h)| ≤ K*h^2

/-- Fermat's theorem at a MAP action in sensory coordinates. -/
theorem map_stationary {q : ℝ → ℝ} {t m u : ℝ} (ht : 0 < t)
    (hq : DifferentiableAt ℝ q u)
    (hmax : ∀ z, q z - (z-m)^2/(2*t) ≤ q u - (u-m)^2/(2*t)) :
    u - m = t * deriv q u := by
  have h : IsLocalMax (fun z => q z - (z-m)^2/(2*t)) u := .of_forall hmax
  have he := h.hasDerivAt_eq_zero
    (hq.hasDerivAt.sub ((((hasDerivAt_id u).sub_const m).pow 2).div_const (2*t)))
  dsimp at he
  field_simp [ht.ne'] at he
  nlinarith

private theorem map_shift_bound {G q : ℝ → ℝ} {y K u m t : ℝ} (reg : MAPRegularAt G q y K)
    (ht : 0 ≤ t) (hmode : u-m = t*deriv q u) :
    |G u - G m - t*mapDrift G q m| ≤ (2*K^3)*t^2 := by
  have hdist : |u-m| ≤ t*K := by
    rw [hmode, abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (reg.score_bound _) ht
  have hdist2 := pow_le_pow_left₀ (abs_nonneg _) hdist 2
  rw [sq_abs] at hdist2
  have hc := (reg.inverse_quadratic u m).trans (mul_le_mul_of_nonneg_left hdist2 reg.nonneg)
  have he : |deriv G m * t * (deriv q u - deriv q m)| ≤ K*t * (K*(t*K)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg ht]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (reg.slope_bound _) ht)
      ((reg.score_lipschitz _ _).trans (mul_le_mul_of_nonneg_left hdist reg.nonneg))
      (abs_nonneg _) (mul_nonneg reg.nonneg ht)
  calc
    _ = |(G u-G m-deriv G m*(u-m)) + deriv G m*t*(deriv q u-deriv q m)| := by
      congr 1; rw [hmode]; unfold mapDrift; ring
    _ ≤ _ := (abs_add_le ..).trans (add_le_add hc he) |>.trans (by ring_nf; rfl)

/-- Expected MAP bias for Gaussian sensory noise σZ. A measurable selection
of posterior modes suffices, so uniqueness is unnecessary. -/
theorem theorem1_map {G q : ℝ → ℝ} {y K : ℝ} (reg : MAPRegularAt G q y K)
    (hq : Differentiable ℝ q) (mode : ℝ → ℝ → ℝ)
    (hmeas : ∀ σ > 0, Measurable fun z => G (mode σ (y+σ*z)))
    (hmax : ∀ σ > 0, ∀ m z, q z - (z-m)^2/(2*σ^2) ≤
      q (mode σ m) - (mode σ m-m)^2/(2*σ^2)) :
    (fun σ => (∫ z, G (mode σ (y+σ*z)) ∂standard) - G y -
      σ^2*(mapDrift G q y + deriv (deriv G) y/2))
      =O[𝓝[>] (0:ℝ)] (fun σ => σ^4) := by
  apply IsBigO.of_bound (2*K^3 + 4*K)
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  change 0 < σ at hσ
  let P := cubic (G y + σ^2*mapDrift G q y)
    (σ*deriv G y + σ^3*deriv (mapDrift G q) y)
    (σ^2*deriv (deriv G) y/2) (σ^3*deriv (deriv (deriv G)) y/6)
  let A := fun z => G (mode σ (y+σ*z))
  let E := fun z : ℝ => (2*K^3)*σ^4 + (K*σ^4)*z^2 + (K*σ^4)*z^4
  have hpt (z : ℝ) : |A z - P z| ≤ E z := by
    let m := y+σ*z
    have hu := map_shift_bound reg (sq_nonneg σ)
      (map_stationary (sq_pos_of_pos hσ) (hq _) (hmax σ hσ m))
    have hg := reg.inverse_quartic (σ*z)
    have hh := reg.drift_quadratic (σ*z)
    rw [abs_le] at hu hg hh
    change |G (mode σ m) - _| ≤ _
    unfold P cubic E
    dsimp [m] at *
    apply abs_le.mpr
    constructor <;> nlinarith [hu.1, hu.2, hg.1, hg.2,
      mul_le_mul_of_nonneg_left hh.1 (sq_nonneg σ), mul_le_mul_of_nonneg_left hh.2 (sq_nonneg σ)]
  have he2 : Integrable (fun z : ℝ => (2*K^3)*σ^4 + (K*σ^4)*z^2) standard :=
    (integrable_const _).add ((standard_integrable_pow 2).const_mul _)
  have he : Integrable E standard := he2.add ((standard_integrable_pow 4).const_mul _)
  have hdiff : Integrable (fun z => A z-P z) standard := he.mono'
    ((hmeas σ hσ).aestronglyMeasurable.sub (cubic_int ..).aestronglyMeasurable)
    (.of_forall hpt)
  have ha : Integrable A standard := by
    convert hdiff.add (cubic_int (G y + σ^2*mapDrift G q y) _ _ _) using 1
    ext z; change _ = A z - P z + P z; ring
  have bound := norm_integral_le_of_norm_le he (f := fun z => A z-P z) (.of_forall hpt)
  rw [integral_sub ha (cubic_int ..), cubic_mean] at bound
  unfold E at bound
  rw [integral_add he2 ((standard_integrable_pow 4).const_mul _),
    integral_add (integrable_const _) ((standard_integrable_pow 2).const_mul _),
    integral_const_mul (K*σ^4) (fun z : ℝ => z^2),
    integral_const_mul (K*σ^4) (fun z : ℝ => z^4), standard_four_moments.2.1,
    standard_four_moments.2.2.2, integral_const] at bound
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, Real.norm_eq_abs] at bound
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ σ^4)]
  change |(∫ z, A z ∂standard) - G y - _| ≤ _
  convert bound using 1
  · congr 1; ring
  · ring

end PerceptualBiases
