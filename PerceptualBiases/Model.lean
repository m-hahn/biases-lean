import Mathlib

/-! # The real-line observer and the Hahn–Wei bias coefficients

Noise arguments `t` and `s` are sensory and stimulus **variances**.
Derivatives in this file are with respect to the stimulus.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology NNReal

namespace PerceptualBiases

/-- Distribution of the sensory measurement given the stimulus, including stimulus noise. -/
def response (F : ℝ → ℝ) (θ : ℝ) (t s : ℝ≥0) : Measure ℝ :=
  ((gaussianReal 0 s).prod (gaussianReal 0 t)).map (fun e => F (θ + e.1) + e.2)

/-- Frequentist bias of a decision rule with the true stimulus held fixed. -/
def bias (μ : Measure ℝ) (estimate : ℝ → ℝ) (θ : ℝ) : ℝ := (∫ m, estimate m ∂μ) - θ

/-- Supplement Eq. (58). Both expectations use the same response distribution. -/
theorem bias_split {μ : Measure ℝ} {estimate inverse : ℝ → ℝ} (θ : ℝ)
    (he : Integrable estimate μ) (hi : Integrable inverse μ) :
    bias μ estimate θ = bias μ inverse θ + ∫ m, (estimate m - inverse m) ∂μ := by
  rw [bias, bias, integral_sub he hi]
  ring

/-- Likelihood, integrated over the additive stimulus noise as in Eq. (100). -/
def likelihood (F : ℝ → ℝ) (t s : ℝ≥0) (m x : ℝ) : ℝ :=
  ∫ e, gaussianPDFReal (F (x + e)) t m ∂gaussianReal 0 s

/-- Unnormalized posterior density in stimulus coordinates. -/
def posterior (F prior : ℝ → ℝ) (t s : ℝ≥0) (m x : ℝ) : ℝ :=
  prior x * likelihood F t s m x

def IsBayesAction (w : ℝ → ℝ) (p : ℕ) (a : ℝ) : Prop :=
  ∀ b : ℝ, (∫ x, |x - a| ^ p * w x) ≤ ∫ x, |x - b| ^ p * w x

def IsMAP (w : ℝ → ℝ) (a : ℝ) : Prop := ∀ b, w b ≤ w a

inductive Loss
  | map
  /-- Index `n` represents the positive integer exponent `p = n + 1`. -/
  | power (n : ℕ)

def Loss.weight : Loss → ℝ
  | .map => 1 / 4
  | .power n => ((n : ℝ) + 3) / 4

def fisher (F : ℝ → ℝ) (t x : ℝ) := (deriv F x) ^ 2 / t

def interiorTerm (c : ℝ) (prior J : ℝ → ℝ) (x : ℝ) :=
  (J x)⁻¹ * deriv (fun y => log (prior y)) x + c * deriv (fun y => (J y)⁻¹) x

/-- Main Theorem 2, Eq. (101), written with inverse Fisher information `v`. -/
def mixedTerm (p v s score dv : ℝ) :=
  (v + s) * score + (1 + (p - 2) / 4 * (v / (v + s))) * dv

/-- The prior/precision ratio. The precision power depends on the loss. -/
def ppRatio (c : ℝ) (prior J : ℝ → ℝ) (x : ℝ) := prior x / (J x) ^ c

theorem interiorTerm_eq_ratio {prior J : ℝ → ℝ} {x : ℝ} (c : ℝ)
    (hp : DifferentiableAt ℝ prior x) (hj : DifferentiableAt ℝ J x)
    (hp₀ : 0 < prior x) (hj₀ : 0 < J x) :
    interiorTerm c prior J x =
      (J x)⁻¹ / ppRatio c prior J x * deriv (ppRatio c prior J) x := by
  have hd := (hp.hasDerivAt.div (hj.hasDerivAt.rpow_const (p := c) (Or.inl hj₀.ne'))
    (Real.rpow_pos_of_pos hj₀ c).ne').deriv
  unfold interiorTerm ppRatio
  rw [(hp.hasDerivAt.log hp₀.ne').deriv, (hj.hasDerivAt.inv hj₀.ne').deriv, hd,
    Real.rpow_sub_one hj₀.ne']
  field_simp [hp₀.ne', hj₀.ne', (Real.rpow_pos_of_pos hj₀ c).ne']
  ring

/-- P/P direction rule, including a stationary ratio. -/
theorem interiorTerm_sign {prior J : ℝ → ℝ} {x : ℝ} (c : ℝ)
    (hp : DifferentiableAt ℝ prior x) (hj : DifferentiableAt ℝ J x)
    (hp₀ : 0 < prior x) (hj₀ : 0 < J x) :
    SignType.sign (interiorTerm c prior J x) = SignType.sign (deriv (ppRatio c prior J) x) := by
  rw [interiorTerm_eq_ratio c hp hj hp₀ hj₀, sign_mul]
  have h : 0 < (J x)⁻¹ / ppRatio c prior J x :=
    div_pos (inv_pos.mpr hj₀) (div_pos hp₀ (Real.rpow_pos_of_pos hj₀ _))
  simp [sign_pos h]

theorem mixedTerm_zero_stimulus (p v score dv : ℝ) (hv : v ≠ 0) :
    mixedTerm p v 0 score dv = v * score + (p + 2) / 4 * dv := by
  simp only [mixedTerm, add_zero, div_self hv, mul_one]
  ring

theorem mixedTerm_squared_loss (v s score dv : ℝ) :
    mixedTerm 2 v s score dv = (v + s) * score + dv := by simp [mixedTerm]

end PerceptualBiases
