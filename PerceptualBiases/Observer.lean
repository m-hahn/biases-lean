import PerceptualBiases.BayesAction
import PerceptualBiases.MAP

/-! # Bias laws in the paper's stimulus coordinates

The positive-power results expose the analytic estimates used in the proof.
The MAP theorem uses regularity of the input functions alone. Noise limits
are one-sided, and the two-noise limit is joint in the two variances.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped NNReal Topology
namespace PerceptualBiases

variable (G : ℝ ≃ₜ ℝ) (prior : ℝ → ℝ)
def sensoryLogPrior (y : ℝ) := log (prior (G y))

def variance (F : ℝ → ℝ) (t : ℝ) (x : ℝ) := (fisher F t x)⁻¹

/-- Inverse Fisher information and its stimulus derivative in sensory
coordinates. The formula holds for either orientation of the encoding. -/
theorem variance_inverse_coordinates (G : ℝ ≃ₜ ℝ) (t y : ℝ)
    (hG : Differentiable ℝ G) (hG' : DifferentiableAt ℝ (deriv G) y)
    (hn : ∀ u, deriv G u ≠ 0) :
    variance G.symm t (G y) = t*(deriv G y)^2 ∧
      deriv (variance G.symm t) (G y) = 2*t*deriv (deriv G) y := by
  have invder (x : ℝ) : HasDerivAt G.symm (deriv G (G.symm x))⁻¹ x :=
    HasDerivAt.of_local_left_inverse G.symm.continuous.continuousAt
      (hG _).hasDerivAt (hn _) (.of_forall G.apply_symm_apply)
  have h (x : ℝ) : variance G.symm t x = t * (deriv G (G.symm x))^2 := by
    simp [variance, fisher, (invder x).deriv, div_eq_mul_inv]
  have hi : HasDerivAt G.symm (deriv G y)⁻¹ (G y) := by simpa using invder (G y)
  have hg : HasDerivAt (deriv G) (deriv (deriv G) y) (G.symm (G y)) := by simpa using hG'.hasDerivAt
  have hd := (((hg.comp (G y) hi).pow 2).const_mul t).deriv
  rw [show variance G.symm t = _ from funext h]
  simp only [Function.comp_def, G.symm_apply_apply] at hd
  simp only [G.symm_apply_apply, hd, true_and]
  field_simp [hn y]
  ring

/-- The MAP formula in sensory coordinates is precisely the Fisher information
formula in Eq. (57), for either orientation of the encoding. -/
theorem map_fisher_coefficient {y : ℝ} (t : ℝ)
    (hG : Differentiable ℝ G) (hG' : DifferentiableAt ℝ (deriv G) y)
    (hn : ∀ u, deriv G u ≠ 0) (hp : DifferentiableAt ℝ (fun x => log (prior x)) (G y)) :
    interiorTerm Loss.map.weight prior (fisher G.symm t) (G y) =
      t*(mapDrift G (sensoryLogPrior G prior) y + deriv (deriv G) y/2) := by
  obtain ⟨hv,hdv⟩ := variance_inverse_coordinates G t y hG hG' hn
  change variance G.symm t (G y) * _ + _ * deriv (variance G.symm t) (G y) = _
  rw [hv,hdv]
  unfold mapDrift
  rw [show deriv (sensoryLogPrior G prior) y = _ from (hp.hasDerivAt.comp y (hG y).hasDerivAt).deriv]
  unfold Loss.weight
  ring

lemma response_sensory_only (θ σ : ℝ) :
    response G.symm θ ⟨σ^2, sq_nonneg σ⟩ 0 =
      standard.map (fun z : ℝ => G.symm θ + σ*z) := by
  rw [response, gaussianReal_zero_var, Measure.dirac_prod, Measure.map_map (g := fun e : ℝ × ℝ => G.symm (θ + e.1) + e.2)
    (by fun_prop (disch := exact G.symm.continuous.measurable)) (by fun_prop)]
  simp only [Function.comp_def, add_zero]
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) σ
  rw [mul_zero, mul_one] at h
  rw [← h, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Theorem 1 (MAP) for the observation law in Eq. (1) on the real line. -/
theorem theorem1_map_observer (θ K : ℝ) (estimate : ℝ → ℝ → ℝ)
    (hG : Differentiable ℝ G) (hG' : DifferentiableAt ℝ (deriv G) (G.symm θ))
    (hn : ∀ u, deriv G u ≠ 0) (hp : Differentiable ℝ (fun x => log (prior x)))
    (hpos : ∀ x, 0 < prior x)
    (reg : MAPRegularAt G (sensoryLogPrior G prior) (G.symm θ) K)
    (hm : ∀ σ > 0, Measurable (estimate σ))
    (hmode : ∀ σ > 0, ∀ m,
      IsMAP (posterior G.symm prior ⟨σ^2, sq_nonneg σ⟩ 0 m) (estimate σ m)) :
    (fun σ => bias (response G.symm θ ⟨σ^2, sq_nonneg σ⟩ 0) (estimate σ) θ -
        interiorTerm Loss.map.weight prior (fisher G.symm (σ^2)) θ)
      =O[𝓝[>] (0:ℝ)] (fun σ => σ^4) := by
  let mode := fun σ m => G.symm (estimate σ m)
  have hσmax (σ : ℝ) (hσ : 0 < σ) (m z : ℝ) :
      sensoryLogPrior G prior z - (z-m)^2/(2*σ^2) ≤
        sensoryLogPrior G prior (mode σ m) - (mode σ m-m)^2/(2*σ^2) := by
    have h := hmode σ hσ m (G z)
    simp only [posterior, likelihood, gaussianReal_zero_var, integral_dirac, add_zero,
      gaussianPDFReal, G.symm_apply_apply, NNReal.coe_mk] at h
    let N := (√(2*π*σ^2))⁻¹
    have hN : 0 < N := by dsimp [N]; positivity
    have e : prior (G z) * exp (-(m-z)^2/(2*σ^2)) ≤
        prior (estimate σ m) * exp (-(m-mode σ m)^2/(2*σ^2)) :=
      (le_of_mul_le_mul_left (a := N) (by convert h using 1 <;> dsimp [N,mode] <;> ring) hN)
    have hl := log_le_log (mul_pos (hpos _) (exp_pos _)) e
    rw [log_mul (hpos _).ne' (exp_pos _).ne', log_mul (hpos _).ne' (exp_pos _).ne',
      log_exp, log_exp] at hl
    simp only [sensoryLogPrior, mode, G.apply_symm_apply] at *
    rw [show (z-m)^2 = (m-z)^2 by ring, show (G.symm (estimate σ m)-m)^2 = (m-G.symm (estimate σ m))^2 by ring]
    simpa only [neg_div, sub_eq_add_neg] using hl
  have hq : Differentiable ℝ (sensoryLogPrior G prior) := hp.comp hG
  have e := theorem1_map reg hq mode (by
    intro σ hσ
    simpa only [mode, G.apply_symm_apply] using
      (hm σ hσ).comp (measurable_const.add (measurable_const.mul measurable_id))) hσmax
  apply e.congr' _ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hc := map_fisher_coefficient G prior (y := G.symm θ) (σ^2) hG hG' hn
    (hp (G (G.symm θ)))
  simp only [G.apply_symm_apply] at hc
  simp only [bias, response_sensory_only, hc, mode, G.apply_symm_apply]
  rw [integral_map (φ := fun z : ℝ => G.symm θ + σ*z) (by fun_prop) (hm σ hσ).aestronglyMeasurable]

/-- Input to the decision bound at a measurement. The estimate minimizes the
posterior risk and the odd Taylor remainder has an integrable envelope. -/
structure PosteriorControl (n : ℕ) (density : ℝ → ℝ) (a x v s score dv : ℝ) where
  width : ℝ
  scale : ℝ
  width_pos : 0 < width
  scale_pos : 0 < scale
  envelope : ℝ → ℝ
  integrable : IntegrableOn envelope (Ioi 0)
  optimal : IsBayesAction density (n+1) a
  measurable : Measurable density
  risk_integrable : Integrable fun z : ℝ => |z|^(n+1)*density (a+width*z)
  moment_integrable : Integrable fun z : ℝ => (n+1:ℝ)*(|z|+1)^n*|density (a+width*z)|
  score_integrable : IntegrableOn (fun z => z^n * oddPart density a width scale z) (Ioi 0)
  remainder : ∀ z ∈ Ioi (0:ℝ),
    |z^n * (oddPart density a width scale z -
      oddApprox ((v+s)*score + 3/4*dv*(1-v/(v+s))-(a-x)) (dv/4*(v/(v+s))) z)| ≤ envelope z

theorem PosteriorControl.balanced {n density a x v s score dv}
    (c : PosteriorControl n density a x v s score dv) :
    Balanced n (oddPart density a c.width c.scale) :=
  bayes_balance n c.measurable c.width_pos c.optimal c.risk_integrable c.moment_integrable

def PosteriorControl.error {n density a x v s score dv} (c : PosteriorControl n density a x v s score dv) :=
  (∫ z in Ioi 0, c.envelope z) / moment (n+1)

def priorScore (prior : ℝ → ℝ) := deriv (fun x => log (prior x))
def mixedPrediction (F prior : ℝ → ℝ) (n : ℕ) (t s x : ℝ) :=
  mixedTerm (n+1) (variance F t x) s (priorScore prior x) (deriv (variance F t) x)
def encodingPrediction (F : ℝ → ℝ) (t x : ℝ) := deriv (variance F t) x / 4

/-- Analytic estimates at the observation and posterior levels. Each error uses
the same filter, so in the two-noise theorem it must be uniform in both noises. -/
structure ExpansionAt {ι : Type*} (l : Filter ι) (F inv prior : ℝ → ℝ) (θ : ℝ) (n : ℕ)
    (t s : ι → ℝ≥0) (order : ι → ℝ) (estimate : ι → ℝ → ℝ) where
  errorBound : ι → ℝ → ℝ
  control : ∀ᶠ i in l, ∀ m, ∃ c : PosteriorControl n (posterior F prior (t i) (s i) m)
      (estimate i m) (inv m) (variance F (t i) (inv m)) (s i) (priorScore prior (inv m))
      (deriv (variance F (t i)) (inv m)), c.error ≤ errorBound i m
  integrability : ∀ᶠ i in l, let μ := response F θ (t i) (s i)
                 Integrable (estimate i) μ ∧ Integrable inv μ ∧
                   Integrable (fun m => mixedPrediction F prior n (t i) (s i) (inv m) -
                     encodingPrediction F (t i) (inv m)) μ ∧
                   Integrable (errorBound i) μ
  encoding : (fun i => bias (response F θ (t i) (s i)) inv θ - encodingPrediction F (t i) θ)
      =O[l] order
  transfer : (fun i => (∫ m, (mixedPrediction F prior n (t i) (s i) (inv m) -
      encodingPrediction F (t i) (inv m)) ∂response F θ (t i) (s i)) -
      (mixedPrediction F prior n (t i) (s i) θ - encodingPrediction F (t i) θ)) =O[l] order
  error : (fun i => ∫ m, errorBound i m ∂response F θ (t i) (s i)) =O[l] order

theorem observer_expansion {ι : Type*} {l : Filter ι} {F inv prior : ℝ → ℝ} {θ : ℝ} {n : ℕ}
    {t s : ι → ℝ≥0} {order : ι → ℝ} {estimate : ι → ℝ → ℝ}
    (h : ExpansionAt l F inv prior θ n t s order estimate) :
    (fun i => bias (response F θ (t i) (s i)) (estimate i) θ -
      mixedPrediction F prior n (t i) (s i) θ) =O[l] order := by
  apply expected_bias_expansion θ _ estimate (fun _ => inv)
    (fun i m => mixedPrediction F prior n (t i) (s i) (inv m) - encodingPrediction F (t i) (inv m))
    _ _ _ (h.integrability.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩) h.encoding h.transfer
  refine (IsBigO.of_bound 1 ?_).trans h.error
  filter_upwards [h.integrability,h.control] with i hi hc
  simp only [one_mul, Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi.2.2.2
  apply Eventually.of_forall
  intro m
  obtain ⟨c,he⟩ := hc m
  exact (decision_error n c.balanced c.score_integrable c.integrable c.remainder).trans he


/-- Theorem 1 for any positive integer loss exponent p=n+1, Eqs. (55)–(56). -/
theorem theorem1_power {F inv prior : ℝ → ℝ} {θ : ℝ} (n : ℕ) {rule : ℝ≥0 → ℝ → ℝ}
    (hslope : deriv F θ ≠ 0)
    (h : ExpansionAt (𝓝[>] 0) F inv prior θ n (fun σ => σ^2) (fun _ => 0)
      (fun σ => (σ : ℝ)^4) rule) :
    (fun σ : ℝ≥0 => bias (response F θ (σ^2) 0) (rule σ) θ -
      interiorTerm (Loss.power n).weight prior (fisher F ((σ:ℝ)^2)) θ) =O[𝓝[>] 0]
        (fun σ : ℝ≥0 => (σ:ℝ)^4) := by
  apply (observer_expansion h).congr' _ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have ht : (σ:ℝ) ≠ 0 := (NNReal.coe_pos.mpr hσ).ne'
  simp only [mixedPrediction, NNReal.coe_pow, NNReal.coe_zero, interiorTerm]
  rw [theorem1_lp_coefficient _ _ _ _ (by unfold variance fisher; positivity)]
  rfl

/-- Theorem 2 for p=2(k+1), Eq. (101), with a joint error
O(σ⁴+τ⁴+σ²τ²). The pair consists of sensory and stimulus standard deviations. -/
theorem theorem2_mixed {F inv prior : ℝ → ℝ} {θ : ℝ} (k : ℕ) {rule : (ℝ≥0 × ℝ≥0) → ℝ → ℝ}
    (h : ExpansionAt (𝓝[Ioi 0 ×ˢ Ioi 0] 0) F inv prior θ (2*k+1)
      (fun v => v.1^2) (fun v => v.2^2)
      (fun v => (v.1:ℝ)^4 + (v.2:ℝ)^4 + (v.1:ℝ)^2*(v.2:ℝ)^2) rule) :
    (fun v : ℝ≥0 × ℝ≥0 => bias (response F θ (v.1^2) (v.2^2)) (rule v) θ -
      mixedPrediction F prior (2*k+1) ((v.1:ℝ)^2) ((v.2:ℝ)^2) θ)
      =O[𝓝[Ioi 0 ×ˢ Ioi 0] 0] (fun v => (v.1:ℝ)^4 + (v.2:ℝ)^4 + (v.1:ℝ)^2*(v.2:ℝ)^2) := by
  simpa only [NNReal.coe_pow] using observer_expansion h

end PerceptualBiases
