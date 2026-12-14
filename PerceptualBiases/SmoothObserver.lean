import PerceptualBiases.PosteriorControl
import PerceptualBiases.Smoothing

/-! # Sufficient conditions for the two interior averaging estimates

This version derives the order of the encoding and coefficient-transfer
errors from bounded derivatives. It applies along any family of sensory and
stimulus noises, including τ identically zero.
-/
noncomputable section
open Real MeasureTheory Filter Asymptotics Set
open scoped NNReal Topology
namespace PerceptualBiases

def localDecoding (F prior : ℝ → ℝ) (n : ℕ) (t s x : ℝ) :=
  mixedPrediction F prior n t s x - encodingPrediction F t x

/-- All smoothness bounds are on functions of the encoding and prior.
The posterior condition can be constructed with `posteriorControlOfDerivatives`.
Its integrated majorant is allowed to vary across measurements. -/
structure SmoothObserverAt {ι : Type*} (l : Filter ι) (G : ℝ ≃ₜ ℝ) (prior : ℝ → ℝ)
    (n : ℕ) (θ : ℝ) (σ τ : ι → ℝ≥0) (rule : ι → ℝ → ℝ) where
  bound : ℝ
  inverse_smooth : ContDiff ℝ 4 G
  slope : ∀ m, deriv G m ≠ 0
  inverse_fourth : ∀ m, |iteratedDeriv 4 G m| ≤ bound
  curvature_smooth : ContDiff ℝ 2 (fun x => deriv (deriv G) (G.symm x))
  curvature_second : ∀ x, |iteratedDeriv 2 (fun v => deriv (deriv G) (G.symm v)) x| ≤ bound
  decoding_smooth : ∀ᶠ i in l,
    let f := localDecoding G.symm prior n ((σ i:ℝ)^2) ((τ i:ℝ)^2)
    ContDiff ℝ 2 (f ∘ G) ∧ ContDiff ℝ 2 f ∧ ∀ x,
      |iteratedDeriv 2 (f ∘ G) x| ≤ bound*((σ i:ℝ)^2+(τ i:ℝ)^2) ∧
      |iteratedDeriv 2 f x| ≤ bound*((σ i:ℝ)^2+(τ i:ℝ)^2)
  envelope : ι → ℝ → ℝ
  posterior : ∀ᶠ i in l, ∀ m, ∃ c : PosteriorControl n
    (PerceptualBiases.posterior G.symm prior (σ i^2) (τ i^2) m)
    (rule i m) (G m) (variance G.symm ((σ i:ℝ)^2) (G m)) ((τ i:ℝ)^2) (priorScore prior (G m))
    (deriv (variance G.symm ((σ i:ℝ)^2)) (G m)),
    c.error ≤ envelope i m * ((σ i:ℝ)^2+(τ i:ℝ)^2)^2
  mass : ∀ᶠ i in l,
    (∫ m, envelope i m ∂response G.symm θ (σ i^2) (τ i^2)) ≤ bound
  integrable : ∀ᶠ i in l,
    let μ := response G.symm θ (σ i^2) (τ i^2)
    let f := localDecoding G.symm prior n ((σ i:ℝ)^2) ((τ i:ℝ)^2)
    let e := fun (v : ℝ × ℝ) => G.symm (θ+(τ i:ℝ)*v.1)+(σ i:ℝ)*v.2
    Integrable (rule i) μ ∧ Integrable G μ ∧ Integrable (f ∘ G) μ ∧ Integrable (envelope i) μ ∧
    Integrable ((G : ℝ → ℝ) ∘ e) (standard.prod standard) ∧
    Integrable ((f ∘ G) ∘ e) (standard.prod standard) ∧
    (∀ x, Integrable (fun w => G (G.symm x+(σ i:ℝ)*w)) standard ∧
      Integrable (fun w => f (G (G.symm x+(σ i:ℝ)*w))) standard) ∧
    Integrable (fun z => deriv (deriv G) (G.symm (θ+(τ i:ℝ)*z))) standard ∧
    Integrable (fun z => f (θ+(τ i:ℝ)*z)) standard

theorem observer_expansion_of_smooth_data {ι : Type*} {l : Filter ι} {G : ℝ ≃ₜ ℝ} {prior : ℝ → ℝ}
    {n : ℕ} {θ : ℝ} {σ τ : ι → ℝ≥0} {rule : ι → ℝ → ℝ}
    (h : SmoothObserverAt l G prior n θ σ τ rule) :
    (fun i => bias (response G.symm θ (σ i^2) (τ i^2)) (rule i) θ -
      mixedPrediction G.symm prior n ((σ i:ℝ)^2) ((τ i:ℝ)^2) θ) =O[l]
      (fun i => ((σ i:ℝ)^2+(τ i:ℝ)^2)^2) := by
  let C := fun x => deriv (deriv G) (G.symm x)
  have hg : Differentiable ℝ G := h.inverse_smooth.differentiable (by decide)
  have hg' : Differentiable ℝ (deriv G) := by
    simpa using h.inverse_smooth.differentiable_iteratedDeriv 1 (by decide)
  have hK : 0 ≤ h.bound := (abs_nonneg _).trans (h.inverse_fourth 0)
  have enc (t x : ℝ) : encodingPrediction G.symm t x = t*C x/2 := by
    have he := (variance_inverse_coordinates G t (G.symm x) hg (hg' _) h.slope).2
    rw [G.apply_symm_apply] at he
    unfold encodingPrediction; rw [he]; dsimp [C]; ring
  apply observer_expansion (inv := G) (t := fun i => σ i^2) (s := fun i => τ i^2)
  refine { errorBound := fun i m => h.envelope i m*((σ i:ℝ)^2+(τ i:ℝ)^2)^2,
           control := ?_, integrability := ?_, encoding := ?_, transfer := ?_, error := ?_ }
  · simpa only [NNReal.coe_pow] using h.posterior
  · filter_upwards [h.integrable] with i hi
    obtain ⟨ha,hg,hf,he,_⟩ := hi
    simpa only [NNReal.coe_pow] using And.intro ha ⟨hg,hf,he.mul_const _⟩
  · apply IsBigO.of_bound (4*h.bound)
    filter_upwards [h.integrable] with i hi
    obtain ⟨_,_,_,_,hm,_,hl,hc,_⟩ := hi
    let u : ℝ := σ i
    let v : ℝ := τ i
    have e := encoding_error_bound G.symm G C θ u v h.bound h.bound G.apply_symm_apply
      G.symm.continuous.measurable G.continuous.measurable hm (fun x => (hl x).1) hc (fun x => by
        refine ⟨deriv G (G.symm x),deriv (deriv (deriv G)) (G.symm x)/6,?_⟩
        exact quartic_taylor_of_bounded_fourth G h.inverse_smooth _ h.inverse_fourth _) ⟨deriv C θ,
        quadratic_taylor_of_bounded_second C h.curvature_smooth _ h.curvature_second θ⟩
    simp only [NNReal.coe_pow, enc,Real.norm_eq_abs]
    apply e.trans
    rw [abs_of_nonneg (sq_nonneg ((σ i:ℝ)^2+(τ i:ℝ)^2))]
    change 3*h.bound*u^4+u^2/2*(h.bound*v^2) ≤ 4*h.bound*(u^2+v^2)^2
    nlinarith [mul_nonneg hK (sq_nonneg (u^2)),mul_nonneg hK (sq_nonneg (v^2)),
      mul_nonneg hK (mul_nonneg (sq_nonneg u) (sq_nonneg v))]
  · apply IsBigO.of_bound h.bound
    filter_upwards [h.integrable,h.decoding_smooth] with i hi hd
    obtain ⟨_,_,_,_,_,hm,hl,_,hc⟩ := hi
    obtain ⟨hfs,hft,hd₂⟩ := hd
    let u : ℝ := σ i
    let v : ℝ := τ i
    let f := localDecoding G.symm prior n (u^2) (v^2)
    let K := h.bound*(u^2+v^2)
    have e := coefficient_transfer_bound G.symm (f ∘ G) θ u v K K
      G.symm.continuous.measurable hfs.continuous.measurable hm (fun x => (hl x).2)
      (by simpa only [Function.comp_def,G.apply_symm_apply] using hc)
      (fun x => ⟨deriv (f ∘ G) (G.symm x),quadratic_taylor_of_bounded_second _ hfs K
        (fun s => (hd₂ s).1) (G.symm x)⟩)
      (by simp only [Function.comp_def,G.apply_symm_apply]; exact ⟨deriv f θ,
        quadratic_taylor_of_bounded_second f hft K (fun s => (hd₂ s).2) θ⟩)
    simp only [Function.comp_apply,G.apply_symm_apply] at e
    simp only [NNReal.coe_pow,Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg ((σ i:ℝ)^2+(τ i:ℝ)^2))]
    convert e using 1
    dsimp [K,u,v]; ring
  · apply IsBigO.of_bound h.bound
    filter_upwards [h.mass,h.posterior] with i hm hc
    let μ := response G.symm θ (σ i^2) (τ i^2)
    let T := ((σ i:ℝ)^2+(τ i:ℝ)^2)^2
    have hT : 0 ≤ T := sq_nonneg _
    have hE : 0 ≤ ∫ m, h.envelope i m * T ∂μ := by
      apply integral_nonneg
      intro m
      obtain ⟨c,H⟩ := hc m
      apply le_trans _ H
      apply div_nonneg _ (moment_pos _).le
      apply setIntegral_nonneg measurableSet_Ioi
      intro z hz
      exact (abs_nonneg _).trans (c.remainder z hz)
    rw [Real.norm_eq_abs,abs_of_nonneg hE,integral_mul_const,Real.norm_eq_abs,abs_of_nonneg hT]
    exact mul_le_mul_of_nonneg_right hm hT

/-- Theorem 1 for positive integer powers under the sufficient smooth-data
conditions. The absence of stimulus noise is exact throughout the limit. -/
theorem theorem1_power_smooth {G : ℝ ≃ₜ ℝ} {prior : ℝ → ℝ} (n : ℕ) {θ : ℝ}
    {rule : ℝ≥0 → ℝ → ℝ}
    (h : SmoothObserverAt (𝓝[>] 0) G prior n θ id (fun _ => 0) rule) :
    (fun σ : ℝ≥0 => bias (response G.symm θ (σ^2) 0) (rule σ) θ -
      interiorTerm (Loss.power n).weight prior (fisher G.symm ((σ:ℝ)^2)) θ)
      =O[𝓝[>] 0] (fun σ : ℝ≥0 => (σ:ℝ)^4) := by
  apply (observer_expansion_of_smooth_data h).congr' _ _
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    change 0 < σ at hσ
    have hg : Differentiable ℝ G := h.inverse_smooth.differentiable (by decide)
    have hg' : Differentiable ℝ (deriv G) := by
      simpa using h.inverse_smooth.differentiable_iteratedDeriv 1 (by decide)
    have H := (variance_inverse_coordinates G ((σ:ℝ)^2) (G.symm θ) hg (hg' _) h.slope).1
    rw [G.apply_symm_apply] at H
    have hv : variance G.symm ((σ:ℝ)^2) θ ≠ 0 := by
      rw [H]
      exact mul_ne_zero (pow_ne_zero _ (NNReal.coe_pos.mpr hσ).ne') (pow_ne_zero _ (h.slope _))
    simp only [id_eq,zero_pow (by decide : 2 ≠ 0),NNReal.coe_zero,
      mixedPrediction,interiorTerm]
    rw [theorem1_lp_coefficient _ _ _ _ hv]
    rfl
  · exact .of_forall fun σ => by change ((σ:ℝ)^2+(0:ℝ)^2)^2=(σ:ℝ)^4; ring

/-- Theorem 2 under the sufficient smooth-data conditions, with both standard
deviations tending to zero through positive values. -/
theorem theorem2_mixed_smooth {G : ℝ ≃ₜ ℝ} {prior : ℝ → ℝ} (k : ℕ) {θ : ℝ}
    {rule : (ℝ≥0 × ℝ≥0) → ℝ → ℝ}
    (h : SmoothObserverAt (𝓝[Ioi 0 ×ˢ Ioi 0] 0) G prior (2*k+1) θ Prod.fst Prod.snd rule) :
    (fun v : ℝ≥0 × ℝ≥0 => bias (response G.symm θ (v.1^2) (v.2^2)) (rule v) θ -
      mixedPrediction G.symm prior (2*k+1) ((v.1:ℝ)^2) ((v.2:ℝ)^2) θ)
      =O[𝓝[Ioi 0 ×ˢ Ioi 0] 0] (fun v => (v.1:ℝ)^4+(v.2:ℝ)^4+(v.1:ℝ)^2*(v.2:ℝ)^2) := by
  apply (observer_expansion_of_smooth_data h).trans (IsBigO.of_bound 2 (.of_forall fun v => ?_))
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity : 0 ≤ (v.1:ℝ)^4+(v.2:ℝ)^4+(v.1:ℝ)^2*(v.2:ℝ)^2)]
  nlinarith [sq_nonneg ((v.1:ℝ)^2),sq_nonneg ((v.2:ℝ)^2)]

end PerceptualBiases
