import PerceptualBiases.Observer
import PerceptualBiases.PosteriorTaylor
import PerceptualBiases.TaylorBounds

/-! # Constructing the local Bayes decision estimate from smooth inputs

The scale h can be chosen as √(σ²+τ²). The derivative majorants then need to
hold uniformly over the direction (r,b) and the actual rescaled decision k.
-/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology NNReal
namespace PerceptualBiases

/-- Local analytic conditions for averaging the Gaussian likelihood profile.
The first derivative has an integrable majorant in w. The marginal profile's
third derivative has a bound H on both displacement segments. -/
structure ProfileRegularAt (F prior : ℝ → ℝ) (x r B k d c l z h H : ℝ) : Prop where
  smooth : ContDiff ℝ 3 (marginalProfile F prior x r B k d c l z)
  third : ∀ u ∈ Icc (-h) h, |iteratedDeriv 3 (marginalProfile F prior x r B k d c l z) u| ≤ H
  differentiate : let f := fun u w => localProfile F prior x r B k d z (c*z+l*w) u
    ∃ ε > 0, ∃ M : ℝ → ℝ, Integrable M standard ∧
      (∀ᶠ u in 𝓝 0, AEStronglyMeasurable (f u) standard) ∧ Integrable (f 0) standard ∧
      AEStronglyMeasurable (fun w => deriv (fun u => f u w) 0) standard ∧
      ∀ᵐ w ∂standard, ∀ u ∈ Metric.ball 0 ε, DifferentiableAt ℝ (fun v => f v w) u ∧
        |deriv (fun v => f v w) u| ≤ M w

theorem marginal_derivative {F prior : ℝ → ℝ} {x r B C k d c l z h H : ℝ}
    (reg : ProfileRegularAt F prior x r B k d c l z h H)
    (hr : r ≠ 0) (hB : B ≠ 0) (hp : DifferentiableAt ℝ prior x) (hpos : prior x ≠ 0)
    (hF : deriv F x = 1/B) (hF₂ : HasDerivAt (dslope F x) (-C/(2*B^3)) x) :
    deriv (marginalProfile F prior x r B k d c l z) 0 =
      ∫ w : ℝ, (deriv prior x/prior x*d*z - k/(r*B)*(c*z+l*w) +
        r*C/(2*B)*(c*z+l*w)^3) ∂standard := by
  obtain ⟨ε,hε,M,hM,hm,hi,hm',hw⟩ := reg.differentiate
  let f := fun u w => localProfile F prior x r B k d z (c*z+l*w) u
  have hg := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f)
    (F' := fun u w => deriv (fun v => f v w) u) hε hm hi hm'
    (hw.mono fun w h w' h' => (h w' h').2) hM
    (hw.mono fun w h w' h' => (h w' h').1.hasDerivAt)
  change deriv (fun u => ∫ w, f u w ∂standard) 0 = _
  rw [hg.2.deriv]
  exact integral_congr_ae (.of_forall fun w =>
    (profile_derivative F prior x r B C k d z (c*z+l*w) hr hB hp hpos hF hF₂).deriv)

/-- At any minimizing decision x+h²k, uniform control of the third derivative
of the rescaled density yields the quantitative Taylor error required by
Theorems 1 and 2. Here σ=hr, τ=hb, B=1/F′(x) and C=(F⁻¹)″(F(x)). -/
def posteriorControlOfDerivatives (n : ℕ) (F prior : ℝ → ℝ) (x r b B C k d c l h : ℝ)
    (H : ℝ → ℝ) (hh : 0 < h) (hr : r ≠ 0) (hB : B ≠ 0) (hd₀ : 0 < d)
    (hc : c ≠ 0) (hrot : c^2+l^2 = 1) (hd : d = r*B*c+b*l) (ho : b*c = r*B*l)
    (hc' : d*c = r*B) (hd₂ : d^2 = (r*B)^2+b^2)
    (hp : DifferentiableAt ℝ prior x) (hpos : 0 < prior x) (hF : Measurable F)
    (hF₁ : deriv F x = 1/B) (hF₂ : HasDerivAt (dslope F x) (-C/(2*B^3)) x)
    (reg : ∀ z > 0, ProfileRegularAt F prior x r B k d c l z h (H z))
    (hH : IntegrableOn (fun z : ℝ => z^n*(d*bell z*H z)) (Ioi 0))
    (density : ℝ → ℝ) (heq : density = posterior F prior ⟨(h*r)^2,sq_nonneg _⟩ ⟨(h*b)^2,sq_nonneg _⟩ (F x))
    (hm : Measurable density) (hopt : IsBayesAction density (n+1) (x+h^2*k))
    (hi : Integrable fun z : ℝ => |z|^(n+1)*density (x+h^2*k+(h*d)*z))
    (hj : Integrable fun z : ℝ => (n+1:ℝ)*(|z|+1)^n*|density (x+h^2*k+(h*d)*z)|)
    (hscore : IntegrableOn (fun z => z^n * oddPart density (x+h^2*k) (h*d)
      (h*d/(2*profileScale prior x c (h*r))) z) (Ioi 0)) :
    PosteriorControl n density (x+h^2*k) x ((h*r*B)^2) ((h*b)^2)
      (priorScore prior x) (2*(h*r)^2*C) where
  width := h*d
  scale := h*d/(2*profileScale prior x c (h*r))
  width_pos := mul_pos hh hd₀
  scale_pos := by unfold profileScale; positivity
  envelope := fun z => z^n*(d*bell z*H z)*h^4
  integrable := hH.mul_const _
  optimal := hopt
  measurable := hm
  risk_integrable := hi
  moment_integrable := hj
  score_integrable := hscore
  remainder z hz := by
    have Hreg := reg z hz
    let P := marginalProfile F prior x r B k d c l z
    have hder := marginal_derivative Hreg hr hB hp hpos.ne' hF₁ hF₂
    have e := posterior_odd_taylor_bound F prior x r b B k d c l z h (deriv prior x/prior x)
      C (P 0) (deriv (deriv P) 0/2) (H z) hF hr hh hd₀.le hpos hc hB hrot hd ho hc'
      (fun u hu => by
        have hu' : |u| ≤ h := by
          rcases (show u = h ∨ u = -h by simpa using hu) with hu₁ | hu₂
          · rw [hu₁, abs_of_pos hh]
          · rw [hu₂, abs_neg, abs_of_pos hh]
        have he := cubic_taylor_of_bounded_third P Hreg.smooth (H z) u (fun t ht =>
          Hreg.third (u*t) (by
            apply abs_le.mp
            rw [abs_mul, abs_of_nonneg ht.1]
            exact (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg u)).trans (by simpa using hu')))
        rwa [← hder])
    have hden : (h*r*B)^2+(h*b)^2 = h^2*d^2 := by rw [hd₂]; ring
    have hrat : (h*r*B)^2/((h*r*B)^2+(h*b)^2) = c^2 := by
      rw [hden, show h*r*B = h*(d*c) by rw [hc']; ring]
      field_simp [hd₀.ne',hh.ne']
      ring
    rw [heq,hrat,hden,priorScore,(hp.hasDerivAt.log hpos.ne').deriv,
      show h^2*d^2*(deriv prior x/prior x) + 3/4*(2*(h*r)^2*C)*(1-c^2) - (x+h^2*k-x) =
        h^2*(d^2*(deriv prior x/prior x)+3/2*r^2*C*(1-c^2)-k) by ring,
      show 2*(h*r)^2*C/4*c^2 = h^2*r^2*C/2*c^2 by ring, abs_mul,
      abs_of_nonneg (pow_nonneg (show 0 < z from hz).le n)]
    convert mul_le_mul_of_nonneg_left e (pow_nonneg (show 0 < z from hz).le n) using 1
    ring

end PerceptualBiases
