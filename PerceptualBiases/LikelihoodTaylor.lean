import PerceptualBiases.Expansion

/-! # Local calculation of the mixed-noise posterior coefficients

Write σ=hr, τ=hb, B=(F⁻¹)′ and C=(F⁻¹)″. In the Gaussian change of
coordinates, d²=(rB)²+b², c=rB/d and l=b/d. At a trial decision x+h²k,
z is the standardized stimulus offset. The independent coordinate w is
integrated out. The rotation Y=cz+lw, E=−lz+cw preserves z²+w².
-/

noncomputable section
open Real MeasureTheory
namespace PerceptualBiases

/-- Smoothly extended sensory residual divided by hr. -/
def scaledResidual (F : ℝ → ℝ) (x r B k Y h : ℝ) :=
  dslope F x (x+h*(r*B*Y+h*k)) * (r*B*Y+h*k) / r

theorem scaledResidual_eq {F : ℝ → ℝ} (x r B k Y h : ℝ) (hh : h ≠ 0) :
    scaledResidual F x r B k Y h = (F (x+h*(r*B*Y+h*k))-F x)/(h*r) := by
  have he := sub_smul_dslope F x (x+h*(r*B*Y+h*k))
  simp only [add_sub_cancel_left, smul_eq_mul] at he
  rw [← he]
  unfold scaledResidual
  by_cases hr : r = 0
  · simp [hr]
  · field_simp [hr, hh]
    ring

/-- Density relative to the product of two standard Gaussians. The constant
in the Jacobian is independent of z,w and cancels in Bayes actions. -/
def localProfile (F prior : ℝ → ℝ) (x r B k d z Y h : ℝ) :=
  prior (x+h*d*z+h^2*k)/prior x * exp ((Y^2 - scaledResidual F x r B k Y h ^ 2)/2)

/-- Exact change of the joint integrand. In the original coordinates the two
factors on the left are the sensory likelihood and the stimulus-noise kernel.
The remaining constant Jacobian is independent of z,w. -/
theorem localProfile_density (F prior : ℝ → ℝ) (x r b B k d c l z w h : ℝ)
    (hh : h ≠ 0) (hp : prior x ≠ 0) (hrot : c^2+l^2 = 1)
    (hd : d = r*B*c+b*l) (horth : b*c = r*B*l) :
    prior (x+h*d*z+h^2*k) *
      bell ((F ((x+h*d*z+h^2*k) + h*b*(-l*z+c*w))-F x)/(h*r)) * bell (-l*z+c*w) =
    prior x * bell z * bell w * localProfile F prior x r B k d z (c*z+l*w) h := by
  have he : x+h*d*z+h^2*k+h*b*(-l*z+c*w) = x+h*(r*B*(c*z+l*w)+h*k) := by
    rw [hd]; linear_combination h*w*horth
  have hn : (c*z+l*w)^2+(-l*z+c*w)^2=z^2+w^2 := by
    linear_combination (z^2+w^2)*hrot
  rw [he, ← scaledResidual_eq (F := F) x r B k (c*z+l*w) h hh]
  unfold localProfile bell
  let V := scaledResidual F x r B k (c*z+l*w) h
  have hbell : exp (-(1/2:ℝ)*V^2) * exp (-(1/2:ℝ)*(-l*z+c*w)^2) =
      exp (-(1/2:ℝ)*z^2) * exp (-(1/2:ℝ)*w^2) * exp (((c*z+l*w)^2-V^2)/2) := by
    repeat rw [← exp_add]
    congr 1; linarith
  calc
    _ = prior (x+h*d*z+h^2*k) * (exp (-(1/2:ℝ)*V^2) * exp (-(1/2:ℝ)*(-l*z+c*w)^2)) := by exact mul_assoc ..
    _ = _ := by rw [hbell]; dsimp [V]; field_simp; ring

/-- First scale derivative of the rescaled likelihood times prior. The
divided-difference hypothesis states second-order Taylor regularity of F. -/
theorem profile_derivative (F prior : ℝ → ℝ) (x r B C k d z Y : ℝ)
    (hr : r ≠ 0) (hB : B ≠ 0) (hp : DifferentiableAt ℝ prior x) (hprior : prior x ≠ 0)
    (hF : deriv F x = 1/B) (hF₂ : HasDerivAt (dslope F x) (-C/(2*B^3)) x) :
    HasDerivAt (localProfile F prior x r B k d z Y)
      (deriv prior x/prior x*d*z - k/(r*B)*Y + r*C/(2*B)*Y^3) 0 := by
  have hlin : HasDerivAt (fun h : ℝ => r*B*Y+h*k) k 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const k).const_add (r*B*Y)
  have harg : HasDerivAt (fun h : ℝ => x+h*(r*B*Y+h*k)) (r*B*Y) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul hlin).const_add x
  have hF₂' : HasDerivAt (dslope F x) (-C/(2*B^3)) (x+0*(r*B*Y+0*k)) := by simpa using hF₂
  have hs₀ : scaledResidual F x r B k Y 0 = Y := by
    simp [scaledResidual, hF, hr, hB]; field_simp; ring
  have hs : HasDerivAt (scaledResidual F x r B k Y) (k/(r*B)-r*C/(2*B)*Y^2) 0 := by
    convert (((hF₂'.comp 0 harg).mul hlin).div_const r) using 1
    simp [hF]
    field_simp
    ring
  have he := ((((hs.pow 2).const_sub (Y^2)).div_const 2).exp)
  have hpArg : HasDerivAt (fun h : ℝ => x+h*d*z+h^2*k) (d*z) 0 := by
    convert ((((hasDerivAt_id (0:ℝ)).mul_const d).mul_const z).const_add x).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const k) using 1
    simp
  have hp' : HasDerivAt prior (deriv prior x) (x+0*d*z+0^2*k) := by simpa using hp.hasDerivAt
  convert (((hp'.comp 0 hpArg).div_const (prior x)).mul he) using 1
  simp [hs₀, hprior]
  ring

/-- Averaging Y and Y³ over the orthogonal Gaussian coordinate gives the
linear and cubic terms in the odd posterior density. -/
theorem profile_derivative_average (S k r B C d c l z : ℝ) :
    (∫ w : ℝ, (S*d*z - k/(r*B)*(c*z+l*w) + r*C/(2*B)*(c*z+l*w)^3) ∂standard) =
      S*d*z - k/(r*B)*c*z + r*C/(2*B)*((c*z)^3 + 3*c*z*l^2) := by
  let A := S*d*z - k/(r*B)*(c*z) + r*C/(2*B)*(c*z)^3
  let L := -k/(r*B)*l + r*C/(2*B)*3*(c*z)^2*l
  let Q := r*C/(2*B)*3*c*z*l^2
  let T := r*C/(2*B)*l^3
  have he (w : ℝ) : S*d*z - k/(r*B)*(c*z+l*w) + r*C/(2*B)*(c*z+l*w)^3 =
      A + L*w + Q*w^2 + T*w^3 := by dsimp [A,L,Q,T]; ring
  have hw : Integrable (fun w : ℝ => w) standard := by simpa using standard_integrable_pow 1
  have h1 : Integrable (fun w : ℝ => A+L*w) standard := (integrable_const A).add (hw.const_mul _)
  have h2 : Integrable (fun w : ℝ => A+L*w+Q*w^2) standard :=
    h1.add ((standard_integrable_pow 2).const_mul _)
  simp_rw [he]
  rw [integral_add h2 ((standard_integrable_pow 3).const_mul _),
    integral_add h1 ((standard_integrable_pow 2).const_mul _),
    integral_add (integrable_const _) (hw.const_mul _), integral_const_mul L (fun w : ℝ => w),
    integral_const_mul, integral_const_mul]
  simp [standard_four_moments, A,Q]
  ring

/-- Recover exactly the coefficients used by `decision_error`. -/
theorem mixed_odd_coefficients (S k r B C d c l z : ℝ)
    (hr : r ≠ 0) (hB : B ≠ 0) (hc : d*c = r*B) (hl : c^2+l^2 = 1) :
    d*(S*d*z - k/(r*B)*c*z + r*C/(2*B)*((c*z)^3+3*c*z*l^2)) =
      (d^2*S + 3/2*r^2*C*(1-c^2) - k)*z + r^2*C/2*c^2*z^3 := by
  rw [show l^2 = 1-c^2 by linarith]
  field_simp
  linear_combination (2*B)*(-2*k*z + r^2*C*z^3*c^2 + 3*r^2*C*z*(1-c^2)) * hc

end PerceptualBiases
