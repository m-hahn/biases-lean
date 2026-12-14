import PerceptualBiases.MAP

/-! # Sufficient derivative bounds for the Taylor hypotheses

Taylor's theorem on the segment from x to x+h covers both signs of h.
It gives a sufficient class of smooth inputs for the scoped MAP result.
-/
noncomputable section
open Real Set
namespace PerceptualBiases

/-- Taylor approximation along an arbitrary signed displacement from x. -/
theorem taylor_displacement_bound (f : ℝ → ℝ) (n : ℕ) (x h K : ℝ)
    (hf : ContDiff ℝ (n+1) f)
    (hK : ∀ t ∈ Icc (0:ℝ) 1, |iteratedDeriv (n+1) f (x+h*t)| ≤ K) :
    |f (x+h) - taylorWithinEval f n univ x (x+h)| ≤ |h|^(n+1)*K/n.factorial := by
  let g := fun t : ℝ => f (x+h*t)
  let I := Icc (0:ℝ) 1
  have hg : ContDiff ℝ (n+1) g := hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hd (j : ℕ) (hj : j ≤ n+1) (t : ℝ) (ht : t ∈ I) :
      iteratedDerivWithin j g I t = h^j*iteratedDeriv j f (x+h*t) := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1))
        (hg.of_le (by exact_mod_cast hj)).contDiffAt ht, ← iteratedDeriv_eq_iteratedFDeriv]
    let f₀ := fun v : ℝ => f (x+v)
    have hf₀ : ContDiff ℝ j f₀ := (hf.of_le (by exact_mod_cast hj)).comp (contDiff_const.add contDiff_id)
    change iteratedDeriv j (fun t => f₀ (h*t)) t = _
    rw [iteratedDeriv_comp_const_mul hf₀, iteratedDeriv_comp_const_add]
  have hpoly (j : ℕ) (hj : j ≤ n) :
      taylorWithinEval g j I 0 1 = taylorWithinEval f j univ x (x+h) := by
    induction j with
    | zero => simp [g]
    | succ j ih =>
      rw [taylorWithinEval_succ, taylorWithinEval_succ, ih (by omega),
        hd (j+1) (by omega) 0 (by exact ⟨le_rfl,zero_le_one⟩), iteratedDerivWithin_univ]
      simp [smul_eq_mul, mul_assoc]
  have he := taylor_mean_remainder_bound (n := n) (x := 1) zero_le_one hg.contDiffOn
    (show (1:ℝ) ∈ I from ⟨zero_le_one,le_rfl⟩) (fun t ht => by
      rw [Real.norm_eq_abs, hd (n+1) le_rfl t ht, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (hK t ht) (by positivity))
  rw [hpoly n le_rfl] at he
  simpa [g, Real.norm_eq_abs] using he

theorem quadratic_taylor_of_bounded_second (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (K : ℝ) (hK : ∀ t, |iteratedDeriv 2 f t| ≤ K) (x h : ℝ) :
    |f (x+h) - (f x + deriv f x*h)| ≤ K*h^2 := by
  have H := taylor_displacement_bound f 1 x h K hf (fun t _ => hK _)
  norm_num [taylorWithinEval_succ, iteratedDerivWithin_univ, smul_eq_mul, sq_abs,
    mul_comm] at H ⊢
  exact H

theorem cubic_taylor_of_bounded_third (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    (K u : ℝ) (hK : ∀ t ∈ Icc (0:ℝ) 1, |iteratedDeriv 3 f (u*t)| ≤ K) :
    |f u - (f 0 + u*deriv f 0 + (deriv (deriv f) 0/2)*u^2)| ≤ K*|u|^3 := by
  have H := taylor_displacement_bound f 2 0 u K hf (by simpa using hK)
  have hnon := (abs_nonneg _).trans (hK 1 ⟨zero_le_one,le_rfl⟩)
  norm_num [show (2:ℕ) = 1+1 by decide, taylorWithinEval_succ, iteratedDerivWithin_univ,
    smul_eq_mul, iteratedDeriv_succ, Nat.factorial] at H
  convert H.trans (show |u|^3*K/2 ≤ K*|u|^3 by nlinarith [mul_nonneg (by positivity : 0 ≤ |u|^3) hnon]) using 1
  congr 2; ring

theorem quartic_taylor_of_bounded_fourth (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f)
    (K : ℝ) (hK : ∀ t, |iteratedDeriv 4 f t| ≤ K) (x h : ℝ) :
    |f (x+h) - (f x + deriv f x*h + deriv (deriv f) x/2*h^2 +
      deriv (deriv (deriv f)) x/6*h^3)| ≤ K*h^4 := by
  have H := taylor_displacement_bound f 3 x h K hf (fun t _ => hK _)
  have hnon := (abs_nonneg _).trans (hK x)
  norm_num [show (3:ℕ) = 2+1 by decide, show (2:ℕ) = 1+1 by decide,
    taylorWithinEval_succ, iteratedDerivWithin_univ, smul_eq_mul,
    iteratedDeriv_succ, Nat.factorial] at H
  have ha : |h|^4 = h^4 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, ← pow_mul]
  rw [ha] at H
  convert H.trans (show h^4*K/6 ≤ K*h^4 by nlinarith [mul_nonneg (by positivity : 0 ≤ h^4) hnon]) using 1
  congr 2; ring

/-- One smooth-input sufficient condition for the MAP regularity record.
Here H=G′q′. Uniform bounds on G′, q′, q″, G″, G⁽⁴⁾ and H″ suffice. -/
theorem MAPRegularAt.of_bounded_derivatives {G q : ℝ → ℝ} (y K : ℝ)
    (hG : ContDiff ℝ 4 G) (hq : ContDiff ℝ 2 q) (hH : ContDiff ℝ 2 (mapDrift G q))
    (hG₁ : ∀ u, |deriv G u| ≤ K) (hq₁ : ∀ u, |deriv q u| ≤ K)
    (hG₂ : ∀ u, |iteratedDeriv 2 G u| ≤ K) (hG₄ : ∀ u, |iteratedDeriv 4 G u| ≤ K)
    (hq₂ : ∀ u, |deriv (deriv q) u| ≤ K)
    (hH₂ : ∀ u, |iteratedDeriv 2 (mapDrift G q) u| ≤ K) : MAPRegularAt G q y K where
  nonneg := (abs_nonneg _).trans (hG₁ y)
  score_bound := hq₁
  slope_bound := hG₁
  score_lipschitz u m := by
    have hd : Differentiable ℝ (deriv q) := by
      simpa using hq.differentiable_iteratedDeriv 1 (by norm_num)
    exact Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (fun t _ => hd t) (fun t _ => hq₂ t)
      convex_univ (mem_univ m) (mem_univ u)
  inverse_quadratic u m := by
    have H := quadratic_taylor_of_bounded_second G (hG.of_le (by decide)) K hG₂ m (u-m)
    rwa [show m+(u-m)=u by ring, ← sub_sub] at H
  inverse_quartic := quartic_taylor_of_bounded_fourth G hG K hG₄ y
  drift_quadratic := quadratic_taylor_of_bounded_second _ hH K hH₂ y

end PerceptualBiases
