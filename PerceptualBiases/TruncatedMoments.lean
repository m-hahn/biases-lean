import PerceptualBiases.Boundary

/-! # The truncated Gaussian estimating equation for every even loss

For p=2n+2 the Bayes score has odd degree k=2n+1. Its unique zero u(d)
determines the leading standardized displacement at an upper cutoff d.
The two moment ratios in Eq. (121) determine the next-order terms.
-/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace PerceptualBiases.Boundary

def tiltedMoment (S : Set ℝ) (k j : ℕ) (a b : ℝ) :=
  ∫ z in S, (a+b*z)^k * (z^j * bell z)

lemma tilt_int (k j : ℕ) (a b : ℝ) :
    Integrable fun z : ℝ => (a+b*z)^k * (z^j * bell z) := by
  induction k generalizing j with
  | zero => simpa using integrable_bell_pow j
  | succ k ih =>
    convert ((ih j).const_mul a).add ((ih (j+1)).const_mul b) using 1
    ext z
    simp [pow_succ]
    ring

lemma tilt_succ (S : Set ℝ) (k j : ℕ) (a b : ℝ) :
    tiltedMoment S (k+1) j a b = a*tiltedMoment S k j a b + b*tiltedMoment S k (j+1) a b := by
  unfold tiltedMoment
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((tilt_int k j a b).const_mul a).integrableOn ((tilt_int k (j+1) a b).const_mul b).integrableOn]
  congr 1; ext z; simp [pow_succ]; ring

private lemma tilt_cont (S : Set ℝ) (k j : ℕ) :
    Continuous (fun x : ℝ × ℝ => tiltedMoment S k j x.1 x.2) := by
  induction k generalizing j with
  | zero => simpa only [tiltedMoment, pow_zero, one_mul] using continuous_const
  | succ k ih =>
    simp_rw [tilt_succ]
    exact (continuous_fst.mul (ih j)).add (continuous_snd.mul (ih (j+1)))

private lemma tilt_limit {a b : ℝ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) (k j : ℕ) :
    Tendsto (fun d => tiltedMoment (Iic d) k j (a d) (b d)) atTop
      (𝓝 (tiltedMoment univ k j a₀ b₀)) := by
  induction k generalizing j with
  | zero =>
    simp only [tiltedMoment, pow_zero, one_mul, setIntegral_univ]
    exact (aecover_Iic tendsto_id).integral_tendsto_of_countably_generated (integrable_bell_pow j)
  | succ k ih =>
    simp_rw [tilt_succ]
    exact (ha.mul (ih j)).add (hb.mul (ih (j+1)))

lemma pos_on_Iic {f : ℝ → ℝ} {d : ℝ} (hi : IntegrableOn f (Iic d))
    (h : ∀ z < d, 0 < f z) : 0 < ∫ z in Iic d, f z := by
  rw [integral_Iic_eq_integral_Iio]
  have hi' : IntegrableOn f (Iio d) := hi.mono_set Iio_subset_Iic_self
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi').2
  · have hs : Iio d ⊆ Function.support f := fun z hz => (h z hz).ne'
    rw [inter_eq_self_of_subset_right hs, volume_Iio]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Iio] with z hz
    exact (h z hz).le

/-- Upper-truncated posterior's score; its zero is the L^(2n+2) decision. -/
def score (n : ℕ) (d a : ℝ) := tiltedMoment (Iic d) (2*n+1) 0 a (-1)

lemma score_strict (n : ℕ) (d : ℝ) : StrictMono (score n d) := by
  intro a b hab
  have hk : Odd (2*n+1) := ⟨n,rfl⟩
  apply sub_pos.mp
  unfold score tiltedMoment
  rw [← integral_sub (tilt_int _ _ b (-1)).integrableOn (tilt_int _ _ a (-1)).integrableOn]
  apply pos_on_Iic ((tilt_int (2*n+1) 0 b (-1)).sub (tilt_int (2*n+1) 0 a (-1))).integrableOn
  intro z _
  apply sub_pos.mpr
  exact mul_lt_mul_of_pos_right (hk.strictMono_pow (add_lt_add_right hab _))
    (by rw [pow_zero, one_mul]; exact exp_pos _)

private lemma score_whole_zero (n : ℕ) : tiltedMoment univ (2*n+1) 0 0 (-1) = 0 := by
  let f := fun z : ℝ => (-z)^(2*n+1)*bell z
  have h := integral_neg_eq_self f volume
  have hk : Odd (2*n+1) := ⟨n,rfl⟩
  have he (z : ℝ) : f (-z) = -f z := by simp [f, hk.neg_pow, bell]
  simp_rw [he, integral_neg] at h
  simp only [tiltedMoment, zero_add, neg_one_mul, pow_zero, one_mul, setIntegral_univ]
  change (∫ z, f z) = 0
  linarith

private lemma score_at_zero_pos (n : ℕ) (d : ℝ) : 0 < score n d 0 := by
  let f := fun z : ℝ => (-z)^(2*n+1)*bell z
  have hI : Integrable f := by simpa [f] using tilt_int (2*n+1) 0 0 (-1)
  have he : score n d 0 = ∫ z in Iic d, f z := by simp [score, tiltedMoment, f]
  rw [he]
  by_cases hd : d ≤ 0
  · exact pos_on_Iic hI.integrableOn fun z hz =>
      mul_pos (pow_pos (neg_pos.mpr (lt_of_lt_of_le hz hd)) _) (exp_pos _)
  · have hneg : 0 < ∫ z in Ioi d, -f z := by
      have hk : Odd (2*n+1) := ⟨n,rfl⟩
      have hp (z : ℝ) (hz : z ∈ Ioi d) : 0 < -f z := by
        simp only [f, hk.neg_pow, neg_mul, neg_neg]
        exact mul_pos (pow_pos ((not_le.mp hd).trans hz) _) (exp_pos _)
      apply (setIntegral_pos_iff_support_of_nonneg_ae _ hI.neg.integrableOn).2
      · have hs : Ioi d ⊆ Function.support (-f) := fun z hz => (hp z hz).ne'
        rw [inter_eq_self_of_subset_right hs, volume_Ioi]
        exact ENNReal.zero_lt_top
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
        exact (hp z hz).le
    rw [integral_neg] at hneg
    have h := integral_add_compl (s := Iic d) measurableSet_Iic hI
    rw [compl_Iic] at h
    have hzero : (∫ z, f z) = 0 := by simpa [f, tiltedMoment] using score_whole_zero n
    linarith

private theorem score_has_zero (n : ℕ) (d : ℝ) : ∃ a, score n d a = 0 := by
  let k := 2*n+1
  have hk : Odd k := ⟨n,rfl⟩
  have hf : Continuous (fun e : ℝ => tiltedMoment (Iic d) k 0 (-1) (-e)) :=
    (tilt_cont _ _ _).comp (continuous_const.prodMk continuous_id.neg)
  have hm : tiltedMoment (Iic d) k 0 (-1) 0 = -mass d := by
    simp [tiltedMoment, hk.neg_pow, mass, integral_neg]
  have hnear := (hf.tendsto' 0 _ (by simpa using hm)).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _)
  have hpos : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, he, hneg⟩ := (hpos.and (hnear.eventually_lt_const
    (neg_lt_zero.mpr (mass_pos d)))).exists
  change 0 < e at he
  have hs : score n d (-(1/e)) < 0 := by
    have hr : tiltedMoment (Iic d) k 0 (-1) (-e) = e^k * score n d (-(1/e)) := by
      unfold score tiltedMoment
      rw [← integral_const_mul]
      congr 1; ext z
      rw [show -1 + -e*z = e*(-(1/e)+ -1*z) by field_simp; ring, mul_pow]
      ring
    rw [hr] at hneg
    exact neg_of_mul_neg_right hneg (pow_pos he _).le
  have hc : Continuous (score n d) :=
    (tilt_cont _ _ _).comp (continuous_id.prodMk continuous_const)
  exact intermediate_value_univ (-(1/e)) 0 hc ⟨hs.le, (score_at_zero_pos n d).le⟩

def root (n : ℕ) (d : ℝ) := (score_has_zero n d).choose

theorem root_spec (n : ℕ) (d : ℝ) : score n d (root n d) = 0 := (score_has_zero n d).choose_spec
theorem eq_root_of_score_zero {n : ℕ} {d a : ℝ} (h : score n d a = 0) : a = root n d :=
  (score_strict n d).injective (h.trans (root_spec n d).symm)

theorem root_neg (n : ℕ) (d : ℝ) : root n d < 0 :=
  (score_strict n d).lt_iff_lt.mp (by rw [root_spec]; exact score_at_zero_pos n d)

/-- Every even-power loss regresses inward. The displacement vanishes far
from the boundary in units of sensory standard deviation. -/
theorem root_limit (n : ℕ) : Tendsto (root n) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a ha => ?_, fun b hb => .of_forall fun d => (root_neg n d).trans hb⟩
  have h := tilt_limit (a := fun _ => a) (b := fun _ => -1) tendsto_const_nhds
    tendsto_const_nhds (2*n+1) 0
  have hk : Odd (2*n+1) := ⟨n,rfl⟩
  have hlt : tiltedMoment univ (2*n+1) 0 a (-1) < tiltedMoment univ (2*n+1) 0 0 (-1) := by
    unfold tiltedMoment
    simp only [setIntegral_univ]
    apply sub_pos.mp
    rw [← integral_sub (tilt_int _ _ _ _) (tilt_int _ _ _ _)]
    let f := fun z : ℝ => (0 + -1*z)^(2*n+1)*(z^0*bell z) - (a + -1*z)^(2*n+1)*(z^0*bell z)
    have hp (z : ℝ) : 0 < f z := sub_pos.mpr (mul_lt_mul_of_pos_right
      (hk.strictMono_pow (add_lt_add_right ha _)) (by rw [pow_zero, one_mul]; exact exp_pos _))
    exact integral_pos_of_integrable_nonneg_nonzero (f := f) (by unfold f bell; fun_prop)
      ((tilt_int _ _ _ _).sub (tilt_int _ _ _ _)) (fun z => (hp z).le) (hp 0).ne'
  rw [score_whole_zero] at hlt
  filter_upwards [h.eventually_lt_const hlt] with d hd
  apply (score_strict n d).lt_iff_lt.mp
  rwa [root_spec]


/-- Denominator of both response coefficients in Eq. (121). -/
def denominator (n : ℕ) (d : ℝ) := tiltedMoment (Iic d) (2*n) 0 (root n d) (-1)

theorem denominator_pos (n : ℕ) (d : ℝ) : 0 < denominator n d := by
  let f := fun z : ℝ => (root n d + -1*z)^(2*n) * (z^0 * bell z)
  have hn (z : ℝ) : 0 ≤ f z := by
    unfold f
    rw [pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (by simp [bell, le_of_lt (exp_pos _)])
  apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hn) (tilt_int _ _ _ _).integrableOn).2
  have hs : Iio (min d (root n d)) ⊆ Function.support f ∩ Iic d := by
    intro z hz
    change z < min d (root n d) at hz
    obtain ⟨hl,hr⟩ := lt_min_iff.mp hz
    refine ⟨?_, hl.le⟩
    exact (mul_pos (pow_pos (by linarith : 0 < root n d + -1*z) _)
      (by rw [pow_zero, one_mul]; exact exp_pos _)).ne'
  exact lt_of_lt_of_le (by rw [volume_Iio]; exact ENNReal.zero_lt_top) (measure_mono hs)

def priorFactor (n : ℕ) (d : ℝ) :=
  -tiltedMoment (Iic d) (2*n+1) 1 (root n d) (-1) / ((2*n+1:ℝ)*denominator n d)

/-- Raw curvature moment ratio; its interior value is p−1. -/
def curvatureFactor (n : ℕ) (d : ℝ) :=
  tiltedMoment (Iic d) (2*n) 2 (root n d) (-1) / denominator n d

private lemma tilt_whole (k j : ℕ) : tiltedMoment univ k j 0 (-1) =
    (-1:ℝ)^k * (((-1:ℝ)^(k+j) + 1) * moment (k+j)) := by
  unfold tiltedMoment
  simp only [setIntegral_univ, zero_add, mul_pow]
  have h (z : ℝ) : (-1:ℝ)^k*z^k*(z^j*bell z) = (-1:ℝ)^k * (z^(k+j)*bell z) := by
    rw [pow_add]; ring
  simp_rw [h, integral_const_mul, bell_moment]

lemma denominator_limit (n : ℕ) : Tendsto (denominator n) atTop (𝓝 (2*moment (2*n))) := by
  have h := tilt_limit (root_limit n) (b := fun _ => -1) tendsto_const_nhds (2*n) 0
  norm_num [denominator, tilt_whole, pow_mul] at h ⊢
  exact h

theorem priorFactor_limit (n : ℕ) : Tendsto (priorFactor n) atTop (𝓝 1) := by
  have hn := tilt_limit (root_limit n) (b := fun _ => -1) tendsto_const_nhds (2*n+1) 1
  have hd := (denominator_limit n).const_mul (2*n+1:ℝ)
  have h := hn.neg.div hd (by have := moment_pos (2*n); positivity)
  have he : -tiltedMoment univ (2*n+1) 1 0 (-1) / ((2*n+1:ℝ)*(2*moment (2*n))) = 1 := by
    rw [tilt_whole, show 2*n+1+1 = 2*n+2 by omega, moment_step]
    simp [pow_add, pow_mul]
    field_simp [(moment_pos _).ne']
    ring
  rw [he] at h
  exact h

theorem curvatureFactor_limit (n : ℕ) : Tendsto (curvatureFactor n) atTop (𝓝 (2*n+1:ℝ)) := by
  have hn := tilt_limit (root_limit n) (b := fun _ => -1) tendsto_const_nhds (2*n) 2
  have h := hn.div (denominator_limit n) (by have := moment_pos (2*n); positivity)
  have he : tiltedMoment univ (2*n) 2 0 (-1) / (2*moment (2*n)) = (2*n+1:ℝ) := by
    rw [tilt_whole, moment_step]
    simp [pow_add, pow_mul]
    field_simp [(moment_pos _).ne']
    ring
  rw [he] at h
  exact h

end PerceptualBiases.Boundary
