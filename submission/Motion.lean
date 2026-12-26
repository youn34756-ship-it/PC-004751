import Geometry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-! ## Equation -/

noncomputable section
open Set Filter Topology
namespace BLTP

abbrev Drive := ℝ × ℝ
def Valid (η : Drive) := 0 < η.1 ∧ 0 < η.2 ∧ η.2 ≤ 1/16
def accel (η : Drive) (z : ℝ) := η.1 - η.2*z

structure Solution (K : ℝ → ℝ) (η : Drive) (x p G : ℝ → ℝ) : Prop extends Path x p where
  cg : ContinuousOn G (Ici 0)
  eqn : ∀ t, 0 < t → HasDerivAt p (accel η (G t)) t
  integral : ∀ t, 0 ≤ t → IntegralForce K x p t (G t)

end BLTP
end

/-! ## Speed -/

noncomputable section
open Set Filter Topology
namespace BLTP

theorem speed_lip (p q : ℝ) : |speed p-speed q| ≤ |p-q| := by
  have aux : ∀ a b : ℝ, a < b → |speed b-speed a| ≤ |b-a| := by
    intro a b hab
    have ds : ∀ y, HasDerivAt speed (1/(gamma y)^3) y := by
      intro y
      have gp := gpos y
      have gg : HasDerivAt gamma (y/gamma y) y := by
        apply ((((hasDerivAt_id' y).fun_pow 2).const_add 1).sqrt
          (by dsimp; positivity)).congr_deriv
        unfold gamma
        ring
      apply ((hasDerivAt_id' y).div gg gp.ne').congr_deriv
      field_simp
      linear_combination gsq y
    obtain ⟨c,_,eq⟩ := exists_hasDerivAt_eq_slope speed (fun y => 1/(gamma y)^3)
      hab cSpeed.continuousOn (fun y _ => ds y)
    have u : 1 ≤ gamma c := by nlinarith [gsq c,gpos c]
    have r := one_le_pow₀ u (n:=3)
    have h : |1/(gamma c)^3| ≤ 1 := by
      rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
      simpa
    rw [eq,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne')),one_mul] at h
    exact h
  rcases lt_trichotomy p q with h|h|h
  · rw [abs_sub_comm (speed p),abs_sub_comm p]; exact aux p q h
  · simp [h]
  exact aux q p h

def jump (x p : ℝ → ℝ) (t T : ℝ) := gap x t T - T*speed (p (t-T))

variable {x p y q : ℝ → ℝ} {t T δ : ℝ}

theorem Path.gap_bound (h : Path x p) (ht : 0 ≤ t) (hT : 0 < T) : |gap x t T| ≤ t := by
  rcases le_total T t with e|e
  · exact (h.inside t hT).le.trans e
  rw [gap,(h.rest _ (sub_nonpos.mpr e)).1,sub_zero]
  rcases ht.eq_or_lt with a|a
  · subst t; simp [(h.rest 0 le_rfl).1]
  simpa [gap,(h.rest 0 le_rfl).1] using (h.inside t a).le

theorem Path.jump_bound (h : Path x p) (ht : 0 ≤ t) (hT : 0 < T) :
    |jump x p t T| ≤ 2*t := by
  apply le_trans (abs_sub _ _)
  have e := h.gap_bound ht hT
  rcases le_total T t with u|u
  · rw [abs_mul,abs_of_pos hT]
    linarith [mul_le_mul_of_nonneg_left (subluminal (p (t-T))).le hT.le]
  rw [(h.rest _ (sub_nonpos.mpr u)).2]
  simp only [speed,zero_div,mul_zero,abs_zero]
  linarith

theorem Path.difference (h : Path x p) (g : Path y q) (ht : 0 ≤ t) (hT : 0 < T)
    (hd : 0 ≤ δ) (e : ∀ s, s ≤ t → |p s-q s| ≤ δ) :
    |gap x t T-gap y t T| ≤ t*δ ∧ |jump x p t T-jump y q t T| ≤ 2*t*δ := by
  have step : ∀ s, s ≤ t → |speed (p s)-speed (q s)| ≤ δ :=
    fun s hs => (speed_lip _ _).trans (e s hs)
  let b := min T t
  have b0 : 0 ≤ b := le_min hT.le ht
  have bt : b ≤ t := min_le_right _ _
  have a : |gap x t b-gap y t b| ≤ t*δ := by
    rcases b0.eq_or_lt with u|u
    · rw [← u]; simp [gap,mul_nonneg ht hd]
    obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope
      (fun s => gap x t s-gap y t s) (fun s => speed (p (t-s))-speed (q (t-s)))
      u (by have := h.cx; have := g.cx; unfold gap; fun_prop)
      (fun s _ => (h.dgap t s).fun_sub (g.dgap t s))
    have j := step (t-c) (by linarith [hc.1])
    rw [eq] at j
    simp only [gap,sub_zero,sub_self] at j
    rw [abs_div,abs_of_pos u,div_le_iff₀ u] at j
    unfold gap
    exact j.trans (by nlinarith)
  have a' : |gap x t T-gap y t T| ≤ t*δ := by
    rcases le_total T t with u|u
    · simpa only [b,min_eq_left u] using a
    simp only [b,min_eq_right u,gap,sub_self,(h.rest _ le_rfl).1,(g.rest _ le_rfl).1] at a
    rw [gap,gap,(h.rest _ (sub_nonpos.mpr u)).1,(g.rest _ (sub_nonpos.mpr u)).1]
    exact a
  have m : |T*(speed (p (t-T))-speed (q (t-T)))| ≤ t*δ := by
    rcases le_total T t with u|u
    · rw [abs_mul,abs_of_pos hT]
      exact mul_le_mul u (step _ (by linarith)) (abs_nonneg _) ht
    rw [(h.rest _ (sub_nonpos.mpr u)).2,(g.rest _ (sub_nonpos.mpr u)).2]
    simp [mul_nonneg ht hd]
  refine ⟨a',?_⟩
  unfold jump
  rw [sub_sub_sub_comm,← mul_sub]
  exact (abs_sub _ _).trans (by linarith)

end BLTP
#print axioms BLTP.speed_lip
#print axioms BLTP.Path.difference
end

/-! ## Dominated -/

noncomputable section
open Set Filter Topology
namespace BLTP

def rho (T : ℝ) := (1+T^2)⁻¹
def amp (t : ℝ) := 10*(1+t^2)*(2*t+4*t^3)
def scale (t T : ℝ) := 10*(1+t^2)*rho T

variable {P K x p y q : ℝ → ℝ} {t T δ : ℝ}

theorem Path.dom (h : Path x p) (ht : 0 ≤ t) (hT : 0 < T) :
    10 ≤ scale t T * (1+(dist x t T)^2) := by
  have a : gap x t T ^2 ≤ t^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h.gap_bound ht hT) 2
  have u : T^2 = dist x t T ^2 + gap x t T ^2 := by
    rw [dist,Real.sq_sqrt (h.timelike t hT).le]
    ring
  unfold scale rho
  field_simp
  nlinarith [sq_nonneg (t*dist x t T)]

theorem Path.major (h : Path x p) (k : Bessel P K) (ht : 0 ≤ t) (hT : 0 < T) :
    |F K x p t T| ≤ amp t*rho T := by
  have c : |K (dist x t T)| ≤ scale t T := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+(dist x t T)^2 by positivity)
    exact (k.control (Real.sqrt_nonneg _)).1.trans (h.dom ht hT)
  change |K _ * jump x p t T| ≤ _
  rw [abs_mul]
  have sn : 0 ≤ scale t T := by unfold scale rho; positivity
  apply (mul_le_mul c (h.jump_bound ht hT) (abs_nonneg _) sn).trans
  unfold scale amp rho
  linarith [show 0 ≤ (10*(1+t^2))*(4*t^3)*(1+T^2)⁻¹ by positivity]

theorem Path.diffK (h : Path x p) (g : Path y q) (k : Bessel P K)
    (ht : 0 ≤ t) (hT : 0 < T) (hd : 0 ≤ δ) (e : ∀ s, s ≤ t → |p s-q s| ≤ δ) :
    |K (dist x t T)-K (dist y t T)| ≤ scale t T * (2*t^2*δ) := by
  have sn : 0 ≤ scale t T := by unfold scale rho; positivity
  have r : |(dist x t T)^2-(dist y t T)^2| ≤ 2*t^2*δ := by
    have f := mul_le_mul (h.difference g ht hT hd e).1
      ((abs_add_le (gap x t T) (gap y t T)).trans
        (add_le_add (h.gap_bound ht hT) (g.gap_bound ht hT))) (abs_nonneg _) (mul_nonneg ht hd)
    rw [← abs_mul,mul_comm (gap x t T-gap y t T),← sq_sub_sq] at f
    rw [dist,dist,Real.sq_sqrt (h.timelike t hT).le,Real.sq_sqrt (g.timelike t hT).le,
      show T^2-gap x t T^2-(T^2-gap y t T^2) = -(gap x t T^2-gap y t T^2) by ring,abs_neg]
    linarith
  rcases le_total (dist x t T) (dist y t T) with a|a
  · rw [abs_sub_comm]
    exact (k.modulus (a:=dist x t T) (Real.sqrt_nonneg _) a sn (h.dom ht hT)).trans
      (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp r).1]) sn)
  exact (k.modulus (a:=dist y t T) (Real.sqrt_nonneg _) a sn (g.dom ht hT)).trans
    (mul_le_mul_of_nonneg_left (abs_le.mp r).2 sn)

theorem Path.diffF (h : Path x p) (g : Path y q) (k : Bessel P K)
    (ht : 0 ≤ t) (hT : 0 < T) (hd : 0 ≤ δ) (e : ∀ s, s ≤ t → |p s-q s| ≤ δ) :
    |F K x p t T-F K y q t T| ≤ amp t*δ*rho T := by
  have sn : 0 ≤ scale t T := by unfold scale rho; positivity
  have c : |K (dist x t T)| ≤ scale t T := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+(dist x t T)^2 by positivity)
    exact (k.control (Real.sqrt_nonneg _)).1.trans (h.dom ht hT)
  have r := mul_le_mul c (h.difference g ht hT hd e).2 (abs_nonneg _) sn
  have j := mul_le_mul (h.diffK g k ht hT hd e) (g.jump_bound ht hT)
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at r j
  have eq : F K x p t T-F K y q t T =
      K (dist x t T)*(jump x p t T-jump y q t T) +
      (K (dist x t T)-K (dist y t T))*jump y q t T := by unfold F jump; ring
  rw [eq]
  apply (abs_add_le _ _).trans
  apply (add_le_add r j).trans
  unfold scale amp
  exact le_of_eq (by ring)

end BLTP
#print axioms BLTP.Path.major
#print axioms BLTP.Path.diffF
end

/-! ## Feedback -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace BLTP

def primitive (f : ℝ → ℝ) (t : ℝ) := ∫ y in (0:ℝ)..t, f y

theorem prim_zero (f : ℝ → ℝ) : primitive f 0 = 0 := by simp [primitive]

theorem prim_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitive f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem prim_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (primitive f) :=
  continuous_iff_continuousAt.mpr fun t => (prim_deriv hf t).continuousAt

def feedback (K x p : ℝ → ℝ) (t : ℝ) := ∫ T in Ioi (0:ℝ), F K x p t T
def mass := ∫ T in Ioi (0:ℝ), rho T
def lips (t : ℝ) := amp t * mass

theorem rho_int : IntegrableOn rho (Ioi 0) := integrable_inv_one_add_sq.integrableOn
theorem rho_nn (t : ℝ) : 0 ≤ rho t := by unfold rho; positivity
theorem mass_nn : 0 ≤ mass := integral_nonneg rho_nn
theorem lips_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ lips t :=
  mul_nonneg (by unfold amp; positivity) mass_nn
theorem cLips : Continuous lips := by unfold lips amp; fun_prop

variable {P K x p y q : ℝ → ℝ} {t δ : ℝ}

theorem Path.cF (h : Path x p) (k : Bessel P K) (t : ℝ) :
    Continuous (F K x p t) := by
  have cp := h.cp
  have cx := h.cx
  have ck := k.ck
  have cv := cSpeed
  unfold F dist gap
  fun_prop

theorem Path.fint (h : Path x p) (k : Bessel P K) (ht : 0 ≤ t) :
    IntegrableOn (F K x p t) (Ioi 0) := by
  apply (rho_int.const_mul (amp t)).mono' (h.cF k t).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  rw [Real.norm_eq_abs]
  exact h.major k ht hT

theorem Path.cFeedback (h : Path x p) (k : Bessel P K) :
    ContinuousOn (feedback K x p) (Ici 0) := by
  intro t ht
  have t0 : 0 ≤ t := ht
  have cont : ContinuousOn (feedback K x p) (Icc 0 (t+1)) := by
    apply continuousOn_of_dominated (F:=F K x p) (μ:=volume.restrict (Ioi 0))
      (fun y _ => (h.cF k y).aestronglyMeasurable) _ (rho_int.const_mul (amp (t+1)))
    · filter_upwards with T
      have cp := h.cp
      have cx := h.cx
      have ck := k.ck
      have cv := cSpeed
      unfold F dist gap
      fun_prop
    intro y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    rw [Real.norm_eq_abs]
    apply (h.major k hy.1 hT).trans
    apply mul_le_mul_of_nonneg_right _ (rho_nn T)
    have u := hy.1
    have v := hy.2
    unfold amp
    gcongr
  apply (cont t (show t ∈ Icc 0 (t+1) from ⟨ht,by linarith⟩)).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show t < t+1 by linarith))] with a ha hb
  exact ⟨ha,le_of_lt hb⟩

theorem Path.integral (h : Path x p) (k : Bessel P K) (ht : 0 ≤ t) :
    IntegralForce K x p t (feedback K x p t) :=
  ⟨primitive (F K x p t),(prim_cont (h.cF k t)).continuousOn,prim_zero _,
    fun T _ => prim_deriv (h.cF k t) T,
    intervalIntegral_tendsto_integral_Ioi 0 (h.fint k ht) tendsto_id⟩

theorem Path.lip (h : Path x p) (g : Path y q) (k : Bessel P K)
    (ht : 0 ≤ t) (hd : 0 ≤ δ) (e : ∀ s, s ≤ t → |p s-q s| ≤ δ) :
    |feedback K x p t-feedback K y q t| ≤ lips t*δ := by
  unfold feedback
  rw [← integral_sub (h.fint k ht) (g.fint k ht),← Real.norm_eq_abs]
  have q1 := rho_int.const_mul (amp t*δ)
  apply le_trans (norm_integral_le_of_norm_le q1 ?_)
  · rw [integral_const_mul]
    unfold lips mass
    exact le_of_eq (by ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  rw [Real.norm_eq_abs]
  exact h.diffF g k ht hT hd e

end BLTP
#print axioms BLTP.Path.cFeedback
#print axioms BLTP.Path.integral
#print axioms BLTP.Path.lip
end

/-! ## Weight -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace BLTP

def position (p : ℝ → ℝ) := primitive (speed ∘ p)

structure Input (p : ℝ → ℝ) : Prop where
  cp : Continuous p
  past : ∀ t, t ≤ 0 → p t = 0

variable {P K p q : ℝ → ℝ} {η : Drive} {t : ℝ}

theorem Input.path (h : Input p) : Path (position p) p := by
  have cv := cSpeed.comp h.cp
  refine ⟨h.cp, fun t => prim_deriv cv t, ?_⟩
  intro t ht
  refine ⟨?_,h.past t ht⟩
  unfold position primitive
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le ht]
  have e : (∫ y in Ioc t 0, (speed ∘ p) y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    simp [Function.comp,h.past y hy.2,speed]
  rw [e,neg_zero]

theorem Path.bounded {x : ℝ → ℝ} (h : Path x p) (k : Bessel P K) (ht : 0 ≤ t) :
    |feedback K x p t| ≤ lips t := by
  unfold feedback
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le (rho_int.const_mul (amp t)) ?_)
  · rw [integral_const_mul]; exact le_rfl
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  rw [Real.norm_eq_abs]
  exact h.major k ht hT

def rate (K : ℝ → ℝ) (η : Drive) (p : ℝ → ℝ) (t : ℝ) :=
  accel η (feedback K (position p) p (max t 0))

def advance (K : ℝ → ℝ) (η : Drive) (p : ℝ → ℝ) (t : ℝ) :=
  primitive (rate K η p) (max t 0)

theorem Input.crate (h : Input p) (k : Bessel P K) (η : Drive) : Continuous (rate K η p) := by
  have cg : Continuous (fun y => feedback K (position p) p (max y 0)) :=
    (h.path.cFeedback k).comp_continuous (by fun_prop) (fun t => show (0:ℝ) ≤ max t 0 from le_max_right t 0)
  unfold rate accel
  exact continuous_const.sub (continuous_const.mul cg)

theorem Input.step (h : Input p) (k : Bessel P K) (η : Drive) : Input (advance K η p) := by
  constructor
  · exact (prim_cont (h.crate k η)).comp (continuous_id.max continuous_const)
  intro t ht
  rw [advance,max_eq_right ht,prim_zero]

theorem Input.dstep (h : Input p) (k : Bessel P K) (η : Drive) (ht : 0 < t) :
    HasDerivAt (advance K η p) (accel η (feedback K (position p) p t)) t := by
  have e := prim_deriv (h.crate k η) t
  rw [show rate K η p t = accel η (feedback K (position p) p t) by
    rw [rate,max_eq_left ht.le]] at e
  apply e.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with y hy
  exact congrArg (primitive (rate K η p)) (max_eq_left (le_of_lt hy))

def coeff (η : Drive) (t : ℝ) := 8*(1+η.1)*(1+lips t)
def weight (η : Drive) (t : ℝ) := Real.exp (primitive (coeff η) t)
theorem wp (η : Drive) (t : ℝ) : 0 < weight η t := Real.exp_pos _
theorem dwgt (η : Drive) (t : ℝ) : HasDerivAt (weight η) (weight η t * coeff η t) t :=
  (prim_deriv (show Continuous (coeff η) by
    have := cLips
    unfold coeff
    fun_prop) t).exp
theorem cwgt (η : Drive) : Continuous (weight η) :=
  continuous_iff_continuousAt.mpr fun t => (dwgt η t).continuousAt
theorem weight_mono (he : Valid η) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    weight η s ≤ weight η t := by
  apply rise hst (cwgt η).continuousOn
  intro y hy _
  have ep := he.1
  have lp := lips_nn (hs.trans hy.le)
  refine ⟨_,dwgt η y,mul_nonneg (wp _ _).le ?_⟩
  unfold coeff
  positivity

theorem one_weight (he : Valid η) (ht : 0 ≤ t) : 1 ≤ weight η t := by
  have e := weight_mono he le_rfl ht
  simpa [weight,prim_zero] using e

theorem cmp {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (z : f 0 = 0)
    (b : 0 ≤ g 0) (ht : 0 ≤ t)
    (step : ∀ y, 0 < y → y < t → ∃ u v, HasDerivAt f u y ∧ HasDerivAt g v y ∧ |u| ≤ v) :
    |f t| ≤ g t := by
  have pos : g 0 + f 0 ≤ g t + f t := by
    apply rise (f:=fun y => g y+f y) ht (by fun_prop)
    intro y hy hu
    obtain ⟨u,v,du,dv,m⟩ := step y hy hu
    exact ⟨_,dv.fun_add du,by linarith [(abs_le.mp m).1]⟩
  have neg : g 0 - f 0 ≤ g t - f t := by
    apply rise (f:=fun y => g y-f y) ht (by fun_prop)
    intro y hy hu
    obtain ⟨u,v,du,dv,m⟩ := step y hy hu
    exact ⟨_,dv.fun_sub du,by linarith [(abs_le.mp m).2]⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Input.weighted (h : Input p) (k : Bessel P K) (he : Valid η) (ht : 0 ≤ t) :
    |advance K η p t| ≤ weight η t := by
  have u := h.step k η
  apply cmp u.cp (cwgt η) (u.past _ le_rfl) (wp _ _).le ht
  intro y hy _
  refine ⟨_,_,h.dstep k η hy,dwgt η y,?_⟩
  have z := h.path.bounded k hy.le
  have ep := he.1
  unfold accel coeff
  have l := lips_nn hy.le
  have j := mul_le_mul_of_nonneg_right (one_weight he hy.le)
    (show 0 ≤ 8*(1+η.1)*(1+lips y) by positivity)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos ep,abs_of_pos he.2.1]
  have small := mul_le_mul_of_nonneg_right he.2.2 (abs_nonneg (feedback K (position p) p y))
  nlinarith

end BLTP
#print axioms BLTP.Input.path
#print axioms BLTP.Input.weighted
end

/-! ## Existence -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace BLTP
abbrev Space := BoundedContinuousFunction ℝ ℝ

def decode (η : Drive) (z : Space) (t : ℝ) := weight η t * (z (max t 0)-z 0)
def update (K : ℝ → ℝ) (η : Drive) (z : Space) (t : ℝ) :=
  advance K η (decode η z) t / weight η t

theorem decoded (η : Drive) (z : Space) : Input (decode η z) := by
  constructor
  · exact (cwgt η).mul ((z.continuous.comp (continuous_id.max continuous_const)).sub continuous_const)
  intro t ht
  simp [decode,max_eq_right ht]

variable {P K : ℝ → ℝ} {η : Drive} {t : ℝ}

theorem update_bd (k : Bessel P K) (he : Valid η) (z : Space) (t : ℝ) :
    |update K η z t| ≤ 1 := by
  unfold update
  rw [abs_div,abs_of_pos (wp η t),div_le_iff₀ (wp η t),one_mul]
  rcases le_total t 0 with ht|ht
  · rw [((decoded η z).step k η).past _ ht,abs_zero]
    exact (wp _ _).le
  exact (decoded η z).weighted k he ht

def operator (k : Bessel P K) (he : Valid η) (z : Space) : Space :=
  BoundedContinuousFunction.mkOfBound
    ⟨update K η z, ((decoded η z).step k η).cp.div (cwgt η) (fun y => (wp η y).ne')⟩
    2 (by
      intro x y
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (update_bd k he z x) (update_bd k he z y)
        |>.trans (by norm_num)))

theorem decode_lip (he : Valid η) (z u : Space) (_ht : 0 ≤ t) :
    ∀ s, s ≤ t → |decode η z s-decode η u s| ≤
      weight η t * (2*Dist.dist z u) := by
  intro s hs
  have d : ∀ r, |z r-u r| ≤ Dist.dist z u := by
    intro r
    rw [← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist r
  rcases le_total s 0 with a|a
  · rw [(decoded η z).past _ a,(decoded η u).past _ a,sub_self,abs_zero]
    exact mul_nonneg (wp _ _).le (by positivity)
  unfold decode
  rw [← mul_sub,abs_mul,abs_of_pos (wp η s),sub_sub_sub_comm]
  apply mul_le_mul (weight_mono he a hs) _ (abs_nonneg _) (wp _ _).le
  exact (abs_sub _ _).trans (by linarith [d (max s 0),d 0])

theorem update_lip (k : Bessel P K) (he : Valid η) (z u : Space) (t : ℝ) :
    |update K η z t-update K η u t| ≤ (1/2)*Dist.dist z u := by
  let r : ℝ := (1/2)*Dist.dist z u
  have rn : 0 ≤ r := by unfold r; positivity
  have h := decoded η z
  have g := decoded η u
  have a := h.step k η
  have b := g.step k η
  unfold update
  rw [← sub_div,abs_div,abs_of_pos (wp η t),div_le_iff₀ (wp η t)]
  rcases le_total t 0 with ht|ht
  · rw [a.past _ ht,b.past _ ht,sub_self,abs_zero]
    exact mul_nonneg rn (wp _ _).le
  apply cmp (g:=fun t => r*weight η t) (a.cp.sub b.cp) (continuous_const.mul (cwgt η))
    (by simp [a.past _ le_rfl,b.past _ le_rfl]) (mul_nonneg rn (wp _ _).le) ht
  intro y hy _
  refine ⟨_,_,(h.dstep k η hy).fun_sub (g.dstep k η hy),(dwgt η y).const_mul r,?_⟩
  have yw := wp η y
  have ep := he.1
  have dl := h.path.lip g.path k hy.le (mul_nonneg yw.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (show 0 ≤ Dist.dist z u from dist_nonneg))) (decode_lip he z u hy.le)
  unfold accel
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos he.2.1,abs_sub_comm]
  have s := mul_le_of_le_one_left (abs_nonneg (feedback K (position (decode η z)) (decode η z) y -
    feedback K (position (decode η u)) (decode η u) y)) (show η.2 ≤ 1 by linarith [he.2.2])
  apply (s.trans dl).trans
  unfold r coeff
  have l := lips_nn hy.le
  have d := show 0 ≤ Dist.dist z u from dist_nonneg
  linarith [show 0 ≤ weight η y*Dist.dist z u by positivity,
    show 0 ≤ lips y*weight η y*Dist.dist z u by positivity,
    show 0 ≤ η.1*weight η y*Dist.dist z u by positivity,
    show 0 ≤ η.1*lips y*weight η y*Dist.dist z u by positivity]

theorem contract (k : Bessel P K) (he : Valid η) :
    ContractingWith ⟨1/2,by norm_num⟩ (operator k he) := by
  refine ⟨by change (1:ℝ)/2 < 1; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro z u
  apply (BoundedContinuousFunction.dist_le (show (0:ℝ) ≤ 1/2 * Dist.dist z u from mul_nonneg (by norm_num) dist_nonneg)).mpr
  intro t
  rw [Real.dist_eq]
  exact update_lip k he z u t

theorem existence (k : Bessel P K) (he : Valid η) : ∃ x p G, Solution K η x p G := by
  let z := ContractingWith.fixedPoint _ (contract k he)
  have eq : ∀ t, update K η z t = z t := fun t =>
    congrArg (fun f : Space => f t) (contract k he).fixedPoint_isFixedPt
  have h := decoded η z
  have a := h.step k η
  have z0 : z 0 = 0 := by
    have e := eq 0
    rw [update,a.past _ le_rfl,zero_div] at e
    exact e.symm
  have fix : advance K η (decode η z) = decode η z := by
    funext t
    rcases le_total t 0 with ht|ht
    · rw [a.past _ ht,h.past _ ht]
    have g : advance K η (decode η z) t = z t * weight η t := (div_eq_iff (wp η t).ne').mp (eq t)
    rw [g]
    simp [decode,z0,max_eq_left ht,mul_comm]
  refine ⟨position (decode η z),decode η z,feedback K (position (decode η z)) (decode η z),
    h.path,h.path.cFeedback k,?_,fun t ht => h.path.integral k ht⟩
  intro t ht
  have e := h.dstep k η ht
  rw [fix] at e
  exact e
end BLTP
#print axioms BLTP.contract
#print axioms BLTP.existence
end

/-! ## Unique -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace BLTP

theorem determined {u v : ℝ → ℝ} (a : Continuous u) (b : Continuous v)
    (rest : ∀ t, t ≤ 0 → u t = v t)
    (d : ∀ t, 0 < t → ∃ r, HasDerivAt u r t ∧ HasDerivAt v r t) : u = v := by
  funext t
  rcases le_total t 0 with ht|ht
  · exact rest _ ht
  have h : |u t-v t| ≤ 0 := by
    apply cmp (f:=fun y => u y-v y) (g:=fun _ => 0)
      (a.sub b) continuous_const (sub_eq_zero.mpr (rest _ le_rfl)) le_rfl ht
    intro y hy _
    obtain ⟨r,du,dv⟩ := d y hy
    exact ⟨_,_,du.fun_sub dv,hasDerivAt_const _ _,by simp⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

variable {P K x p G y q H : ℝ → ℝ} {η : Drive} {t : ℝ}

theorem Solution.input (h : Solution K η x p G) : Input p :=
  ⟨h.cp,fun _ hs => (h.rest _ hs).2⟩

theorem Solution.place (h : Solution K η x p G) : x = position p := by
  have a := h.input.path
  apply determined h.toPath.cx a.cx
  · intro t ht
    rw [(h.rest _ ht).1,(a.rest _ ht).1]
  exact fun t _ => ⟨_,h.dx t,a.dx t⟩

theorem Solution.value (h : Solution K η x p G) (k : Bessel P K) (ht : 0 ≤ t) :
    feedback K x p t = G t := by
  obtain ⟨J,cj,j0,dj,lim⟩ := h.integral t ht
  have e := integral_Ioi_of_hasDerivAt_of_tendsto (cj 0 (show (0:ℝ) ≤ 0 from le_rfl)) dj (h.toPath.fint k ht) lim
  rw [j0,sub_zero] at e
  exact e

theorem Solution.picard (h : Solution K η x p G) (k : Bessel P K) :
    advance K η p = p := by
  have a := h.input.step k η
  apply determined a.cp h.cp
  · intro t ht
    rw [a.past _ ht,h.input.past _ ht]
  intro t ht
  have e := h.input.dstep k η ht
  rw [← h.place,h.value k ht.le] at e
  exact ⟨_,e,h.eqn _ ht⟩

theorem Solution.encoded (h : Solution K η x p G) (k : Bessel P K) (he : Valid η) :
    ∃ z, Function.IsFixedPt (operator k he) z ∧ decode η z = p := by
  have bp : ∀ t, |p t/weight η t| ≤ 1 := by
    intro t
    rw [abs_div,abs_of_pos (wp _ _),div_le_iff₀ (wp _ _),one_mul]
    rcases le_total t 0 with ht|ht
    · rw [h.input.past _ ht,abs_zero]
      exact (wp _ _).le
    simpa only [h.picard k] using h.input.weighted k he ht
  let z : Space := BoundedContinuousFunction.mkOfBound
    ⟨fun t => p t/weight η t,h.cp.div (cwgt η) fun t => (wp η t).ne'⟩ 2
    (by
      intro a b
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans ((add_le_add (bp a) (bp b)).trans (by norm_num)))
  have eq : decode η z = p := by
    funext s
    rcases le_total s 0 with hs|hs
    · rw [(decoded η z).past _ hs,h.input.past _ hs]
    rw [decode,max_eq_left hs]
    change weight η s * (p s/weight η s-p 0/weight η 0) = p s
    rw [h.input.past _ le_rfl,zero_div,sub_zero,mul_div_cancel₀ _ (wp η s).ne']
  refine ⟨z,?_,eq⟩
  show operator k he z = z
  ext s
  change advance K η (decode η z) s / weight η s = p s / weight η s
  rw [eq,h.picard k]

theorem Solution.unique (h : Solution K η x p G) (g : Solution K η y q H)
    (k : Bessel P K) (he : Valid η) : x = y ∧ p = q ∧ EqOn G H (Ici 0) := by
  obtain ⟨z,hz,dz⟩ := h.encoded k he
  obtain ⟨u,hu,du⟩ := g.encoded k he
  have eq : p = q := dz.symm.trans ((congrArg (decode η)
    ((contract k he).fixedPoint_unique' hz hu)).trans du)
  have xy := h.place.trans ((congrArg position eq).trans g.place.symm)
  refine ⟨xy,eq,?_⟩
  intro s hs
  rw [← h.value k hs,← g.value k hs,xy,eq]

end BLTP
#print axioms BLTP.Solution.unique
end
