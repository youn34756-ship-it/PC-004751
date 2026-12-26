import Geometry
import Decay
noncomputable section
open Set Filter Topology
namespace BLTP


theorem corner {f : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x, a < x → x < b → x ≠ d → ∃ v, HasDerivAt f v x ∧ 0 ≤ v) :
    f a ≤ f b := by
  by_cases e : a < d ∧ d < b
  · apply le_trans (b:=f d)
    · apply rise e.1.le (hc.mono (Icc_subset_Icc_right e.2.le))
      exact fun x hx hy => hd x hx (hy.trans e.2) hy.ne
    apply rise e.2.le (hc.mono (Icc_subset_Icc_left e.1.le))
    exact fun x hx hy => hd x (e.1.trans hx) hy hx.ne'
  apply rise hab hc
  intro x hx hy
  exact hd x hx hy (by rintro rfl; exact e ⟨hx,hy⟩)

variable {P K w I : ℝ → ℝ} {d G a x : ℝ}

theorem History.step (h : History K d w I G a) (ha : 0 ≤ a)
    (hx : 0 < x) (ne : x ≠ d) :
    ∃ b, HasDerivAt w b x ∧ 0 ≤ b ∧ b ≤ 2*a*x := by
  rcases lt_or_gt_of_ne ne with ht|ht
  · obtain ⟨b,hb,ub,db⟩ := h.dw x hx ht
    exact ⟨_,db,by positivity,by nlinarith⟩
  exact ⟨_,h.static ht,le_rfl,by positivity⟩

theorem History.upper (h : History K d w I G a) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    w x ≤ a*x^2 := by
  have e : a*0^2-w 0 ≤ a*x^2-w x := by
    apply corner (d:=d) (f:=fun y => a*y^2-w y) hx
      ((show ContinuousOn (fun y => a*y^2) (Icc 0 x) by fun_prop).sub
        (h.cw.mono (fun _ hy => hy.1)))
    intro y hy _ ne
    obtain ⟨b,db,_,ub⟩ := h.step ha hy ne
    refine ⟨_,(((hasDerivAt_id' y).fun_pow 2).const_mul a).fun_sub db,?_⟩
    norm_num
    linarith
  rw [h.w0] at e
  linarith

theorem History.ratioD (h : History K d w I G a) (ha : 0 ≤ a)
    (hx : 0 < x) (ne : x ≠ d) :
    ∃ u, HasDerivAt (R w) u x ∧ |u| ≤ 2*a := by
  obtain ⟨b,db,nb,ub⟩ := h.step ha hx ne
  have hp := rad_pos w hx
  have e : x ≤ rad w x := by nlinarith [rsq w x]
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le e 3) ha
  have g := h.nonneg hx.le
  refine ⟨_,dr hx db,?_⟩
  rw [abs_div,abs_of_pos (by positivity : 0 < rad w x ^ 3),div_le_iff₀ (by positivity)]
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left (h.upper ha hx.le) hx.le,
      show 0 ≤ x^2*b by positivity, show 0 ≤ a*rad w x^3 by positivity]
  linarith [mul_le_mul_of_nonneg_left ub (sq_nonneg x),mul_nonneg hx.le g]

theorem History.cr (h : History K d w I G a) (ha : 0 ≤ a) :
    ContinuousOn (R w) (Ici 0) := by
  intro y hy
  rcases (show 0 ≤ y from hy).eq_or_lt with e|e
  · subst y
    have h0 : R w 0 = 0 := by simp [R,h.w0]
    change Tendsto (R w) (𝓝[Ici 0] 0) (𝓝 (R w 0))
    rw [h0]
    have l : Tendsto (fun y : ℝ => a*y) (𝓝[Ici 0] 0) (𝓝 0) := by
      have m : ContinuousWithinAt (fun y => a*y) (Ici 0) 0 := by fun_prop
      simpa using m.tendsto
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact div_nonneg (h.nonneg hz) (Real.sqrt_nonneg _)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rcases (show 0 ≤ z from hz).eq_or_lt with b|b
    · rw [← b,h0,mul_zero]
    rw [R,div_le_iff₀ (rad_pos w b)]
    have u : z ≤ rad w z := by nlinarith [rsq w z,rad_pos w b]
    linarith [h.upper ha b.le,mul_le_mul_of_nonneg_left u (mul_nonneg ha b.le)]
  exact (h.cw y hy).div (((continuousWithinAt_id.pow 2).add
    ((h.cw y hy).pow 2)).sqrt) (rad_pos w e).ne'

def J (P w I : ℝ → ℝ) (x : ℝ) := I x + P x*R w x

theorem History.estimate (h : History K d w I G a) (k : Bessel P K) (ha : 0 ≤ a)
    {l t r : ℝ} {f : ℝ → ℝ} (hr : |r| ≤ 1) (hl : 0 ≤ l) (ht : l ≤ t)
    (hc : ContinuousOn f (Icc l t))
    (hf : ∀ x, l < x → x < t → ∃ m, HasDerivAt f m x ∧ |P x| ≤ m) :
    2*a*f l-r*J P w I l ≤ 2*a*f t-r*J P w I t := by
  have sub : Icc l t ⊆ Ici 0 := fun _ hy => hl.trans hy.1
  have cj : ContinuousOn (J P w I) (Icc l t) :=
    (h.ci.mono sub).add (k.cp.continuousOn.mul ((h.cr ha).mono sub))
  apply corner (d:=d) (f:=fun x => 2*a*f x-r*J P w I x) ht
    ((continuousOn_const.mul hc).sub (continuousOn_const.mul cj))
  intro x hx hu ne
  have xp := hl.trans_lt hx
  obtain ⟨u,du,ub⟩ := h.ratioD ha xp ne
  obtain ⟨m,dm,mb⟩ := hf x hx hu
  have dj : HasDerivAt (J P w I) (P x*u) x := by
    apply ((h.di x xp).fun_add ((k.dp x xp).fun_mul du)).congr_deriv
    ring
  refine ⟨_,(dm.const_mul (2*a)).fun_sub (dj.const_mul r),?_⟩
  have e := mul_le_mul hr (mul_le_mul mb ub (abs_nonneg _) ((abs_nonneg _).trans mb))
    (by positivity) zero_le_one
  rw [← abs_mul,← abs_mul] at e
  linarith [(abs_le.mp e).2]

theorem History.signed (h : History K d w I G a) (k : Bessel P K) (ha : 0 ≤ a)
    {r : ℝ} (hr : |r| ≤ 1) : r*G ≤ 7*a := by
  have lo : r*J P w I 5 ≤ 5*a := by
    have e := h.estimate k ha (f:=fun y => y/2) hr le_rfl (show (0:ℝ) ≤ 5 by norm_num)
      (by fun_prop) (by
        intro x hx _
        obtain ⟨u,l,_⟩ := k.initial hx.le
        exact ⟨_,(hasDerivAt_id' x).div_const 2,abs_le.mpr ⟨by linarith,u⟩⟩)
    have z : J P w I 0 = 0 := by simp [J,R,h.i0,h.w0]
    rw [z] at e
    linarith
  have hi : ∀ t : ℝ, 5 ≤ t → r*J P w I t ≤ 7*a := by
    intro t ht
    have e := h.estimate k ha (f:=fun y => -(2/Real.sqrt y)) hr
      (by norm_num : (0:ℝ) ≤ 5) ht
      ((continuousOn_const.div continuousOn_id.sqrt (fun y hy =>
        (Real.sqrt_pos.mpr (show 0 < y by have := hy.1; linarith)).ne')).neg)
      (fun x hx _ => ⟨_,dloss (by linarith), k.decay hx.le⟩)
    have et : 0 ≤ 2/Real.sqrt t := by positivity
    have ef : 2/Real.sqrt 5 ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
    linarith [mul_nonneg ha et,mul_le_mul_of_nonneg_left ef ha]
  have bl : Tendsto B atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have lim : Tendsto (fun x => r*I x - B x) atTop (𝓝 (r*G)) := by
    simpa using (h.lim.const_mul r).sub bl
  apply le_of_tendsto lim
  filter_upwards [eventually_ge_atTop (5:ℝ)] with t ht
  have tp : 0 < t := by linarith
  obtain ⟨rn,ru⟩ := h.range tp
  have b : |r*(P t*R w t)| ≤ B t := by
    have bp : 0 ≤ B t := by unfold B; positivity
    rw [abs_mul,abs_mul,abs_of_nonneg rn]
    exact (mul_le_mul hr (mul_le_mul (abs_le.mpr (k.tail ht)) ru rn bp)
      (by positivity) zero_le_one).trans (by simp)
  have j := hi t ht
  unfold J at j
  linarith [(abs_le.mp b).1]

theorem History.force (h : History K d w I G a) (k : Bessel P K) (ha : 0 ≤ a) :
    |G| ≤ 7*a := by
  exact abs_le.mpr ⟨by linarith [h.signed k ha (r:=-1) (by norm_num)],
    by linarith [h.signed k ha (r:=1) (by norm_num)]⟩

end BLTP
#print axioms BLTP.History.ratioD
#print axioms BLTP.History.estimate
#print axioms BLTP.History.force

