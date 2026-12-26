import Motion
import Bound
noncomputable section
open Set Filter Topology
namespace BLTP

variable {P K x p G : ℝ → ℝ} {η : Drive} {t : ℝ}

theorem Solution.boost (h : Solution K η x p G) (k : Bessel P K) (he : Valid η)
    (ht : 0 ≤ t) : |accel η (G t)-η.1| < η.1/2 := by
  let f := fun s => |accel η (G s)-η.1|
  have pos := he.1
  have pos' := he.2.1
  by_contra! hm
  have cf : ContinuousOn f (Ici 0) := by
    have := h.cg
    unfold f accel
    fun_prop
  have cs : IsClosed (Ici 0 ∩ f ⁻¹' Ici (η.1/2)) :=
    cf.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  obtain ⟨b,⟨hb,hb0,hb1⟩,least⟩ := (isCompact_Icc.inter_right
    (s:=Icc (0:ℝ) t) cs).exists_isLeast ⟨t,⟨ht,le_rfl⟩,ht,hm⟩
  have prior : ∀ s, 0 < s → s < b →
      ∃ u, 0 ≤ u ∧ u ≤ 2*η.1 ∧ HasDerivAt p u s := by
    intro s hs hy
    have j : f s < η.1/2 := by
      by_contra! no
      exact hy.not_ge (least (show s ∈ Icc (0:ℝ) t ∩ (Ici 0 ∩ f ⁻¹' Ici (η.1/2)) from
        ⟨⟨hs.le,hy.le.trans hb.2⟩,hs.le,no⟩))
    obtain ⟨l,u⟩ := abs_lt.mp j
    exact ⟨accel η (G s),by linarith,by linarith,h.eqn s hs⟩
  obtain ⟨d,w,I,his⟩ := h.toPath.change hb0 prior (h.integral b hb0)
  have g := his.force k pos.le
  change η.1/2 ≤ |η.1-η.2*G b-η.1| at hb1
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos pos'] at hb1
  linarith [mul_le_mul he.2.2 g (abs_nonneg _) (by norm_num)]

theorem Solution.growth (h : Solution K η x p G) (k : Bessel P K) (he : Valid η)
    (ht : 0 ≤ t) : t*(η.1/2) ≤ p t := by
  have cp := h.cp
  have q : p 0 - 0*(η.1/2) ≤ p t - t*(η.1/2) := by
    apply rise (f:=fun y => p y - y*(η.1/2)) ht (by fun_prop)
    intro y hy _
    refine ⟨_,(h.eqn y hy).fun_sub ((hasDerivAt_id' y).mul_const (η.1/2)),?_⟩
    linarith [(abs_lt.mp (h.boost k he hy.le)).1]
  rw [(h.rest _ le_rfl).2] at q
  linarith

theorem Solution.terminal (h : Solution K η x p G) (k : Bessel P K) (he : Valid η)
    (c : ℝ) : Tendsto (fun s => c*speed (p s)) atTop (𝓝 (c)) := by
  have l : Tendsto (fun s : ℝ => 1-(2/η.1)/s) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=(2/η.1:ℝ))).div_atTop (tendsto_id (α:=ℝ)))
  have e : Tendsto (fun s => speed (p s)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds _
      (Eventually.of_forall (fun s => (abs_lt.mp (subluminal _)).2.le))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    have a := h.growth k he hs.le
    have gp := gpos (p s)
    have ap : 0 < p s := lt_of_lt_of_le (mul_pos hs (half_pos he.1)) a
    have b : gamma (p s) ≤ 1+p s := by nlinarith [gsq (p s)]
    have d : p s ≤ gamma (p s) := by nlinarith [gsq (p s)]
    unfold speed
    have ep := he.1
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left b (show 0 ≤ s*η.1 by positivity)]
  simpa using e.const_mul (c)


/-- Restoring the original coordinate directed along the applied force. -/
def physical (κ c : ℝ) (x : ℝ → ℝ) (s : ℝ) := x (κ*c*s)/κ
def velocity (κ c : ℝ) (p : ℝ → ℝ) (s : ℝ) := c*speed (p (κ*c*s))

theorem Path.physical_deriv {x p : ℝ → ℝ} (h : Path x p)
    {κ : ℝ} (hk : 0 < κ) (c s : ℝ) :
    HasDerivAt (physical κ c x) (velocity κ c p s) s := by
  apply (((h.dx (κ*c*s)).comp s ((hasDerivAt_id' s).const_mul (κ*c))).div_const
    κ).congr_deriv
  unfold velocity
  field_simp


/-- Positive bare mass. E is the dimensionless applied force per unit
bare mass, b is the dimensionless electromagnetic coupling. -/
theorem pc4751 (E b : ℝ) (hE : 0 < E) (hb : 0 < b) (hw : b ≤ 1/16) :
    ∃ x p G, Solution (S 2) (E,b) x p G ∧
    (∀ y q H, Solution (S 2) (E,b) y q H → x = y ∧ p = q ∧ EqOn G H (Ici 0)) ∧
    (∀ t, 0 < t → E/2 < deriv p t ∧ deriv p t < 3*E/2 ∧ t*(E/2) ≤ p t) ∧
    ∀ κ c : ℝ, 0 < κ → 0 < c →
      (∀ s, s ≤ 0 → physical κ c x s = 0) ∧
      (∀ s, 0 < s → HasDerivAt (physical κ c x) (velocity κ c p s) s ∧
        0 < velocity κ c p s) ∧ Tendsto (velocity κ c p) atTop (𝓝 c) := by
  have he : Valid (E,b) := ⟨hE,hb,hw⟩
  obtain ⟨x,p,G,h⟩ := existence regular he
  refine ⟨x,p,G,h,fun y q H g => h.unique g regular he,?_,?_⟩
  · intro s hs
    rw [(h.eqn s hs).deriv]
    have g : |accel (E,b) (G s)-E| < E/2 := h.boost regular he hs.le
    obtain ⟨l,u⟩ := abs_lt.mp g
    exact ⟨by linarith,by linarith,h.growth regular he hs.le⟩
  intro κ c hk hc
  refine ⟨?_,?_,?_⟩
  · intro s hs
    rw [physical,(h.rest _ (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ κ*c) hs)).1]
    simp
  · intro s hs
    have pt : 0 < p (κ*c*s) :=
      lt_of_lt_of_le (show 0 < κ*c*s*(E/2) by positivity)
        (h.growth regular he (by positivity))
    exact ⟨h.toPath.physical_deriv hk c s, mul_pos hc (div_pos pt (gpos _))⟩
  have u : Tendsto (fun s : ℝ => κ*c*s) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (b/(κ*c))] with s hs
    exact (div_le_iff₀' (by positivity : 0 < κ*c)).mp hs
  exact (h.terminal regular he c).comp u
end BLTP
#print axioms BLTP.Solution.boost
#print axioms BLTP.Solution.terminal
#print axioms BLTP.pc4751

