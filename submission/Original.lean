import Dimensional
noncomputable section
open Set Filter Topology
namespace BLTP
variable {κ c m e E : ℝ} {η : Drive} {x p q v G : ℝ → ℝ}

def Scaling (κ c m e E : ℝ) (η : Drive) : Prop :=
  ∀ z, |e*E| - e^2*κ^2*(orientation*z) =
    (m*orientation*c)*(accel η z * (κ*c))

theorem Solution.restore (h : Solution (S 2) η x p G) (hk : 0 < κ) (hc : 0 < c)
    (sc : Scaling κ c m e E η) :
    MotionLaw κ c m e E (physical κ c x) (velocity κ c p) := by
  refine ⟨?_,h.toPath.physical_deriv hk c,?_,?_,?_⟩
  · have cs := cSpeed.comp h.cp
    exact continuous_const.mul (cs.comp (by fun_prop : Continuous (fun t : ℝ => κ*c*t)))
  · intro t
    simp only [velocity,abs_mul,abs_of_pos hc]
    exact (mul_lt_of_lt_one_right hc (subluminal _))
  · intro t ht
    obtain ⟨a,b⟩ := h.rest _ (mul_nonpos_of_nonneg_of_nonpos (mul_pos hk hc).le ht)
    simp [physical,velocity,a,b,speed]
  · intro t ht
    have hp := mul_pos (mul_pos hk hc) ht
    have i := h.toPath.history hk hc ht.le
    rw [h.value regular hp.le] at i
    refine ⟨_,i,?_⟩
    rw [scale_momentum hc,sc]
    have d : HasDerivAt (fun y => κ*c*y) (κ*c) t := by
      simpa using (hasDerivAt_id' t).const_mul (κ*c)
    exact ((h.eqn _ hp).comp t d).const_mul _

theorem MotionLaw.reduce (h : MotionLaw κ c m e E q v) (hk : 0 < κ) (hc : 0 < c)
    (hm : m ≠ 0) (sc : Scaling κ c m e E η) :
    ∃ x p, Solution (S 2) η x p (feedback (S 2) x p) ∧
      physical κ c x = q ∧ velocity κ c p = v := by
  obtain ⟨x,p,hp,rfl,rfl⟩ := h.normalize hk hc
  refine ⟨x,p,⟨hp,hp.cFeedback regular,?_,fun _ ht => hp.integral regular ht⟩,rfl,rfl⟩
  intro u hu
  let a := κ*c
  let b := m*orientation*c
  have ha : 0 < a := mul_pos hk hc
  have hb : b ≠ 0 := by unfold b orientation; exact mul_ne_zero (mul_ne_zero hm (by norm_num)) hc.ne'
  obtain ⟨I,hi,hd⟩ := h.law (u/a) (div_pos hu ha)
  have i := tendsto_nhds_unique hi (hp.history hk hc (div_pos hu ha).le)
  rw [i,sc,scale_momentum hc,show κ*c*(u/a)=u by change a*(u/a)=u; field_simp] at hd
  have d := (hd.comp u ((hasDerivAt_id' u).div_const a)).div_const b
  have eq : (fun y => ((fun t => b*p (κ*c*t)) ∘ (fun z => z/a)) y / b) = p := by
    funext y
    change b*p (a*(y/a))/b = p y
    rw [show a*(y/a)=y by field_simp]
    field_simp
  change HasDerivAt (fun y => ((fun t => b*p (κ*c*t)) ∘ (fun z => z/a)) y / b)
    (b*(accel η (feedback (S 2) x p u)*a)*(1/a)/b) u at d
  rw [eq] at d
  apply d.congr_deriv
  field_simp

theorem physical_unique
    (hk : 0 < κ) (hc : 0 < c) (hm : m ≠ 0) (sc : Scaling κ c m e E η)
    (uniq : ∀ y w H, Solution (S 2) η y w H → x = y ∧ p = w ∧ EqOn G H (Ici 0))
    (q v : ℝ → ℝ) (g : MotionLaw κ c m e E q v) :
    q = physical κ c x ∧ v = velocity κ c p := by
  obtain ⟨y,w,hy,rfl,rfl⟩ := g.reduce hk hc hm sc
  obtain ⟨rfl,rfl,_⟩ := uniq y w _ hy
  exact ⟨rfl,rfl⟩

theorem pc4751_physical {κ c m e E : ℝ} (hk : 0 < κ) (hc : 0 < c) (hm : 0 < m)
    (he : e ≠ 0) (hf : E ≠ 0) (hw : κ*e^2/(m*c^2) ≤ 1/16) :
    ∃ q v, MotionLaw κ c m e E q v ∧
      (∀ y w, MotionLaw κ c m e E y w → y = q ∧ w = v) ∧
      (∀ t, 0 < t → 0 < deriv q t) ∧ StrictMonoOn (deriv q) (Ici 0) ∧
      Tendsto (deriv q) atTop (𝓝 c) ∧
      ∃ L C : ℝ, 0 < L ∧ 0 < C ∧ Tendsto (fun t => c*t-q t) atTop (𝓝 L) ∧
        ∀ t, 0 < t → 0 ≤ L-(c*t-q t) ∧ L-(c*t-q t) ≤ C/t := by
  let A := |e*E| / (m*κ*c^2)
  let b := κ*e^2/(m*c^2)
  have da : 0 < A := div_pos (abs_pos.mpr (mul_ne_zero he hf)) (by positivity)
  have db : 0 < b := by unfold b; positivity
  have valid : Valid (A,b) := ⟨da,db,hw⟩
  have sc : Scaling κ c m e E (A,b) := by
    intro z
    simp only [accel,orientation,A,b]
    field_simp
  obtain ⟨x,p,G,h,u,_,a⟩ := pc4751 A b da db hw
  refine ⟨_,_,h.restore hk hc sc,physical_unique hk hc hm.ne' sc u,?_⟩
  have d : deriv (physical κ c x) = velocity κ c p :=
    funext fun t => (h.toPath.physical_deriv hk c t).deriv
  rw [d]
  refine ⟨fun t ht => ((a κ c hk hc).2.1 t ht).2,?_,(a κ c hk hc).2.2,?_⟩
  · intro s hs t ht lt
    exact mul_lt_mul_of_pos_left (h.forward regular valid
      (mul_nonneg (mul_pos hk hc).le (mem_Ici.mp hs))
      (mul_nonneg (mul_pos hk hc).le (mem_Ici.mp ht))
      (mul_lt_mul_of_pos_left lt (mul_pos hk hc))) hc
  obtain ⟨L,hL,lim,rem⟩ := h.lag regular valid
  have time : Tendsto (fun t : ℝ => κ*c*t) atTop atTop := by
    apply tendsto_atTop.2
    intro z
    filter_upwards [eventually_ge_atTop (z/(κ*c))] with t ht
    exact (div_le_iff₀' (mul_pos hk hc)).mp ht
  have eq : ∀ t, c*t-physical κ c x t = (κ*c*t-x (κ*c*t))/κ := by
    intro t
    unfold physical
    field_simp
  refine ⟨L/κ,(2/A^2)/(κ^2*c),by positivity,by positivity,?_,?_⟩
  · exact ((lim.comp time).div_const κ).congr (fun t => (eq t).symm)
  intro t ht
  obtain ⟨hl,hu⟩ := rem _ (mul_pos (mul_pos hk hc) ht)
  rw [eq,← sub_div]
  refine ⟨div_nonneg hl hk.le,(div_le_div_of_nonneg_right hu hk.le).trans ?_⟩
  change (2/A^2)/(κ*c*t)/κ ≤ (2/A^2)/(κ^2*c)/t
  exact le_of_eq (by field_simp)

#print axioms pc4751_physical
end BLTP
