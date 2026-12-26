import Foundation

/-! ## History -/

noncomputable section
open Set Filter Topology
namespace BLTP

def rad (w : ℝ → ℝ) (x : ℝ) := Real.sqrt (x^2+(w x)^2)
def R (w : ℝ → ℝ) (x : ℝ) := w x / rad w x

structure History (K : ℝ → ℝ) (d : ℝ) (w I : ℝ → ℝ) (G a : ℝ) : Prop where
  hd : 0 ≤ d
  cw : ContinuousOn w (Ici 0)
  ci : ContinuousOn I (Ici 0)
  w0 : w 0 = 0
  i0 : I 0 = 0
  dw : ∀ x, 0 < x → x < d → ∃ b, 0 ≤ b ∧ b ≤ 2*a ∧ HasDerivAt w (x*b) x
  past : ∀ x, d ≤ x → w x = w d
  di : ∀ x, 0 < x → HasDerivAt I (x*K x*R w x) x
  lim : Tendsto I atTop (𝓝 G)

variable {K w I : ℝ → ℝ} {d G x a : ℝ}

theorem rad_pos (w : ℝ → ℝ) (hx : 0 < x) : 0 < rad w x := by
  unfold rad
  positivity

theorem rsq (w : ℝ → ℝ) (x : ℝ) : (rad w x)^2 = x^2+(w x)^2 :=
  Real.sq_sqrt (by positivity)

theorem History.early (h : History K d w I G a) (hx : 0 ≤ x) (ht : x ≤ d) :
    0 ≤ w x := by
  have hc := h.cw.mono (show Icc 0 x ⊆ Ici 0 from fun _ hy => hy.1)
  have he : w 0 ≤ w x := by
    apply rise hx hc
    intro y hy yt
    obtain ⟨b,hb,_,hda⟩ := h.dw y hy (yt.trans_le ht)
    exact ⟨_,hda,mul_nonneg hy.le hb⟩
  rwa [h.w0] at he

theorem History.nonneg (h : History K d w I G a) (hx : 0 ≤ x) : 0 ≤ w x := by
  rcases le_total x d with h1|h1
  · exact h.early hx h1
  · rw [h.past _ h1]
    exact h.early h.hd le_rfl

theorem History.range (h : History K d w I G a) (hx : 0 < x) :
    0 ≤ R w x ∧ R w x ≤ 1 := by
  have hp := rad_pos w hx
  have hw := h.nonneg hx.le
  unfold R
  rw [div_le_iff₀ hp]
  exact ⟨by positivity,by nlinarith [rsq w x]⟩

theorem History.static (h : History K d w I G a) (hx : d < x) : HasDerivAt w 0 x := by
  apply (hasDerivAt_const x (w d)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  exact h.past y (le_of_lt hy)

theorem dr {b : ℝ} (hx : 0 < x) (hw : HasDerivAt w b x) :
    HasDerivAt (R w) ((x^2*b-x*w x)/(rad w x)^3) x := by
  have hr : HasDerivAt (rad w) ((x+w x*b)/rad w x) x := by
    apply ((((hasDerivAt_id' x).fun_pow 2).fun_add (hw.fun_pow 2)).sqrt
      (by dsimp; positivity)).congr_deriv
    unfold rad
    ring
  have hn := rad_pos w hx
  apply (hw.div hr hn.ne').congr_deriv
  field_simp
  linear_combination b * rsq w x

end BLTP
end

/-! ## Lag -/

noncomputable section
open Set Filter Topology
namespace BLTP

def gamma (p : ℝ) := Real.sqrt (1+p^2)
def speed (p : ℝ) := p/gamma p

theorem gpos (p : ℝ) : 0 < gamma p := by unfold gamma; positivity
theorem gsq (p : ℝ) : (gamma p)^2 = 1+p^2 := Real.sq_sqrt (by positivity)
theorem subluminal (p : ℝ) : |speed p| < 1 := by
  unfold speed
  rw [abs_div, abs_of_pos (gpos p), div_lt_iff₀ (gpos p)]
  nlinarith [gsq p,gpos p,sq_abs p]
theorem cSpeed : Continuous speed := continuous_id.div (by unfold gamma; fun_prop)
  (fun x => (gpos x).ne')

structure Path (x p : ℝ → ℝ) : Prop where
  cp : Continuous p
  dx : ∀ s, HasDerivAt x (speed (p s)) s
  rest : ∀ s, s ≤ 0 → x s = 0 ∧ p s = 0

def gap (x : ℝ → ℝ) (t T : ℝ) := x t-x (t-T)
def dist (x : ℝ → ℝ) (t T : ℝ) := Real.sqrt (T^2-gap x t T ^ 2)
def D (x : ℝ → ℝ) (t T : ℝ) := if T ≤ 0 then T else dist x t T
def W (x p : ℝ → ℝ) (t T : ℝ) := gamma (p (t-T))*gap x t T-T*p (t-T)
def L (x p : ℝ → ℝ) (t T : ℝ) := T-gap x t T * speed (p (t-T))
def F (K x p : ℝ → ℝ) (t T : ℝ) :=
  K (dist x t T)*(gap x t T-T*speed (p (t-T)))

variable {x p : ℝ → ℝ} {t T : ℝ}

theorem Path.cx (h : Path x p) : Continuous x :=
  continuous_iff_continuousAt.mpr fun s => (h.dx s).continuousAt

theorem Path.dgap (h : Path x p) (t T : ℝ) :
    HasDerivAt (gap x t) (speed (p (t-T))) T := by
  apply (((h.dx (t-T)).comp T ((hasDerivAt_id' T).const_sub t)).const_sub (x t)).congr_deriv
  ring

theorem Path.inside (h : Path x p) (t : ℝ) (ht : 0 < T) : |gap x t T| < T := by
  have h1 : StrictMono (fun y => y + gap x t y) := by
    apply strictMono_of_deriv_pos
    intro y
    rw [((hasDerivAt_id' y).fun_add (h.dgap t y)).deriv]
    linarith [(abs_lt.mp (subluminal (p (t-y)))).1]
  have h2 : StrictMono (fun y => y - gap x t y) := by
    apply strictMono_of_deriv_pos
    intro y
    rw [((hasDerivAt_id' y).fun_sub (h.dgap t y)).deriv]
    linarith [(abs_lt.mp (subluminal (p (t-y)))).2]
  have a := h1 ht
  have b := h2 ht
  simp only [gap,sub_zero,sub_self,add_zero] at a b
  unfold gap
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem Path.timelike (h : Path x p) (t : ℝ) (ht : 0 < T) : 0 < T^2-gap x t T^2 := by
  nlinarith [h.inside t ht, sq_abs (gap x t T), abs_nonneg (gap x t T)]

theorem Path.lpos (h : Path x p) (t : ℝ) (ht : 0 < T) : 0 < L x p t T := by
  have q := mul_le_mul_of_nonneg_left (subluminal (p (t-T))).le (abs_nonneg (gap x t T))
  rw [← abs_mul, mul_one] at q
  exact sub_pos.mpr ((le_abs_self _).trans_lt (q.trans_lt (h.inside t ht)))

theorem D_eq (x : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ T) : D x t T = dist x t T := by
  rcases ht.eq_or_lt with h|h
  · subst T; simp [D,dist,gap]
  exact ite_eq_right (not_le.mpr h)

theorem Path.dpos (h : Path x p) (t : ℝ) (ht : 0 < T) : 0 < D x t T := by
  rw [D_eq _ _ ht.le]
  exact Real.sqrt_pos.2 (h.timelike t ht)

theorem Path.dD (h : Path x p) (t : ℝ) (ht : 0 < T) :
    HasDerivAt (D x t) (L x p t T / D x t T) T := by
  rw [D_eq _ _ ht.le]
  have e : HasDerivAt (dist x t) (L x p t T / dist x t T) T := by
    apply ((((hasDerivAt_id' T).fun_pow 2).fun_sub ((h.dgap t T).fun_pow 2)).sqrt
      (h.timelike t ht).ne').congr_deriv
    unfold L dist
    ring
  apply e.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with y hy
  exact D_eq _ _ (le_of_lt hy)

theorem Path.cD (h : Path x p) (t : ℝ) : Continuous (D x t) := by
  have cx := h.cx
  exact continuous_id.if_le (show Continuous (dist x t) by unfold dist gap; fun_prop)
    continuous_id continuous_const (by intro a ha; simp [ha,dist,gap])

theorem Path.dmono (h : Path x p) (t : ℝ) : StrictMono (D x t) := by
  have hs : StrictMonoOn (D x t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (h.cD t).continuousOn
    rw [interior_Ici]
    intro y hy
    rw [(h.dD t hy).deriv]
    exact div_pos (h.lpos t hy) (h.dpos t hy)
  intro a b hab
  rcases le_total 0 a with ha|ha
  · exact hs ha (ha.trans hab.le) hab
  rw [D,ite_eq_left ha]
  rcases le_or_gt b 0 with hb|hb
  · rw [D,ite_eq_left hb]; exact hab
  exact ha.trans_lt (h.dpos t hb)

theorem Path.onto (h : Path x p) (t : ℝ) : Function.Surjective (D x t) := by
  apply (h.cD t).surjective
  · have q : Tendsto (fun y : ℝ => Real.sqrt (y^2-(x t)^2)) atTop atTop :=
      by
        apply Real.tendsto_sqrt_atTop.comp (f:=fun y : ℝ => y^2-(x t)^2)
        rw [tendsto_atTop]
        intro b
        filter_upwards [eventually_ge_atTop (b+(x t)^2+1)] with y hy
        nlinarith [sq_nonneg (y-1)]
    apply q.congr'
    filter_upwards [eventually_ge_atTop t,eventually_ge_atTop (0:ℝ)] with y hy hy0
    rw [D_eq _ _ hy0,dist,gap,(h.rest _ (sub_nonpos.mpr hy)).1,sub_zero]
  apply tendsto_id.congr'
  filter_upwards [eventually_le_atBot (0:ℝ)] with y hy
  exact (ite_eq_left hy).symm

def Path.iso (h : Path x p) (t : ℝ) : ℝ ≃o ℝ :=
  (h.dmono t).orderIsoOfSurjective _ (h.onto t)

end BLTP
#print axioms BLTP.Path.inside
#print axioms BLTP.Path.dmono
#print axioms BLTP.Path.onto
end

/-! ## Change -/

noncomputable section
open Set Filter Topology
namespace BLTP

variable {x p K : ℝ → ℝ} {t T a : ℝ}

theorem Path.wLag (h : Path x p) (ha : HasDerivAt p a (t-T)) :
    HasDerivAt (W x p t) (L x p t T*a) T := by
  have dp : HasDerivAt (fun y => p (t-y)) (-a) T := by
    apply (ha.comp T ((hasDerivAt_id' T).const_sub t)).congr_deriv
    ring
  have dg : HasDerivAt (fun y => gamma (p (t-y))) (-a*speed (p (t-T))) T := by
    apply (((dp.fun_pow 2).const_add 1).sqrt (by dsimp; positivity)).congr_deriv
    unfold speed gamma
    ring
  apply ((dg.fun_mul (h.dgap _ _)).fun_sub ((hasDerivAt_id' T).fun_mul dp)).congr_deriv
  have gn := gpos (p (t-T))
  unfold L speed
  field_simp
  ring

theorem Path.radical (h : Path x p) (t : ℝ) (ht : 0 < T) :
    Real.sqrt ((D x t T)^2+(W x p t T)^2) = gamma (p (t-T))*L x p t T := by
  have g := gpos (p (t-T))
  have l := h.lpos t ht
  have e : gamma (p (t-T))*L x p t T =
      gamma (p (t-T))*T - gap x t T*p (t-T) := by
    unfold L speed
    field_simp
  have a : (D x t T)^2+(W x p t T)^2 = (gamma (p (t-T))*L x p t T)^2 := by
    rw [D_eq _ _ ht.le,dist,Real.sq_sqrt (h.timelike t ht).le,e]
    unfold W
    linear_combination ((gap x t T)^2 - T^2)*gsq (p (t-T))
  rw [a,Real.sqrt_sq (mul_nonneg g.le l.le)]

theorem Path.fLag (h : Path x p) (K : ℝ → ℝ) (t : ℝ) (ht : 0 < T) :
    F K x p t T * (L x p t T / D x t T)⁻¹ =
    D x t T * K (D x t T) * (W x p t T / Real.sqrt ((D x t T)^2+(W x p t T)^2)) := by
  rw [h.radical t ht, F, ← D_eq _ _ ht.le]
  have g := gpos (p (t-T))
  have l := h.lpos t ht
  unfold W speed
  field_simp

/-- Exact self-force as an ordinary improper integral in the time lag.
The primitive fixes both the lower endpoint and the limiting value. -/
def IntegralForce (K x p : ℝ → ℝ) (t G : ℝ) : Prop :=
  ∃ J : ℝ → ℝ, ContinuousOn J (Ici 0) ∧ J 0 = 0 ∧
    (∀ T, 0 < T → HasDerivAt J (F K x p t T) T) ∧ Tendsto J atTop (𝓝 G)

theorem Path.change (h : Path x p) {G A₀ : ℝ} (ht : 0 ≤ t)
    (ha : ∀ s, 0 < s → s < t → ∃ a, 0 ≤ a ∧ a ≤ 2*A₀ ∧ HasDerivAt p a s)
    (hf : IntegralForce K x p t G) : ∃ d w I, History K d w I G A₀ := by
  obtain ⟨J,cj,j0,dj,lim⟩ := hf
  let e := h.iso t
  have e0 : e 0 = 0 := by change D x t 0 = 0; simp [D]
  have z : e.symm 0 = 0 := by exact (congrArg (⇑e.symm) e0.symm).trans (e.symm_apply_apply 0)
  have pos : ∀ y, 0 < y → 0 < e.symm y := fun _ hy => z ▸ e.symm.strictMono hy
  have inv : ∀ y, 0 < y → HasDerivAt (⇑e.symm)
      (L x p t (e.symm y) / D x t (e.symm y))⁻¹ y := by
    intro y hy
    have u := pos y hy
    exact HasDerivAt.of_local_left_inverse (f:=D x t) e.symm.continuous.continuousAt (h.dD t u)
      (div_pos (h.lpos t u) (h.dpos t u)).ne' (Eventually.of_forall e.apply_symm_apply)
  refine ⟨e t, W x p t ∘ e.symm, J ∘ e.symm, ?_⟩
  constructor
  · exact e0 ▸ e.monotone ht
  · have cx := h.cx
    have cp := h.cp
    exact (show Continuous (W x p t) by unfold W gap gamma; fun_prop).comp
      e.symm.continuous |>.continuousOn
  · exact cj.comp e.symm.continuous.continuousOn (fun y hy => by
      show 0 ≤ e.symm y
      exact z ▸ e.symm.monotone (show 0 ≤ y from hy))
  · simp [Function.comp,z,W,gap]
  · simp [Function.comp,z,j0]
  · intro y hy hd
    have u := pos y hy
    have v : e.symm y < t := e.symm_apply_lt.mpr hd
    obtain ⟨a,a0,am,da⟩ := ha (t-e.symm y) (sub_pos.mpr v) (by linarith)
    refine ⟨a,a0,am,?_⟩
    apply ((h.wLag da).comp y (inv y hy)).congr_deriv
    have l := h.lpos t u
    rw [show D x t (e.symm y) = y from e.apply_symm_apply y]
    field_simp
  · intro y hy
    have past : ∀ T, t ≤ T → W x p t T = x t := by
      intro T hT
      obtain ⟨a,b⟩ := h.rest _ (sub_nonpos.mpr hT)
      simp [W,gap,a,b,gamma]
    simp only [Function.comp_apply,e.symm_apply_apply,past t le_rfl]
    exact past _ (e.le_symm_apply.mpr hy)
  · intro y hy
    apply ((dj _ (pos y hy)).comp y (inv y hy)).congr_deriv
    rw [h.fLag K t (pos y hy), show D x t (e.symm y) = y from e.apply_symm_apply y]
    rfl
  · exact lim.comp e.symm.tendsto_atTop
end BLTP
#print axioms BLTP.Path.wLag
#print axioms BLTP.Path.fLag
#print axioms BLTP.Path.change
end
