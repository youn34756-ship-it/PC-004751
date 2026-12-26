import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! ## Kernel -/

noncomputable section
open Set Filter Topology
namespace BLTP

/-- Monotonicity certificate on a closed interval. -/
theorem rise {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x, a < x → x < b → ∃ v, HasDerivAt f v x ∧ 0 ≤ v) : f a ≤ f b := by
  have h : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    · rw [interior_Icc]
      intro x hx
      obtain ⟨v,hv,_⟩ := hd x hx.1 hx.2
      exact hv.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨v,hv,hp⟩ := hd x hx.1 hx.2
      rwa [hv.deriv]
  exact h (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- Normalization of P = J₁(x)/x, K = J₂(x)/x² by their regular
first-order system. Only positive arguments enter the derivatives. -/
structure Bessel (P K : ℝ → ℝ) : Prop where
  cp : Continuous P
  ck : Continuous K
  p0 : P 0 = 1/2
  k0 : K 0 = 1/8
  dp : ∀ x : ℝ, 0 < x → HasDerivAt P (-x*K x) x
  dk : ∀ x : ℝ, 0 < x → HasDerivAt K ((P x-4*K x)/x) x

variable {P K : ℝ → ℝ}

theorem Bessel.initial (h : Bessel P K) {t : ℝ} (ht : 0 ≤ t) :
    P t ≤ 1/2 ∧ -1/2 ≤ P t ∧ |t*K t| ≤ 1/2 := by
  let f := fun x => -((P x)^2 + (x*K x)^2)
  have cp := h.cp
  have ck := h.ck
  have hf : f 0 ≤ f t := by
    apply rise ht (by unfold f; fun_prop)
    intro x hx _
    refine ⟨6*x*(K x)^2,?_,by positivity⟩
    have h1 := (((h.dp x hx).pow 2).add (((hasDerivAt_id' x).fun_mul (h.dk x hx)).pow 2)).neg
    apply h1.congr_deriv
    field_simp
    ring
  simp only [f,h.p0] at hf
  have he : |t*K t|^2 = (t*K t)^2 := sq_abs _
  exact ⟨by nlinarith [sq_nonneg (t*K t)],by nlinarith [sq_nonneg (t*K t)],
    by nlinarith [sq_nonneg (P t)]⟩

/-- Differentiated Bessel recurrence, removing the singularity at zero. -/
theorem Bessel.weighted (h : Bessel P K) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => y^4*K y) (x^3*P x) x := by
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul (h.dk x hx)).congr_deriv
  field_simp
  ring

def Bounds (f g : ℝ → ℝ) : Prop := ∀ x, 0 ≤ x → f x ≤ g x

theorem compare {f g df dg : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ x, 0 < x → HasDerivAt f (df x) x)
    (hg : ∀ x, 0 < x → HasDerivAt g (dg x) x)
    (h0 : f 0 ≤ g 0) (hd : Bounds df dg) : Bounds f g := by
  intro t ht
  have he : g 0-f 0 ≤ g t-f t := by
    apply rise (f:=fun x => g x-f x) ht (by fun_prop)
    intro x hx _
    exact ⟨_,(hg x hx).fun_sub (hf x hx),sub_nonneg.mpr (hd x hx.le)⟩
  linarith

theorem compareK {p k q l : ℝ → ℝ}
    (ck : Continuous k) (cl : Continuous l)
    (hk : ∀ x, 0 < x → HasDerivAt (fun y => y^4*k y) (x^3*p x) x)
    (hl : ∀ x, 0 < x → HasDerivAt (fun y => y^4*l y) (x^3*q x) x)
    (h0 : k 0 ≤ l 0) (hd : Bounds p q) : Bounds k l := by
  intro t ht
  rcases ht.eq_or_lt with he|he
  · exact he ▸ h0
  apply le_of_mul_le_mul_left _ (pow_pos he 4)
  exact compare (df:=fun x => x^3*p x) (dg:=fun x => x^3*q x)
    (by fun_prop) (by fun_prop) hk hl (by norm_num)
    (fun x hx => mul_le_mul_of_nonneg_left (hd x hx) (by positivity)) t ht

theorem compareP {p k q l : ℝ → ℝ}
    (cp : Continuous p) (cq : Continuous q)
    (hp : ∀ x, 0 < x → HasDerivAt p (-x*k x) x)
    (hq : ∀ x, 0 < x → HasDerivAt q (-x*l x) x)
    (h0 : p 0 ≤ q 0) (hd : Bounds l k) : Bounds p q :=
  compare (df:=fun x => -x*k x) (dg:=fun x => -x*l x) cp cq hp hq h0
    (fun x hx => mul_le_mul_of_nonpos_left (hd x hx) (neg_nonpos.mpr hx))

end BLTP
#print axioms BLTP.Bessel.initial
#print axioms BLTP.Bessel.weighted
#print axioms BLTP.compareK
#print axioms BLTP.compareP
end

/-! ## Barriers -/

noncomputable section
namespace BLTP

/-! Rational barriers for the regular Bessel system. The order of
comparison alternates when passing from K to P. -/

def polyP0 (_x : ℝ) : ℝ := 1/2
def polyK0 (_x : ℝ) : ℝ := 1/8
def p1 (x : ℝ) : ℝ := 1/2 - x^2/16
def k1 (x : ℝ) : ℝ := 1/8 - x^2/96
def p2 (x : ℝ) : ℝ := 1/2 - x^2/16 + x^4/384
def k2 (x : ℝ) : ℝ := 1/8 - x^2/96 + x^4/3072
def p3 (x : ℝ) : ℝ := 1/2 - x^2/16 + x^4/384 - x^6/18432
def k3 (x : ℝ) : ℝ := 1/8 - x^2/96 + x^4/3072 - x^6/184320
def p4 (x : ℝ) : ℝ := 1/2 - x^2/16 + x^4/384 - x^6/18432 + x^8/1474560
def k4 (x : ℝ) : ℝ := 1/8 - x^2/96 + x^4/3072 - x^6/184320 + x^8/17694720
def p5 (x : ℝ) : ℝ := 1/2 - x^2/16 + x^4/384 - x^6/18432 + x^8/1474560 - x^10/176947200
def k5 (x : ℝ) : ℝ := 1/8 - x^2/96 + x^4/3072 - x^6/184320 + x^8/17694720 - x^10/2477260800
def p6 (x : ℝ) : ℝ := 1/2 - x^2/16 + x^4/384 - x^6/18432 + x^8/1474560 - x^10/176947200 + x^12/29727129600
def k6 (x : ℝ) : ℝ := 1/8 - x^2/96 + x^4/3072 - x^6/184320 + x^8/17694720 - x^10/2477260800 + x^12/475634073600
def p7 (x : ℝ) : ℝ := 1/2 - x^2/16 + x^4/384 - x^6/18432 + x^8/1474560 - x^10/176947200 + x^12/29727129600 - x^14/6658877030400

private theorem dpolyK0 (x : ℝ) (_ : 0 < x) :
    HasDerivAt (fun y => y^4*polyK0 y) (x^3*polyP0 x) x := by
  unfold polyK0 polyP0
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul (hasDerivAt_const x (1/8:ℝ))).congr_deriv
  ring

private theorem dp1 (x : ℝ) (_ : 0 < x) :
    HasDerivAt p1 (-x*polyK0 x) x := by
  unfold p1 polyK0
  apply ((hasDerivAt_const x (1/2:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 16)).congr_deriv
  ring

private theorem dk1 (x : ℝ) (_ : 0 < x) :
    HasDerivAt (fun y => y^4*k1 y) (x^3*p1 x) x := by
  unfold k1 p1
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul ((hasDerivAt_const x (1/8:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 96))).congr_deriv
  ring

private theorem dp2 (x : ℝ) (_ : 0 < x) :
    HasDerivAt p2 (-x*k1 x) x := by
  unfold p2 k1
  apply (((hasDerivAt_const x (1/2:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 16)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 384)).congr_deriv
  ring

private theorem dk2 (x : ℝ) (_ : 0 < x) :
    HasDerivAt (fun y => y^4*k2 y) (x^3*p2 x) x := by
  unfold k2 p2
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul (((hasDerivAt_const x (1/8:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 96)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 3072))).congr_deriv
  ring

private theorem dp3 (x : ℝ) (_ : 0 < x) :
    HasDerivAt p3 (-x*k2 x) x := by
  unfold p3 k2
  apply ((((hasDerivAt_const x (1/2:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 16)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 384)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 18432)).congr_deriv
  ring

private theorem dk3 (x : ℝ) (_ : 0 < x) :
    HasDerivAt (fun y => y^4*k3 y) (x^3*p3 x) x := by
  unfold k3 p3
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul ((((hasDerivAt_const x (1/8:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 96)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 3072)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 184320))).congr_deriv
  ring

private theorem dp4 (x : ℝ) (_ : 0 < x) :
    HasDerivAt p4 (-x*k3 x) x := by
  unfold p4 k3
  apply (((((hasDerivAt_const x (1/2:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 16)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 384)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 18432)).fun_add (((hasDerivAt_id' x).fun_pow 8).div_const 1474560)).congr_deriv
  ring

private theorem dk4 (x : ℝ) (_ : 0 < x) :
    HasDerivAt (fun y => y^4*k4 y) (x^3*p4 x) x := by
  unfold k4 p4
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul (((((hasDerivAt_const x (1/8:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 96)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 3072)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 184320)).fun_add (((hasDerivAt_id' x).fun_pow 8).div_const 17694720))).congr_deriv
  ring

private theorem dp5 (x : ℝ) (_ : 0 < x) :
    HasDerivAt p5 (-x*k4 x) x := by
  unfold p5 k4
  apply ((((((hasDerivAt_const x (1/2:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 16)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 384)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 18432)).fun_add (((hasDerivAt_id' x).fun_pow 8).div_const 1474560)).fun_sub (((hasDerivAt_id' x).fun_pow 10).div_const 176947200)).congr_deriv
  ring

private theorem dk5 (x : ℝ) (_ : 0 < x) :
    HasDerivAt (fun y => y^4*k5 y) (x^3*p5 x) x := by
  unfold k5 p5
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul ((((((hasDerivAt_const x (1/8:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 96)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 3072)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 184320)).fun_add (((hasDerivAt_id' x).fun_pow 8).div_const 17694720)).fun_sub (((hasDerivAt_id' x).fun_pow 10).div_const 2477260800))).congr_deriv
  ring

private theorem dp6 (x : ℝ) (_ : 0 < x) :
    HasDerivAt p6 (-x*k5 x) x := by
  unfold p6 k5
  apply (((((((hasDerivAt_const x (1/2:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 16)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 384)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 18432)).fun_add (((hasDerivAt_id' x).fun_pow 8).div_const 1474560)).fun_sub (((hasDerivAt_id' x).fun_pow 10).div_const 176947200)).fun_add (((hasDerivAt_id' x).fun_pow 12).div_const 29727129600)).congr_deriv
  ring

private theorem dk6 (x : ℝ) (_ : 0 < x) :
    HasDerivAt (fun y => y^4*k6 y) (x^3*p6 x) x := by
  unfold k6 p6
  apply (((hasDerivAt_id' x).fun_pow 4).fun_mul (((((((hasDerivAt_const x (1/8:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 96)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 3072)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 184320)).fun_add (((hasDerivAt_id' x).fun_pow 8).div_const 17694720)).fun_sub (((hasDerivAt_id' x).fun_pow 10).div_const 2477260800)).fun_add (((hasDerivAt_id' x).fun_pow 12).div_const 475634073600))).congr_deriv
  ring

private theorem dp7 (x : ℝ) (_ : 0 < x) :
    HasDerivAt p7 (-x*k6 x) x := by
  unfold p7 k6
  apply ((((((((hasDerivAt_const x (1/2:ℝ)).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 16)).fun_add (((hasDerivAt_id' x).fun_pow 4).div_const 384)).fun_sub (((hasDerivAt_id' x).fun_pow 6).div_const 18432)).fun_add (((hasDerivAt_id' x).fun_pow 8).div_const 1474560)).fun_sub (((hasDerivAt_id' x).fun_pow 10).div_const 176947200)).fun_add (((hasDerivAt_id' x).fun_pow 12).div_const 29727129600)).fun_sub (((hasDerivAt_id' x).fun_pow 14).div_const 6658877030400)).congr_deriv
  ring

variable {P K : ℝ → ℝ}

theorem Bessel.first (h : Bessel P K) :
    Bounds p1 P ∧ Bounds k1 K ∧ Bounds K polyK0 := by
  have hpolyP0 : Bounds P polyP0 := fun _ hx => (h.initial hx).1
  have hpolyK0 := compareK h.ck (by unfold polyK0; fun_prop) h.weighted dpolyK0 (by norm_num [polyK0,h.k0]) hpolyP0
  have hp1 := compareP (by unfold p1; fun_prop) h.cp dp1 h.dp (by norm_num [p1,h.p0]) hpolyK0
  have hk1 := compareK (by unfold k1; fun_prop) h.ck dk1 h.weighted (by norm_num [k1,h.k0]) hp1
  exact ⟨hp1,hk1,hpolyK0⟩

theorem Bessel.bracket (h : Bessel P K) :
    Bounds k5 K ∧ Bounds K k6 ∧ Bounds p7 P ∧ Bounds P p6 := by
  have hk1 := h.first.2.1
  have hp2 := compareP h.cp (by unfold p2; fun_prop) h.dp dp2 (by norm_num [p2,h.p0]) hk1
  have hk2 := compareK h.ck (by unfold k2; fun_prop) h.weighted dk2 (by norm_num [k2,h.k0]) hp2
  have hp3 := compareP (by unfold p3; fun_prop) h.cp dp3 h.dp (by norm_num [p3,h.p0]) hk2
  have hk3 := compareK (by unfold k3; fun_prop) h.ck dk3 h.weighted (by norm_num [k3,h.k0]) hp3
  have hp4 := compareP h.cp (by unfold p4; fun_prop) h.dp dp4 (by norm_num [p4,h.p0]) hk3
  have hk4 := compareK h.ck (by unfold k4; fun_prop) h.weighted dk4 (by norm_num [k4,h.k0]) hp4
  have hp5 := compareP (by unfold p5; fun_prop) h.cp dp5 h.dp (by norm_num [p5,h.p0]) hk4
  have hk5 := compareK (by unfold k5; fun_prop) h.ck dk5 h.weighted (by norm_num [k5,h.k0]) hp5
  have hp6 := compareP h.cp (by unfold p6; fun_prop) h.dp dp6 (by norm_num [p6,h.p0]) hk5
  have hk6 := compareK h.ck (by unfold k6; fun_prop) h.weighted dk6 (by norm_num [k6,h.k0]) hp6
  have hp7 := compareP (by unfold p7; fun_prop) h.cp dp7 h.dp (by norm_num [p7,h.p0]) hk6
  exact ⟨hk5,hk6,hp7,hp6⟩

theorem Bessel.near (h : Bessel P K) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 5) :
    0 ≤ K x := by
  apply le_trans _ (h.bracket.1 x hx)
  let u := 25-x^2
  have hu' : 0 ≤ u := by unfold u; nlinarith
  have eq : k5 x = u^5/2477260800 + u^4/165150720 + 569*u^3/247726080 +
      3343*u^2/49545216 + 51839*u/33030144 + 138379/99090432 := by
    unfold u k5
    ring
  rw [eq]
  positivity

theorem Bessel.at_five (h : Bessel P K) :
    -66/1000 ≤ P 5 ∧ P 5 ≤ 0 ∧ 0 ≤ K 5 ∧ K 5 ≤ 2/1000 := by
  obtain ⟨_,b,c,d⟩ := h.bracket
  exact ⟨le_trans (by norm_num [p7]) (c 5 (by norm_num)),
    le_trans (d 5 (by norm_num)) (by norm_num [p6]),
    h.near (by norm_num) le_rfl,le_trans (b 5 (by norm_num)) (by norm_num [k6])⟩

end BLTP
#print axioms BLTP.Bessel.bracket
#print axioms BLTP.Bessel.near
#print axioms BLTP.Bessel.at_five
end

/-! ## TailKernel -/

noncomputable section
open Set Filter Topology
namespace BLTP
variable {P K : ℝ → ℝ}

def A (x : ℝ) := 1 - 1/x^2
def Y (P : ℝ → ℝ) (x : ℝ) := x*P x
def V (P K : ℝ → ℝ) (x : ℝ) := P x-x^2*K x
def B (x : ℝ) := (9/25)/x

theorem apos {x : ℝ} (hx : 5 ≤ x) : 0 < A x := by
  unfold A
  rw [sub_pos,div_lt_iff₀ (by nlinarith : 0 < x^2)]
  nlinarith

theorem db {x : ℝ} (hx : 0 < x) : HasDerivAt B (-B x/x) x := by
  apply ((hasDerivAt_const x (9/25 : ℝ)).div (hasDerivAt_id' x) hx.ne').congr_deriv
  unfold B
  field_simp
  ring

theorem Bessel.energy (h : Bessel P K) {t : ℝ} (ht : 5 ≤ t) :
    (Y P t)^2+(V P K t)^2/A t ≤ (9/25)^2 := by
  let f := fun x => -((Y P x)^2+(V P K x)^2/A x)
  have hf : f 5 ≤ f t := by
    apply rise ht
    · have cp := h.cp
      have ck := h.ck
      have ca : ContinuousOn A (Icc 5 t) :=
        continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow 2)
          (fun x hx => by have := hx.1; simp; linarith))
      exact ((show ContinuousOn (fun x => (Y P x)^2) (Icc 5 t) by unfold Y; fun_prop).add
        ((show ContinuousOn (fun x => (V P K x)^2) (Icc 5 t) by unfold V; fun_prop).div ca
        (fun _ hx => (apos hx.1).ne'))).neg
    intro x hx _
    have xp : 0 < x := by linarith
    have ap := apos hx.le
    have dy : HasDerivAt (Y P) (V P K x) x := by
      apply ((hasDerivAt_id' x).fun_mul (h.dp x xp)).congr_deriv
      unfold V
      ring
    have dv : HasDerivAt (V P K) (-V P K x/x-A x*Y P x) x := by
      apply ((h.dp x xp).fun_sub (((hasDerivAt_id' x).fun_pow 2).fun_mul (h.dk x xp))).congr_deriv
      unfold A Y V
      field_simp
      ring
    have da : HasDerivAt A (2/x^3) x := by
      apply (((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).fun_pow 2)
        (by dsimp; positivity)).const_sub 1).congr_deriv
      field_simp
      ring
    refine ⟨2*(V P K x)^2/(x*A x)+2*(V P K x)^2/(x^3*(A x)^2),?_,by positivity⟩
    apply (((dy.fun_pow 2).add ((dv.fun_pow 2).div da ap.ne')).neg).congr_deriv
    dsimp
    field_simp
    ring
  obtain ⟨a,b,c,d⟩ := h.at_five
  have e1 : (Y P 5)^2 ≤ (33/100)^2 := by unfold Y; nlinarith
  have e2 : (V P K 5)^2 ≤ (116/1000)^2 := by
    have e : -116/1000 ≤ V P K 5 := by unfold V; linarith
    have g : V P K 5 ≤ 0 := by unfold V; linarith
    nlinarith
  have a5 : A 5 = 24/25 := by norm_num [A]
  unfold f at hf
  rw [a5] at hf
  linarith

theorem Bessel.tail (h : Bessel P K) {t : ℝ} (ht : 5 ≤ t) :
    -B t ≤ P t ∧ P t ≤ B t := by
  have tp : 0 < t := by linarith
  have ap := apos ht
  have he : (t*P t)^2 ≤ (9/25)^2 := le_trans
    (le_add_of_nonneg_right (show 0 ≤ (V P K t)^2/A t by positivity)) (h.energy ht)
  unfold B
  rw [neg_div',div_le_iff₀ tp,le_div_iff₀ tp]
  constructor <;> nlinarith
end BLTP
#print axioms BLTP.Bessel.energy
#print axioms BLTP.Bessel.tail
end

/-! ## Modulus -/

noncomputable section
open Set Filter Topology
namespace BLTP
variable {P K : ℝ → ℝ} {x : ℝ}

theorem Bessel.small (h : Bessel P K) (hx : 0 ≤ x) :
    1/2 - x^2/16 ≤ P x ∧ 1/8-x^2/96 ≤ K x ∧ K x ≤ 1/8 := by
  exact ⟨h.first.1 x hx,h.first.2.1 x hx,h.first.2.2 x hx⟩

theorem Bessel.control (h : Bessel P K) (hx : 0 ≤ x) :
    |K x| * (1+x^2) ≤ 10 ∧ |P x-4*K x| * (1+x^2) ≤ 10*x^2 := by
  obtain ⟨a,b,c⟩ := h.small hx
  obtain ⟨q,r,u⟩ := h.initial hx
  have z : |K x| ≤ 1 := by
    rcases le_total x 1 with e|e
    · exact abs_le.mpr ⟨by nlinarith,by linarith⟩
    rw [abs_mul,abs_of_nonneg hx] at u
    nlinarith [abs_nonneg (K x)]
  constructor
  · rcases le_total x 5 with ht|ht
    · rw [abs_of_nonneg (h.near hx ht)]
      nlinarith [mul_le_mul_of_nonneg_right c (sq_nonneg x)]
    have ap := apos ht
    have e := h.energy ht
    have v : V P K x ^2 / A x ≤ (9/25)^2 := by linarith [sq_nonneg (Y P x)]
    rw [div_le_iff₀ ap] at v
    have ae : A x ≤ 1 := sub_le_self _ (by positivity)
    have j : |V P K x| ≤ 1 := by nlinarith [sq_abs (V P K x)]
    unfold V at j
    obtain ⟨j1,j2⟩ := abs_le.mp j
    have m : |x^2*K x| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_mul,abs_of_nonneg (sq_nonneg x)] at m
    linarith
  rcases le_total x 1 with ht|ht
  · have j : |P x-4*K x| ≤ x^2 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_left (show x^2 ≤ 1 by nlinarith)
      (abs_nonneg (P x-4*K x))]
  obtain ⟨g,f⟩ := abs_le.mp z
  have j : |P x-4*K x| ≤ 5 := abs_le.mpr ⟨by linarith,by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_right j (sq_nonneg x)]

theorem Bessel.modulus (h : Bessel P K) {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 ≤ C) (hC : 10 ≤ C*(1+a^2)) :
    |K b-K a| ≤ C*(b^2-a^2) := by
  have step : ∀ x, a < x → |(P x-4*K x)/x| ≤ 2*C*x := by
    intro x hx
    have xp := ha.trans_lt hx
    have z := (h.control xp.le).2
    have e : 10 ≤ C*(1+x^2) :=
      hC.trans (mul_le_mul_of_nonneg_left (by nlinarith) hc)
    rw [abs_div,abs_of_pos xp,div_le_iff₀ xp]
    apply le_of_mul_le_mul_right _ (show 0 < 1+x^2 by positivity)
    linarith [mul_le_mul_of_nonneg_right e (sq_nonneg x),sq_nonneg x]
  have ck := h.ck
  have mono : ∀ r : ℝ, |r| ≤ 1 → C*a^2+r*K a ≤ C*b^2+r*K b := by
    intro r hr
    apply rise (f:=fun y => C*y^2+r*K y) hab (by fun_prop)
    intro x hx _
    refine ⟨_,((((hasDerivAt_id' x).fun_pow 2).const_mul C).fun_add
      ((h.dk x (ha.trans_lt hx)).const_mul r)),?_⟩
    have m := mul_le_mul_of_nonneg_right hr (abs_nonneg ((P x-4*K x)/x))
    rw [← abs_mul,one_mul] at m
    have q := (abs_le.mp (m.trans (step x hx))).1
    norm_num
    linarith
  exact abs_le.mpr ⟨by linarith [mono 1 (by norm_num)], by linarith [mono (-1) (by norm_num)]⟩
end BLTP
#print axioms BLTP.Bessel.control
#print axioms BLTP.Bessel.modulus
end

/-! ## Series -/

noncomputable section
open Set Filter Topology
namespace BLTP

/-- J_ν(x) / x^ν, regularized by its defining series. -/
def term (ν n : ℕ) (x : ℝ) :=
  (-1:ℝ)^n*x^(2*n)/(2^(ν+2*n)*(n.factorial : ℝ)*((n+ν).factorial : ℝ))
def S (ν : ℕ) (x : ℝ) := ∑' n, term ν n x

theorem term_est (ν n : ℕ) {x R : ℝ} (hx : |x| ≤ R) :
    ‖term ν n x‖ ≤ (R^2)^n / (n.factorial : ℝ) := by
  rw [Real.norm_eq_abs,term,abs_div,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_pos (by positivity : 0 < (2:ℝ)^(ν+2*n)*n.factorial*(n+ν).factorial),← pow_mul]
  have a : 1 ≤ ((n+ν).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n+ν)
  have b : 1 ≤ (2:ℝ)^(ν+2*n) := one_le_pow₀ (by norm_num)
  have r := (abs_nonneg x).trans hx
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx (2*n))
    (by positivity : 0 ≤ (2:ℝ)^(ν+2*n)*n.factorial*(n+ν).factorial)).trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact le_trans (le_mul_of_one_le_left (by positivity) b)
    (le_mul_of_one_le_right (by positivity) a)

theorem term_sum (ν : ℕ) (x : ℝ) : Summable (fun n => term ν n x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (|x|^2)) (fun n => term_est ν n le_rfl)

theorem splitS (ν : ℕ) (x : ℝ) :
    S ν x = 1/(2^ν*(ν.factorial : ℝ)) + ∑' n, term ν (n+1) x := by
  unfold S
  rw [(term_sum ν x).tsum_eq_zero_add]
  simp [term]

theorem S_zero (ν : ℕ) : S ν 0 = 1/(2^ν*(ν.factorial : ℝ)) := by
  rw [splitS]
  simp [term]

theorem dterm (ν n : ℕ) (x : ℝ) :
    HasDerivAt (term ν (n+1)) (-x*term (ν+1) n x) x := by
  unfold term
  apply ((((hasDerivAt_id' x).fun_pow (2*(n+1))).const_mul ((-1:ℝ)^(n+1))).div_const
    (2^(ν+2*(n+1))*((n+1).factorial : ℝ)*((n+1+ν).factorial : ℝ))).congr_deriv
  rw [show 2*(n+1)-1 = 2*n+1 by omega,show n+1+ν = n+(ν+1) by omega,
      Nat.factorial_succ n,show ν+2*(n+1) = ν+1+2*n+1 by omega]
  push_cast
  rw [pow_succ x,pow_succ (-1:ℝ),pow_succ (2:ℝ) (ν+1+2*n)]
  field_simp

theorem dS (ν : ℕ) (x : ℝ) : HasDerivAt (S ν) (-x*S (ν+1) x) x := by
  let R := |x|+1
  have rp : 0 < R := by unfold R; positivity
  have mx : x ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  have u := (Real.summable_pow_div_factorial (R^2)).mul_left R
  have dm : HasDerivAt (fun y => ∑' n, term ν (n+1) y)
      (∑' n, -x*term (ν+1) n x) x := by
    apply hasDerivAt_tsum_of_isPreconnected
      (g:=fun n => term ν (n+1)) (g':=fun n y => -y*term (ν+1) n y)
      u isOpen_Ioo isPreconnected_Ioo (fun n y _ => dterm ν n y) _
      mx ((summable_nat_add_iff 1).mpr (term_sum ν x)) mx
    intro n y hy
    have hy' := (abs_lt.mpr hy).le
    rw [norm_mul,Real.norm_eq_abs,abs_neg]
    exact mul_le_mul hy' (term_est _ _ hy') (norm_nonneg _) rp.le
  rw [tsum_mul_left] at dm
  have eq : S ν = fun y => 1/(2^ν*(ν.factorial : ℝ)) + ∑' n, term ν (n+1) y :=
    funext (splitS ν)
  rw [eq]
  exact dm.const_add _

theorem relation (n : ℕ) (x : ℝ) :
    term 1 (n+1) x - 4*term 2 (n+1) x = -x^2*term 3 n x := by
  unfold term
  rw [show n+1+2 = n+3 by omega,show n+1+1 = n+2 by omega,
    show 1+2*(n+1) = 3+2*n by omega,show 2+2*(n+1) = 3+2*n+1 by omega,
    pow_succ (2:ℝ) (3+2*n),show 2*(n+1) = 2*n+2 by omega,pow_add x,
    Nat.factorial_succ (n+2),Nat.factorial_succ (n+1),Nat.factorial_succ n,pow_succ (-1:ℝ)]
  push_cast
  field_simp
  ring

theorem regular : Bessel (S 1) (S 2) := by
  refine ⟨continuous_iff_continuousAt.mpr (fun x => (dS 1 x).continuousAt),
    continuous_iff_continuousAt.mpr (fun x => (dS 2 x).continuousAt),
    by norm_num [S_zero,Nat.factorial],by norm_num [S_zero,Nat.factorial],fun y _ => dS 1 y,?_⟩
  intro x hx
  apply (dS 2 x).congr_deriv
  have a := (summable_nat_add_iff 1).mpr (term_sum 1 x)
  have b := (summable_nat_add_iff 1).mpr (term_sum 2 x)
  have r : (∑' n, term 1 (n+1) x) - 4*(∑' n, term 2 (n+1) x) = -x^2*S 3 x := by
    rw [← tsum_mul_left,← a.tsum_sub (b.mul_left 4),S,← tsum_mul_left]
    exact tsum_congr (fun n => relation n x)
  rw [eq_div_iff hx.ne',splitS 1,splitS 2]
  norm_num [Nat.factorial] at *
  linarith
end BLTP
#print axioms BLTP.dS
#print axioms BLTP.regular
end
