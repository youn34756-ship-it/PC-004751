import Foundation
noncomputable section
open Set Filter Topology
namespace BLTP

def H (t : ℝ) := 1-(3/4)/t^2
def U (P K : ℝ → ℝ) (x : ℝ) := 3/2*P x-x^2*K x
theorem hpos {x : ℝ} (hx : 5 ≤ x) : 0 < H x := by
  unfold H
  rw [sub_pos,div_lt_iff₀ (by nlinarith : 0 < x^2)]
  nlinarith

variable {P K : ℝ → ℝ}
theorem Bessel.decay (h : Bessel P K) {t : ℝ} (ht : 5 ≤ t) :
    |P t| ≤ 1/(t*Real.sqrt t) := by
  let f := fun x => -(x*((Y P x)^2+(U P K x)^2/H x))
  have hf : f 5 ≤ f t := by
    apply rise ht
    · have cp := h.cp
      have ck := h.ck
      have ca : ContinuousOn H (Icc 5 t) :=
        continuousOn_const.sub (continuousOn_const.div (continuousOn_id.pow 2)
          (fun x hx => by have := hx.1; simp; linarith))
      exact (continuousOn_id.mul ((show ContinuousOn (fun x => (Y P x)^2)
        (Icc 5 t) by unfold Y; fun_prop).add
        ((show ContinuousOn (fun x => (U P K x)^2) (Icc 5 t) by unfold U; fun_prop).div ca
        (fun _ hx => (hpos hx.1).ne')))).neg
    intro x hx _
    have xp : 0 < x := by linarith
    have ap := hpos hx.le
    have dy : HasDerivAt (Y P) (U P K x-Y P x/(2*x)) x := by
      apply ((hasDerivAt_id' x).fun_mul (h.dp x xp)).congr_deriv
      unfold U Y
      field_simp
      ring
    have du : HasDerivAt (U P K) (-U P K x/(2*x)-H x*Y P x) x := by
      apply (((h.dp x xp).const_mul (3/2)).fun_sub
         (((hasDerivAt_id' x).fun_pow 2).fun_mul (h.dk x xp))).congr_deriv
      unfold H Y U
      field_simp
      ring
    have dh : HasDerivAt H (3/(2*x^3)) x := by
      apply (((hasDerivAt_const x (3/4:ℝ)).div ((hasDerivAt_id' x).fun_pow 2)
        (by dsimp; positivity)).const_sub 1).congr_deriv
      field_simp
      ring
    refine ⟨3*(U P K x)^2/(2*x^2*(H x)^2),?_,by positivity⟩
    apply (((hasDerivAt_id' x).fun_mul
      ((dy.fun_pow 2).fun_add ((du.fun_pow 2).fun_div dh ap.ne'))).fun_neg).congr_deriv
    dsimp
    field_simp
    ring
  obtain ⟨a,b,c,d⟩ := h.at_five
  have e1 : (Y P 5)^2 ≤ (33/100)^2 := by unfold Y; nlinarith
  have e2 : (U P K 5)^2 ≤ (149/1000)^2 := by
    have e : -149/1000 ≤ U P K 5 := by unfold U; linarith
    have g : U P K 5 ≤ 0 := by unfold U; linarith
    nlinarith
  have a5 : H 5 = 97/100 := by norm_num [H]
  unfold f at hf
  rw [a5] at hf
  have ap := hpos ht
  have tp : 0 < t := by linarith
  have e : t*(Y P t)^2 ≤ 1 := by
    linarith [show 0 ≤ t*((U P K t)^2/H t) by positivity]
  rw [le_div_iff₀ (by positivity)]
  have j : (|P t| *(t*Real.sqrt t))^2 ≤ 1 := by
    rw [mul_pow,sq_abs,mul_pow,Real.sq_sqrt tp.le]
    unfold Y at e
    linarith
  nlinarith

theorem dloss {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => -(2/Real.sqrt y)) (1/(x*Real.sqrt x)) x := by
  apply (((hasDerivAt_const x (2:ℝ)).fun_div ((hasDerivAt_id' x).sqrt hx.ne')
    (Real.sqrt_pos.mpr hx).ne').fun_neg).congr_deriv
  have u := Real.sqrt_pos.mpr hx
  field_simp
  nlinarith [Real.sq_sqrt hx.le]

end BLTP
#print axioms BLTP.Bessel.decay
#print axioms BLTP.dloss

