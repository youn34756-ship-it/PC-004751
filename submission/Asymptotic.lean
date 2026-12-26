import PC4751
noncomputable section
open Set Filter Topology
namespace BLTP
variable {P K x p G : ℝ → ℝ} {η : Drive} {t : ℝ}

theorem Solution.forward (h : Solution K η x p G) (k : Bessel P K) (he : Valid η) :
    StrictMonoOn (fun t => speed (p t)) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (cSpeed.comp h.cp).continuousOn
  rw [interior_Ici]
  intro t ht
  have ds : HasDerivAt speed (1/(gamma (p t))^3) (p t) := by
    have gp := gpos (p t)
    have gg : HasDerivAt gamma (p t/gamma (p t)) (p t) := by
      apply ((((hasDerivAt_id' (p t)).fun_pow 2).const_add 1).sqrt
        (by dsimp; positivity)).congr_deriv
      unfold gamma
      ring
    apply ((hasDerivAt_id' (p t)).div gg gp.ne').congr_deriv
    field_simp
    linear_combination gsq (p t)
  have dp := h.eqn t ht
  have e : HasDerivAt (fun s => speed (p s))
      (1/(gamma (p t))^3 * accel η (G t)) t := ds.comp t dp
  change 0 < deriv (fun s => speed (p s)) t
  rw [e.deriv]
  exact mul_pos (div_pos one_pos (pow_pos (gpos _) _))
    (by linarith [(abs_lt.mp (h.boost k he (show 0 ≤ t from (show 0 < t from ht).le))).1,he.1])

theorem Solution.deficit (h : Solution K η x p G) (k : Bessel P K) (he : Valid η)
    (ht : 0 < t) : 1-speed (p t) ≤ (2/η.1^2)/t^2 := by
  have ep := he.1
  have a := h.growth k he ht.le
  have pt : 0 < p t := lt_of_lt_of_le (mul_pos ht (half_pos ep)) a
  have gp := gpos (p t)
  have u : p t ≤ gamma (p t) := by nlinarith [gsq (p t)]
  have eq : 1-speed (p t) = 1/(gamma (p t)*(gamma (p t)+p t)) := by
    unfold speed
    field_simp
    nlinarith [gsq (p t)]
  rw [eq]
  field_simp
  nlinarith [pow_le_pow_left₀ (by positivity) a 2,gsq (p t)]

theorem Solution.lag (h : Solution K η x p G) (k : Bessel P K) (he : Valid η) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun t => t-x t) atTop (𝓝 L) ∧
      ∀ t, 0 < t → 0 ≤ L-(t-x t) ∧ L-(t-x t) ≤ (2/η.1^2)/t := by
  let f := fun y => y-x y
  let C := 2/η.1^2
  have ep := he.1
  have cp : 0 < C := by unfold C; positivity
  have df : ∀ y, HasDerivAt f (1-speed (p y)) y :=
    fun y => (hasDerivAt_id' y).fun_sub (h.dx y)
  have cf := continuous_iff_continuousAt.mpr (fun y => (df y).continuousAt)
  have m : StrictMono f := by
    apply strictMono_of_deriv_pos
    intro y
    rw [(df y).deriv]
    exact sub_pos.mpr (abs_lt.mp (subluminal _)).2
  have bound : ∀ t, 0 < t → ∀ y, t ≤ y → f y ≤ f t + C/t := by
    intro t ht y hy
    have e : -(f t + C/t) ≤ -(f y + C/y) := by
      apply rise (f:=fun u => -(f u+C/u)) hy
      · exact (cf.continuousOn.add (continuousOn_const.div continuousOn_id
          (fun z hz => (ht.trans_le hz.1).ne'))).neg
      intro z hz _
      have zp := ht.trans hz
      have dc : HasDerivAt (fun s => C/s) (-C/z^2) z := by
        apply ((hasDerivAt_const z C).fun_div (hasDerivAt_id' z) zp.ne').congr_deriv
        ring
      exact ⟨_,((df z).fun_add dc).fun_neg,by
        have u : 1-speed (p z) ≤ C/z^2 := h.deficit k he zp
        rw [show -C/z^2 = -(C/z^2) by ring]
        linarith⟩
    linarith [div_pos cp (ht.trans_le hy)]
  have bdd : BddAbove (range f) := by
    refine ⟨f 1 + C/1,?_⟩
    rintro _ ⟨y,rfl⟩
    rcases le_total y 1 with a|a
    · exact (m.monotone a).trans (le_add_of_nonneg_right (by positivity))
    exact bound 1 one_pos _ a
  have l := tendsto_atTop_ciSup m.monotone bdd
  refine ⟨⨆ t, f t,?_,l,?_⟩
  · have a : f 0 = 0 := by simp [f,(h.rest _ le_rfl).1]
    exact lt_of_lt_of_le (a ▸ m zero_lt_one : (0:ℝ) < f 1) (le_ciSup bdd 1)
  intro t ht
  refine ⟨sub_nonneg.mpr (le_ciSup bdd t),?_⟩
  have u : (⨆ y, f y) ≤ f t + C/t := le_of_tendsto l
    ((eventually_ge_atTop t).mono (bound t ht))
  exact sub_le_iff_le_add'.mpr u

end BLTP
#print axioms BLTP.Solution.forward
#print axioms BLTP.Solution.deficit
#print axioms BLTP.Solution.lag

