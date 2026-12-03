import Mathlib

/-! Independent Moser-spindle derivation: two unit-edge rhombi with common
vertex and tips at unit distance. -/

noncomputable def spindle (i : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  let a := Real.sqrt 3
  let b := Real.sqrt 11
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![1/2, a/2], WithLp.toLp 2 ![3/2, a/2],
    WithLp.toLp 2 ![5/6, b/6], WithLp.toLp 2 ![(5-a*b)/12, (5*a+b)/12],
    WithLp.toLp 2 ![5/6+(5-a*b)/12, b/6+(5*a+b)/12]] i

lemma spindle_edges :
    dist (spindle 0) (spindle 1) = 1 ∧ dist (spindle 0) (spindle 2) = 1 ∧
    dist (spindle 1) (spindle 2) = 1 ∧ dist (spindle 1) (spindle 3) = 1 ∧
    dist (spindle 2) (spindle 3) = 1 ∧ dist (spindle 0) (spindle 4) = 1 ∧
    dist (spindle 0) (spindle 5) = 1 ∧ dist (spindle 4) (spindle 5) = 1 ∧
    dist (spindle 4) (spindle 6) = 1 ∧ dist (spindle 5) (spindle 6) = 1 ∧
    dist (spindle 3) (spindle 6) = 1 := by
  have ha : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hb : (Real.sqrt 11)^2 = 11 := Real.sq_sqrt (by norm_num)
  have hab : (Real.sqrt 3)^2 * (Real.sqrt 11)^2 = 33 := by rw [ha, hb]; norm_num
  repeat' constructor
  all_goals
    apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [EuclideanSpace.dist_sq_eq]
    simp [Fin.sum_univ_two, spindle, Real.dist_eq, sq_abs] <;>
      ring_nf <;> simp_all <;> nlinarith

theorem Subproblems.PlaneNotThreeColorable.claim :
    ¬ ∃ c : EuclideanSpace ℝ (Fin 2) → Fin 3, ∀ x y, dist x y = 1 → c x ≠ c y := by
  rintro ⟨c, hc⟩
  obtain ⟨h01,h02,h12,h13,h23,h04,h05,h45,h46,h56,h36⟩ := spindle_edges
  have e01 := hc _ _ h01
  have e02 := hc _ _ h02
  have e12 := hc _ _ h12
  have e13 := hc _ _ h13
  have e23 := hc _ _ h23
  have e04 := hc _ _ h04
  have e05 := hc _ _ h05
  have e45 := hc _ _ h45
  have e46 := hc _ _ h46
  have e56 := hc _ _ h56
  have e36 := hc _ _ h36
  have f : ∀ i j : Fin 3, i ≠ j → i.val ≠ j.val := fun i j h he => h (Fin.ext he)
  have := f _ _ e01
  have := f _ _ e02
  have := f _ _ e12
  have := f _ _ e13
  have := f _ _ e23
  have := f _ _ e04
  have := f _ _ e05
  have := f _ _ e45
  have := f _ _ e46
  have := f _ _ e56
  have := f _ _ e36
  have := (c (spindle 0)).isLt
  have := (c (spindle 1)).isLt
  have := (c (spindle 2)).isLt
  have := (c (spindle 3)).isLt
  have := (c (spindle 4)).isLt
  have := (c (spindle 5)).isLt
  have := (c (spindle 6)).isLt
  omega
