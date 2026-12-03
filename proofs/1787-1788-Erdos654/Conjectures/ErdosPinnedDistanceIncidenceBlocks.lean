import Conjectures.ErdosPinnedDistanceIncidenceGrid

/-! A rank grid for Cartesian products. Each monotone branch of a pair of scalar pins
visits at most twice the number of coordinate blocks. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section

private def axisRank (A : Finset ℝ) (x : ℝ) : ℕ := (A.filter (· < x)).card

private theorem rank_mono (A : Finset ℝ) : Monotone (axisRank A) := by
  intro x y hxy
  exact card_le_card (fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans_le hxy⟩)

private theorem rank_strict (A : Finset ℝ) : StrictMonoOn (axisRank A) (A : Set ℝ) := by
  intro x hx y _ hxy
  apply card_lt_card
  apply (ssubset_iff_of_subset (fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans hxy⟩)).mpr
  exact ⟨x,mem_filter.mpr ⟨hx,hxy⟩,by simp⟩

private def axisBlock (A : Finset ℝ) (b i : ℕ) := A.filter (fun x => axisRank A x / b = i)

private theorem block_card (A : Finset ℝ) {b : ℕ} (hb : 0 < b) (i : ℕ) :
    (axisBlock A b i).card ≤ b := by
  calc
   _ ≤ (range b).card := ?_
   _ = b := card_range b
  apply card_le_card_of_injOn (fun x => axisRank A x % b)
  · intro x _; exact mem_range.mpr (Nat.mod_lt _ hb)
  · intro x hx y hy he
    obtain ⟨hx',hbx⟩ := mem_filter.mp hx
    obtain ⟨hy',hby⟩ := mem_filter.mp hy
    apply (rank_strict A).injOn hx' hy'
    have eu := Nat.div_add_mod (axisRank A x) b
    have ev := Nat.div_add_mod (axisRank A y) b
    rw [hbx] at eu; rw [hby] at ev
    exact eu.symm.trans ((congrArg (b*i + ·) he).trans ev)

private def gridIndex (A : Finset ℝ) (b : ℕ) (z : ℝ × ℝ) : ℕ × ℕ :=
  (axisRank A z.1 / b, axisRank A z.2 / b)
private def gridCell (A : Finset ℝ) (b : ℕ) (i : ℕ × ℕ) :=
  axisBlock A b i.1 ×ˢ axisBlock A b i.2
private def grid (A : Finset ℝ) (b : ℕ) :=
  range (A.card/b+1) ×ˢ range (A.card/b+1)

private theorem cell_mem {A : Finset ℝ} {b : ℕ} {i : ℕ × ℕ} {z : ℝ × ℝ} :
    z ∈ gridCell A b i ↔ z ∈ A ×ˢ A ∧ gridIndex A b z = i := by
  simp [gridCell,axisBlock,gridIndex,Prod.ext_iff,and_assoc,and_left_comm]

private theorem index_mem (A : Finset ℝ) (b : ℕ) (z : ℝ × ℝ) : gridIndex A b z ∈ grid A b := by
  have h (x : ℝ) : axisRank A x / b < A.card/b+1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (card_le_card (filter_subset (· < x) A)))
  exact mem_product.mpr ⟨mem_range.mpr (h z.1),mem_range.mpr (h z.2)⟩

/-- On each of the four possible pole-side combinations both coordinates increase. -/
private theorem branch_mono {c : MixedCurve} (hc : c.Valid) {r t : ℝ} (hrt : r ≤ t)
    (hr : r ≠ c.1.1 ∧ r ≠ c.2.1) (ht : t ≠ c.1.1 ∧ t ≠ c.2.1)
    (hs : (decide (r<c.1.1),decide (r<c.2.1)) = (decide (t<c.1.1),decide (t<c.2.1))) :
    (c.atParameter r).1 ≤ (c.atParameter t).1 ∧ (c.atParameter r).2 ≤ (c.atParameter t).2 := by
  rcases hrt.eq_or_lt with rfl | hlt
  · exact ⟨le_rfl,le_rfl⟩
  have step {u h : ℝ} (hh : 0 < h) (hr' : r ≠ u)
      (he : decide (r<u) = decide (t<u)) : mixedPin u h r ≤ mixedPin u h t := by
    apply le_of_lt (mixedPin_strictMono_on_branch hh hlt ?_)
    by_cases hu : r < u
    · left; simpa [hu] using he.symm
    · right; exact lt_of_le_of_ne (le_of_not_gt hu) hr'.symm
  exact ⟨step hc.1 hr.1 (congrArg Prod.fst hs),step hc.2.1 hr.2 (congrArg Prod.snd hs)⟩

private theorem visited_cells_bound (c : MixedCurve) (hc : c.Valid) (A : Finset ℝ) (b : ℕ)
    [DecidablePred c.Contains] :
    ((grid A b).filter fun i => ((gridCell A b i).filter c.Contains).Nonempty).card ≤
      4*(2*(A.card/b+1)) := by
  classical
  let U := (grid A b).filter fun i => ((gridCell A b i).filter c.Contains).Nonempty
  have H (i) (hi : i ∈ U) : ∃ t, (t ≠ c.1.1 ∧ t ≠ c.2.1) ∧ gridIndex A b (c.atParameter t) = i := by
    obtain ⟨z,hz⟩ := (mem_filter.mp hi).2
    obtain ⟨hz',r,hr,ht,rfl⟩ := mem_filter.mp hz
    exact ⟨r,⟨hr,ht⟩,(cell_mem.mp hz').2⟩
  let t (i) := if hi : i ∈ U then Classical.choose (H i hi) else 0
  have ht (i) (hi : i ∈ U) : (t i ≠ c.1.1 ∧ t i ≠ c.2.1) ∧ gridIndex A b (c.atParameter (t i)) = i := by
    simpa [t,hi] using Classical.choose_spec (H i hi)
  let side (i) := (decide (t i < c.1.1),decide (t i < c.2.1))
  let tag (i : ℕ × ℕ) := (side i, i.1+i.2)
  let Q := (univ : Finset (Bool × Bool)) ×ˢ range (2*(A.card/b+1))
  have hm {i j} (hi : i ∈ U) (hj : j ∈ U) (he : side i = side j) (hij : t i ≤ t j) :
      i.1 ≤ j.1 ∧ i.2 ≤ j.2 := by
    obtain ⟨hx,hy⟩ := branch_mono hc hij (ht i hi).1 (ht j hj).1 he
    rw [← (ht i hi).2,← (ht j hj).2]
    exact ⟨Nat.div_le_div_right (rank_mono A hx),Nat.div_le_div_right (rank_mono A hy)⟩
  have htag : Set.InjOn tag (U : Set (ℕ × ℕ)) := by
    intro i hi j hj he
    have he₁ : side i = side j := congrArg Prod.fst he
    have he₂ : i.1+i.2 = j.1+j.2 := congrArg Prod.snd he
    rcases le_total (t i) (t j) with hij | hji
    · obtain ⟨h₁,h₂⟩ := hm hi hj he₁ hij
      exact Prod.ext (by omega) (by omega)
    · obtain ⟨h₁,h₂⟩ := hm hj hi he₁.symm hji
      exact Prod.ext (by omega) (by omega)
  have hcard : U.card ≤ Q.card := by
    apply card_le_card_of_injOn tag _ htag
    intro i hi
    have ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hi).1
    apply mem_product.mpr; refine ⟨mem_univ _,mem_range.mpr ?_⟩
    have h₁' := mem_range.mp h₁
    have h₂' := mem_range.mp h₂
    change i.1+i.2 < 2*(A.card/b+1); omega
  simpa [Q] using hcard

/-- Finite Cartesian incidence estimate. The block width may be chosen independently
of the input size. Choosing it on the scale of the nineteenth root gives the power
saving needed for the mixed line count. -/
theorem mixedCurve_grid_bound (F : Finset MixedCurve) (hF : ∀ c ∈ F, c.Valid)
    (A : Finset ℝ) {b : ℕ} (hb : 0 < b) [DecidableRel MixedCurve.Contains] :
    ∑ c ∈ F, ((A ×ˢ A).filter c.Contains).card ≤
      64*F.card*(A.card/b+1) + (A.card/b+1)^2*b^20 := by
  classical
  let G := grid A b
  let hit (c : MixedCurve) (i : ℕ × ℕ) := ((gridCell A b i).filter c.Contains).Nonempty
  have split (c : MixedCurve) : ((A ×ˢ A).filter c.Contains).card =
      ∑ i ∈ G, ((gridCell A b i).filter c.Contains).card := by
    rw [card_eq_sum_card_fiberwise (f := gridIndex A b) (t := G) (fun z _ => index_mem A b z)]
    apply sum_congr rfl; intro i _; congr 1; ext z; simp only [mem_filter,cell_mem]; tauto
  have per (i : ℕ × ℕ) : ∑ c ∈ F, ((gridCell A b i).filter c.Contains).card ≤
      8*(F.filter (fun c => hit c i)).card + b^20 := by
    apply (mixedCurve_cell_bound F hF _).trans
    apply Nat.add_le_add_left
    have hC : (gridCell A b i).card ≤ b^2 := by
      rw [gridCell,card_product,pow_two]
      exact Nat.mul_le_mul (block_card A hb _) (block_card A hb _)
    exact (Nat.pow_le_pow_left hC 10).trans_eq (by ring)
  have hits : ∑ i ∈ G, (F.filter fun c => hit c i).card ≤
      F.card*(4*(2*(A.card/b+1))) := by
    calc
      _ = ∑ c ∈ F, (G.filter fun i => hit c i).card := by
        simp only [card_filter]; rw [sum_comm]
      _ ≤ ∑ _c ∈ F, 4*(2*(A.card/b+1)) :=
        sum_le_sum fun c hc => visited_cells_bound c (hF c hc) A b
      _ = _ := by simp
  calc
    _ = ∑ i ∈ G, ∑ c ∈ F, ((gridCell A b i).filter c.Contains).card := by
      simp_rw [split]; rw [sum_comm]
    _ ≤ ∑ i ∈ G, (8*(F.filter (fun c => hit c i)).card + b^20) :=
      sum_le_sum fun i _ => per i
    _ = 8*(∑ i ∈ G, (F.filter fun c => hit c i).card) + (A.card/b+1)^2*b^20 := by
      rw [sum_add_distrib,← mul_sum]; simp [G,grid,pow_two]
    _ ≤ _ := by
      apply Nat.add_le_add_right
      exact (Nat.mul_le_mul_left 8 hits).trans_eq (by ring)

end
end ErdosPinnedDistances
