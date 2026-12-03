import Conjectures.ErdosPinnedDistanceCarrierWeights
import Conjectures.ErdosPinnedDistanceQuadruples

/-! Marked-base and clipping estimates for the actual radius fibres in Appendix C. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

/-- A label is marked exactly when it shares an assigned carrier with another
distinct label of the same circle. Unassigned labels use none. -/
def markedBases {ι : Type*} (assign : Plane → Option ι) (F : Finset Plane) :=
  F.filter (fun y => ∃ j, assign y = some j ∧ ∃ z ∈ F, z ≠ y ∧ assign z = some j)

theorem two_marked_of_one {ι : Type*} (assign : Plane → Option ι) (F : Finset Plane)
    (h : (markedBases assign F).Nonempty) : 2 ≤ (markedBases assign F).card := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨hyF,j,hj,z,hzF,hzy,hzj⟩ := mem_filter.mp hy
  apply Finset.one_lt_card.mpr
  exact ⟨y,hy,z,mem_filter.mpr ⟨hzF,j,hzj,y,hyF,hzy.symm,hj⟩,hzy.symm⟩

/-- Weight of the selected bases of good fibres. The choice depends on the complete
fibre, so all three bases on a given circle receive the same radial weight. -/
def selectedBaseWeight (P : Finset Plane) (v : Plane → ℝ → ℝ) (sel : Finset Plane → Finset Plane)
    (x y : Plane) : ℝ :=
  let F := fiber P x (dist x y)
  if F.card=3 ∧ y ∈ sel F then v x (dist x y) else 0

private theorem selected_sum (P : Finset Plane) (x : Plane) (v : Plane → ℝ → ℝ)
    (sel : Finset Plane → Finset Plane) (hsel : ∀ F, sel F ⊆ F) :
    ∑ y ∈ P, selectedBaseWeight P v sel x y = ∑ r ∈ radii P x,
      if (fiber P x r).card=3 then ((sel (fiber P x r)).card : ℝ)*v x r else 0 := by
  let f := selectedBaseWeight P v sel x
  have hz : f x = 0 := by
    have he : x ∉ sel (fiber P x (dist x x)) := fun h => notMem_erase _ _ (mem_filter.mp (hsel _ h)).1
    simp only [f,selectedBaseWeight,he,and_false,ite_false]
  change (∑ y ∈ P, f y) = _
  rw [← sum_erase P hz, ← sum_fiberwise_of_maps_to (g := dist x) (t := radii P x)
    (fun y (hy : y ∈ P.erase x) => mem_image_of_mem (dist x) hy) f]
  apply sum_congr rfl
  intro r _
  let F := fiber P x r
  change (∑ y ∈ F, f y) = if F.card=3 then ((sel F).card : ℝ)*v x r else 0
  have val y (hy : y ∈ F) : f y = if F.card=3 ∧ y ∈ sel F then v x r else 0 := by
    simp only [f,selectedBaseWeight,(mem_filter.mp hy).2,F]
  rw [sum_congr rfl val]
  by_cases good : F.card=3
  · have filt : F.filter (fun y => y ∈ sel F) = sel F := by
      ext
      exact mem_filter.trans (and_iff_right_of_imp (fun h => hsel F h))
    simp only [good,true_and,ite_true,← sum_filter,filt,sum_const,nsmul_eq_mul]
  · simp [good]

def unmarkedFiber {ι : Type*} (assign : Plane → Option ι) (F : Finset Plane) :=
  if (markedBases assign F).Nonempty then ∅ else F

/-- Per pin, weighted good base mass is dominated by 3/2 times the marked mass
plus the mass of good circles on which no base is marked. -/
theorem marked_pin_mass {ι : Type*} (P : Finset Plane) (v : Plane → ℝ → ℝ) (hv : ∀ x r, 0 ≤ v x r)
    (assign : Plane → Option ι) (x : Plane) :
    2*(∑ y ∈ P, selectedBaseWeight P v id x y) ≤
      3*(∑ y ∈ P, selectedBaseWeight P v (markedBases assign) x y) +
      2*(∑ y ∈ P, selectedBaseWeight P v (unmarkedFiber assign) x y) := by
  have hmark (F : Finset Plane) : markedBases assign F ⊆ F := filter_subset ..
  have hbad (F : Finset Plane) : unmarkedFiber assign F ⊆ F := by unfold unmarkedFiber; split <;> simp
  rw [selected_sum P x v id (fun _ => Subset.rfl),selected_sum P x v _ hmark,
    selected_sum P x v _ hbad,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro r _
  let F := fiber P x r
  by_cases hf : F.card=3
  · by_cases hm : (markedBases assign F).Nonempty
    · have h := two_marked_of_one assign F hm
      have h' : (2 : ℝ) ≤ (markedBases assign F).card := by exact_mod_cast h
      change 2*(if F.card=3 then ((id F).card : ℝ)*v x r else 0) ≤ _
      change _ ≤ 3*(if F.card=3 then ((markedBases assign F).card : ℝ)*v x r else 0)+
        2*(if F.card=3 then ((unmarkedFiber assign F).card : ℝ)*v x r else 0)
      simp only [hf,unmarkedFiber,hm,ite_true,id_eq,card_empty,Nat.cast_zero,Nat.cast_ofNat,zero_mul,mul_zero,add_zero]
      nlinarith only [mul_le_mul_of_nonneg_right h' (hv x r)]
    · have he := not_nonempty_iff_eq_empty.mp hm
      change 2*(if F.card=3 then ((id F).card : ℝ)*v x r else 0) ≤
        3*(if F.card=3 then ((markedBases assign F).card : ℝ)*v x r else 0)+
        2*(if F.card=3 then ((unmarkedFiber assign F).card : ℝ)*v x r else 0)
      simp [hf,unmarkedFiber,he]
  · change 2*(if F.card=3 then ((id F).card : ℝ)*v x r else 0) ≤
      3*(if F.card=3 then ((markedBases assign F).card : ℝ)*v x r else 0)+
      2*(if F.card=3 then ((unmarkedFiber assign F).card : ℝ)*v x r else 0)
    simp [hf]


/-- The mass removed by restricting an independent pin–base pair to a good circle
is bounded by the exceptional ordered pairs plus the diagonal. -/
theorem clipped_good_weight_error (P : Finset Plane) (v : Plane → ℝ → ℝ)
    (hv : ∀ x r, v x r ≤ 1) :
    pairWeightSum P (fun x y => v x (dist x y)-selectedBaseWeight P v id x y) ≤
      P.card + exceptionalPairs P := by
  let w := fun x y => v x (dist x y)-selectedBaseWeight P v id x y
  have row (x) (hx : x ∈ P) : ∑ y ∈ P, w x y ≤
      (∑ y ∈ P.erase x, if (fiber P x (dist x y)).card=3 then (0:ℝ) else 1)+1 := by
    rw [← sum_erase_add P (w x) hx]
    apply add_le_add
    · apply sum_le_sum
      intro y hy
      have hm : y ∈ fiber P x (dist x y) := mem_filter.mpr ⟨hy,rfl⟩
      by_cases h : (fiber P x (dist x y)).card=3 <;> simp [w,selectedBaseWeight,h,hm,hv]
    · have hm : x ∉ fiber P x (dist x x) := fun h => notMem_erase _ _ (mem_filter.mp h).1
      simp only [w,selectedBaseWeight,id_eq,hm,and_false,ite_false,sub_zero]
      exact hv _ _
  have h := sum_le_sum row
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,pairWeightSum,w,exceptionalPairs,add_comm] using h

/-- The weighted marked-carrier conclusion on the actual good triples. The two
errors are the weight of circles without a marked side, and the exceptional-pair
count (including the diagonal). No exchangeability inequalities are hypotheses. -/
theorem comparable_good_marked_mass {ι : Type*} (P : Finset Plane) (assign : Plane → Option ι)
    (size : Plane → ℕ) (A : ℕ) (hA : 1 ≤ A) (v : Plane → ℝ → ℝ)
    (hv : ∀ x r, 0 ≤ v x r) (hcap : ∀ x r, v x r ≤ 1)
    (hswap : ∀ x ∈ P, ∀ y ∈ P, v x (dist x y) ≤ (51/50 : ℝ)*v y (dist y x))
    (hbad : 100*pairWeightSum P (selectedBaseWeight P v (unmarkedFiber assign)) ≤
      pairWeightSum P (selectedBaseWeight P v id))
    (hclip : 100*(P.card+exceptionalPairs P) ≤ pairWeightSum P (selectedBaseWeight P v id)) :
    pairWeightSum P (selectedBaseWeight P v id) ≤ 20*pairWeightSum P
      (onPairEvent (fun x y => (∃ j, assign x = some j) ∧ size y ≤ A*size x)
        (selectedBaseWeight P v (markedBases assign))) := by
  let J := {x | ∃ j, assign x = some j}
  let g := selectedBaseWeight P v id
  let m := selectedBaseWeight P v (markedBases assign)
  let b := selectedBaseWeight P v (unmarkedFiber assign)
  let w := fun x y => v x (dist x y)
  have nonneg (sel) (x y) : 0 ≤ selectedBaseWeight P v sel x y := by
    dsimp only [selectedBaseWeight]; split <;> simp [hv]
  have mg x y : m x y ≤ g x y := by
    dsimp only [m,g,selectedBaseWeight,id_eq]
    split
    · rename_i h
      simp [h.1,(mem_filter.mp h.2).1]
    · split <;> simp [hv]
  have mjs x y (h : y ∉ J) : m x y = 0 := by
    dsimp only [m,selectedBaseWeight]
    split
    · rename_i h'
      obtain ⟨_,j,hj,_⟩ := mem_filter.mp h'.2
      exact False.elim (h ⟨j,hj⟩)
    · rfl
  have per := marked_pin_mass P v hv assign
  have all : 2*(pairWeightSum P g - pairWeightSum P b) ≤ 3*pairWeightSum P m := by
    have h := sum_le_sum (fun x (_ : x ∈ P) => per x)
    simp only [sum_add_distrib,← mul_sum] at h
    change 2*((∑ x ∈ P, ∑ y ∈ P, g x y) - ∑ x ∈ P, ∑ y ∈ P, b x y) ≤ 3*∑ x ∈ P, ∑ y ∈ P, m x y
    linarith only [h]
  have masked (x) : 2*(∑ y ∈ P, onPairEvent (fun x _ => x ∈ J) g x y) ≤
      3*(∑ y ∈ P, onPairEvent (fun x _ => x ∈ J) m x y)+2*∑ y ∈ P, b x y := by
    by_cases hx : x ∈ J
    · simpa only [onPairEvent,hx,ite_true] using per x
    · have hb : 0 ≤ ∑ y ∈ P, b x y := sum_nonneg fun y _ => nonneg _ x y
      simp [onPairEvent,hx,hb]
  have gw x y : g x y ≤ w x y := by
    dsimp only [g,selectedBaseWeight,w]; split <;> simp [hv]
  have e := clipped_good_weight_error P v hcap
  apply comparable_marked_weight P (w := w) (g := g) (m := m) (e := pairWeightSum P b)
    (J := J) size A hA (fun x _ y _ => nonneg _ x y) (fun x _ y _ => mg x y)
    (fun x _ y _ => gw x y) (fun x _ y _ => mjs x y) hswap hbad
    ((mul_le_mul_of_nonneg_left e (by norm_num)).trans hclip) all
  have h := sum_le_sum (fun x (_ : x ∈ P) => masked x)
  simp only [sum_add_distrib,← mul_sum] at h
  unfold pairWeightSum
  linarith only [h]

end
end ErdosPinnedDistances
