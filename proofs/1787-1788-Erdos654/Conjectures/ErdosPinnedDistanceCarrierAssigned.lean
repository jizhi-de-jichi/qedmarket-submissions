import Conjectures.ErdosPinnedDistanceCarrierFrames
import Conjectures.ErdosPinnedDistanceCarrierMarks

/-! Map actual marked pin–base pairs to reflected partners on their assigned carriers. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

/-- The raw number of reflected partners over source and target lines selected by rel. -/
def assignedPartnerCount {ι : Type*} (I : Finset ι) (D : ι → CarrierFrame) (A : ι → Finset ℝ)
    (rel : ι → ι → Prop) :=
  ∑ u ∈ (I ×ˢ I).filter (fun u => rel u.1 u.2), ∑ t ∈ A u.1,
    (reflectedBases (A u.2) ((D u.2).projection ((D u.1).site t))).card

/-- The weight of marked pairs in any relation of assigned carrier labels is bounded
by the actual source–target reflected-partner count. -/
theorem assigned_marked_weight_le {ι : Type*} (P : Finset Plane)
    (I : Finset ι) (D : ι → CarrierFrame) (A : ι → Finset ℝ) (assign : Plane → Option ι)
    (repr : ∀ x ∈ P, ∀ i, assign x = some i → i ∈ I ∧ ∃ t ∈ A i, (D i).site t = x)
    (v : Plane → ℝ → ℝ) (hv : ∀ x r, v x r ≤ 1) (rel : ι → ι → Prop) :
    pairWeightSum P (onPairEvent (fun x y => ∃ i j,
      assign x = some i ∧ assign y = some j ∧ rel i j) (selectedBaseWeight P v (markedBases assign))) ≤
        (assignedPartnerCount I D A rel : ℝ) := by
  let R := (I ×ˢ I).filter (fun u => rel u.1 u.2)
  let B := fun (u : ι × ι) t => reflectedBases (A u.2) ((D u.2).projection ((D u.1).site t))
  let pairs := R.sigma (fun u => (A u.1).sigma (B u))
  let f : (Σ _ : ι × ι, Σ _ : ℝ, ℝ) → Plane × Plane :=
    fun q => ((D q.1.1).site q.2.1,(D q.1.2).site q.2.2)
  let E := fun x y => ∃ i j, assign x = some i ∧ assign y = some j ∧ rel i j
  let Q := (P ×ˢ P).filter (fun q => E q.1 q.2 ∧ q.2 ∈ markedBases assign (fiber P q.1 (dist q.1 q.2)))
  have bound : pairWeightSum P (onPairEvent E (selectedBaseWeight P v (markedBases assign))) ≤ (Q.card : ℝ) := by
    unfold pairWeightSum
    rw [← sum_product']
    rw [show (Q.card : ℝ) = ∑ q ∈ P ×ˢ P, if E q.1 q.2 ∧ q.2 ∈ markedBases assign (fiber P q.1 (dist q.1 q.2)) then (1 : ℝ) else 0 from (sum_boole ..).symm]
    apply sum_le_sum
    intro q _
    dsimp only [onPairEvent,selectedBaseWeight]
    by_cases he : E q.1 q.2 <;> by_cases hm : q.2 ∈ markedBases assign (fiber P q.1 (dist q.1 q.2))
    all_goals by_cases hf : (fiber P q.1 (dist q.1 q.2)).card = 3
    all_goals simp [he,hm,hf,hv]
  have cover : Q ⊆ pairs.image f := by
    intro q hq
    obtain ⟨⟨hp,hy⟩,⟨i,j,hi,hj,hrel⟩,hmark⟩ := (show (q.1 ∈ P ∧ q.2 ∈ P) ∧ E q.1 q.2 ∧
        q.2 ∈ markedBases assign (fiber P q.1 (dist q.1 q.2)) by simpa only [Q,mem_filter,mem_product] using hq)
    obtain ⟨hiI,t,ht,eqp⟩ := repr _ hp i hi
    obtain ⟨hjI,s,hs,eqy⟩ := repr _ hy j hj
    obtain ⟨_,l,hyl,z,hz,hne,hzl⟩ := mem_filter.mp hmark
    obtain rfl : j = l := Option.some.inj (hj.symm.trans hyl)
    obtain ⟨_,u,hu,equ⟩ := repr z (mem_of_mem_erase (mem_filter.mp hz).1) j hzl
    have hd : dist ((D i).site t) ((D j).site s) = dist ((D i).site t) ((D j).site u) := by
      rw [eqp,eqy,equ]
      exact (mem_filter.mp hz).2.symm
    have hsu : s ≠ u := fun h => hne (equ.symm.trans ((congrArg (D j).site h.symm).trans eqy))
    have hu' := CarrierFrame.other_coordinate_eq hsu hd
    refine mem_image.mpr ⟨⟨(i,j),t,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mk_mem_product hiI hjI,hrel⟩,
      mem_sigma.mpr ⟨ht,?_⟩⟩,Prod.ext eqp eqy⟩
    exact mem_filter.mpr ⟨hs,hu' ▸ hu,hu' ▸ hsu.symm⟩
  exact bound.trans (by exact_mod_cast (show Q.card ≤ assignedPartnerCount I D A rel by
    simpa only [pairs,card_sigma,R,B,assignedPartnerCount] using (card_le_card cover).trans card_image_le))


/-- Combining fibre exchangeability with the geometric map gives an actual count of
reflected carrier partners, with the target at most L times the source population. -/
theorem marked_mass_forces_carrier_partners {ι : Type*} (P : Finset Plane)
    (I : Finset ι) (D : ι → CarrierFrame) (A : ι → Finset ℝ) (assign : Plane → Option ι)
    (repr : ∀ x ∈ P, ∀ i, assign x = some i → i ∈ I ∧ ∃ t ∈ A i, (D i).site t = x)
    (L : ℕ) (hL : 1 ≤ L) (v : Plane → ℝ → ℝ) (hv : ∀ x r, 0 ≤ v x r) (hcap : ∀ x r, v x r ≤ 1)
    (hswap : ∀ x ∈ P, ∀ y ∈ P, v x (dist x y) ≤ (51/50 : ℝ)*v y (dist y x))
    (hbad : 100*pairWeightSum P (selectedBaseWeight P v (unmarkedFiber assign)) ≤
      pairWeightSum P (selectedBaseWeight P v id))
    (hclip : 100*(P.card+exceptionalPairs P) ≤ pairWeightSum P (selectedBaseWeight P v id)) :
    pairWeightSum P (selectedBaseWeight P v id) ≤
      20*(assignedPartnerCount I D A (fun i j => (A j).card ≤ L*(A i).card) : ℝ) := by
  let size := fun x => ((assign x).map (fun i => (A i).card)).getD 0
  have h := comparable_good_marked_mass P assign size L hL v hv hcap hswap hbad hclip
  have count := assigned_marked_weight_le P I D A assign repr v hcap (fun i j => (A j).card ≤ L*(A i).card)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ count
  apply sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hx : ∃ i, assign x = some i
  · obtain ⟨i,hi⟩ := hx
    by_cases hy : ∃ j, assign y = some j
    · obtain ⟨j,hj⟩ := hy
      simp [onPairEvent,hi,hj,size]
    · have hm : selectedBaseWeight P v (markedBases assign) x y = 0 := by
        dsimp only [selectedBaseWeight]
        split
        · rename_i h
          obtain ⟨_,j,hj,_⟩ := mem_filter.mp h.2
          exact False.elim (hy ⟨j,hj⟩)
        · rfl
      simp [onPairEvent,hm]
  · have H : ¬∃ i j, assign x = some i ∧ assign y = some j ∧ (A j).card ≤ L*(A i).card :=
      fun ⟨i,_,hi,_⟩ => hx ⟨i,hi⟩
    simp only [onPairEvent,hx,false_and,H,ite_false,le_refl]

end
end ErdosPinnedDistances
