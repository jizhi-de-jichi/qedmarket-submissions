import Conjectures.ErdosPinnedDistanceHullSlabs

/-! A linear bound on the overlay of two one-dimensional subdivisions with tied boundaries. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset
noncomputable section
open Classical

universe u

def IntervalOn (X s : Finset ℝ) : Prop :=
  s ⊆ X ∧ ∀ a ∈ s, ∀ b ∈ s, ∀ x ∈ X, a ≤ x → x ≤ b → x ∈ s

/-- Charge every intersection to the later of its two left endpoints. A point with
multiplicity at most k accounts for at most k pairs for either owning interval. -/
theorem interval_overlay {α β : Type u} (X : Finset ℝ) (L : Finset α) (U : Finset β)
    (A : α → Finset ℝ) (B : β → Finset ℝ) (k : ℕ)
    (hA : ∀ i ∈ L, IntervalOn X (A i)) (hB : ∀ j ∈ U, IntervalOn X (B j))
    (hmA : ∀ x ∈ X, (L.filter (x ∈ A ·)).card ≤ k)
    (hmB : ∀ x ∈ X, (U.filter (x ∈ B ·)).card ≤ k) :
    ((L ×ˢ U).filter (fun p => ((A p.1) ∩ (B p.2)).Nonempty)).card ≤
      k*(L.card+U.card) := by
  let left (s : Finset ℝ) := if h : s.Nonempty then s.min' h else 0
  have left_mem {s : Finset ℝ} (hs : s.Nonempty) : left s ∈ s := by simpa [left,hs] using min'_mem s hs
  have left_le {s : Finset ℝ} {x : ℝ} (hx : x ∈ s) : left s ≤ x := by
    simp only [left,dite_eq_left (show s.Nonempty from ⟨x,hx⟩)]
    exact min'_le _ _ hx
  let S := (L ×ˢ U).filter (fun p => ((A p.1) ∩ (B p.2)).Nonempty)
  let Q := S.filter (fun p => left (B p.2) ≤ left (A p.1))
  let R := S \ Q
  have hQ (i : α) : Q.filter (fun p => p.1 = i) ⊆
      {i} ×ˢ U.filter (left (A i) ∈ B ·) := by
    rintro ⟨i',j⟩ hh
    obtain ⟨hQ,he⟩ := mem_filter.mp hh
    change i' = i at he
    subst i'
    obtain ⟨hS,hord⟩ := mem_filter.mp hQ
    obtain ⟨hLU,x,hx⟩ := mem_filter.mp hS
    obtain ⟨hi,hj⟩ := mem_product.mp hLU
    obtain ⟨hxA,hxB⟩ := mem_inter.mp hx
    have hl := left_mem (show (A i).Nonempty from ⟨_,hxA⟩)
    refine mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨hj,?_⟩⟩
    exact (hB j hj).2 _ (left_mem ⟨_,hxB⟩) _ hxB _ ((hA i hi).1 hl) hord (left_le hxA)
  have hR (j : β) : R.filter (fun p => p.2 = j) ⊆
      L.filter (left (B j) ∈ A ·) ×ˢ {j} := by
    rintro ⟨i,j'⟩ hh
    obtain ⟨hR,he⟩ := mem_filter.mp hh
    change j' = j at he
    subst j'
    obtain ⟨hS,hnot⟩ := mem_sdiff.mp hR
    have hord : left (A i) ≤ left (B j) :=
      le_of_not_ge (fun hh => hnot (mem_filter.mpr ⟨hS,hh⟩))
    obtain ⟨hLU,x,hx⟩ := mem_filter.mp hS
    obtain ⟨hi,hj⟩ := mem_product.mp hLU
    obtain ⟨hxA,hxB⟩ := mem_inter.mp hx
    have hl := left_mem (show (B j).Nonempty from ⟨_,hxB⟩)
    refine mem_product.mpr ⟨mem_filter.mpr ⟨hi,?_⟩,mem_singleton_self _⟩
    exact (hA i hi).2 _ (left_mem ⟨_,hxA⟩) _ hxA _ ((hB j hj).1 hl) hord (left_le hxB)
  have M {ι : Type u} (I : Finset ι) (W : ι → Finset ℝ) (hw : ∀ i ∈ I, IntervalOn X (W i))
      (hm : ∀ x ∈ X, (I.filter (x ∈ W ·)).card ≤ k) (x : ℝ) :
      (I.filter (x ∈ W ·)).card ≤ k := by
    by_cases hx : x ∈ X
    · exact hm x hx
    have he : I.filter (x ∈ W ·) = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => by
      obtain ⟨hiI,hix⟩ := mem_filter.mp hi
      exact hx ((hw i hiI).1 hix))
    simp [he]
  have qbound : Q.card ≤ L.card*k := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := L)
      (fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1)]
    calc
      _ ≤ ∑ _i ∈ L, k := sum_le_sum fun i _ => (Finset.card_le_card (hQ i)).trans
        (by simpa using M U B hB hmB (left (A i)))
      _ = _ := by simp
  have rbound : R.card ≤ U.card*k := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := U)
      (fun p hp => (mem_product.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).2)]
    calc
      _ ≤ ∑ _i ∈ U, k := sum_le_sum fun j _ => (Finset.card_le_card (hR j)).trans
        (by simpa using M L A hA hmA (left (B j)))
      _ = _ := by simp
  have htotal := card_sdiff_add_card_eq_card (filter_subset (fun p => left (B p.2) ≤ left (A p.1)) S)
  change R.card + Q.card = S.card at htotal
  change S.card ≤ _
  rw [← htotal,mul_add,mul_comm k L.card,mul_comm k U.card]
  omega

end
end HullSampling
end ErdosPinnedDistances
