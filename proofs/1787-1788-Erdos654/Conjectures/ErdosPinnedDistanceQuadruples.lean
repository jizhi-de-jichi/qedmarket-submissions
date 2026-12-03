import Conjectures.ErdosPinnedDistances

/-! Counting the ordered quadruples in the first section of the pinned-distance proofs. -/

namespace ErdosPinnedDistances
open Finset
open scoped BigOperators
noncomputable section
open Classical

/-- Three distinct bases listing the entire radius class about the pin. -/
def GoodTriple (P : Finset Plane) (x a b c : Plane) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ fiber P x (dist x a) = {a,b,c}

theorem GoodTriple.swap_first {P : Finset Plane} {x a b c : Plane}
    (h : GoodTriple P x a b c) : GoodTriple P x b a c := by
  obtain ⟨hab,hac,hbc,hF⟩ := h
  have hb : b ∈ fiber P x (dist x a) := hF ▸ by simp
  have hd : dist x b = dist x a := (mem_filter.mp hb).2
  exact ⟨hab.symm, hbc, hac, by rw [hd,hF,insert_comm]⟩

theorem GoodTriple.swap_last {P : Finset Plane} {x a b c : Plane}
    (h : GoodTriple P x a b c) : GoodTriple P x a c b := by
  exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.trans (by rw [pair_comm])⟩

theorem GoodTriple.equal_distances {P : Finset Plane} {x a b c : Plane}
    (h : GoodTriple P x a b c) : dist x a = dist x b ∧ dist x a = dist x c := by
  have hb : b ∈ fiber P x (dist x a) := h.2.2.2 ▸ by simp
  have hc : c ∈ fiber P x (dist x a) := h.2.2.2 ▸ by simp
  exact ⟨(mem_filter.mp hb).2.symm, (mem_filter.mp hc).2.symm⟩

/-- Number of choices for the last base when the pin and the first two bases are fixed. -/
def completions (P : Finset Plane) (x a b : Plane) : ℕ :=
  (P.filter (GoodTriple P x a b)).card

theorem completions_eq (P : Finset Plane) (x a b : Plane) :
    completions P x a b =
      if (fiber P x (dist x a)).card = 3 ∧ a ∈ P.erase x ∧
        b ∈ (fiber P x (dist x a)).erase a then 1 else 0 := by
  let F := fiber P x (dist x a)
  have hmem (c : Plane) (hc : GoodTriple P x a b c) :
      a ∈ F ∧ b ∈ F ∧ c ∈ F := by
    change a ∈ fiber P x (dist x a) ∧ _ ∧ _
    dsimp [F]
    rw [hc.2.2.2]
    simp
  split
  · rename_i H
    obtain ⟨hcard, ha, hb⟩ := H
    have haF : a ∈ F := mem_filter.mpr ⟨ha, rfl⟩
    have he : ((F.erase a).erase b).card = 1 := by
      rw [card_erase_of_mem hb, card_erase_of_mem haF, show F.card = 3 from hcard]
    obtain ⟨c, hc⟩ := card_eq_one.mp he
    have hcm : c ∈ (F.erase a).erase b := hc ▸ mem_singleton_self _
    obtain ⟨hcb,hca,hcF⟩ := (by simpa only [mem_erase] using hcm : c ≠ b ∧ c ≠ a ∧ c ∈ F)
    have hF : F = {a,b,c} := by
      calc
        F = insert a (F.erase a) := (insert_erase haF).symm
        _ = insert a (insert b ((F.erase a).erase b)) := by rw [insert_erase hb]
        _ = _ := by rw [hc]
    apply card_eq_one.mpr
    refine ⟨c, ?_⟩
    ext d
    constructor
    · intro hd
      have hg := (mem_filter.mp hd).2
      have hdF := (hmem d hg).2.2
      have hd' : d ∈ (F.erase a).erase b := mem_erase.mpr ⟨hg.2.2.1.symm,
        mem_erase.mpr ⟨hg.2.1.symm, hdF⟩⟩
      rwa [hc] at hd'
    · intro hd
      obtain rfl := mem_singleton.mp hd
      exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hcF).1,
        (mem_erase.mp hb).1.symm, hca.symm, hcb.symm, hF⟩
  · rename_i H
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro c hc
    have hg := (mem_filter.mp hc).2
    obtain ⟨ha,hb,_⟩ := hmem c hg
    apply H
    refine ⟨?_, (mem_filter.mp ha).1, mem_erase.mpr ⟨hg.1.symm, hb⟩⟩
    rw [hg.2.2.2]
    simp [hg.1, hg.2.1, hg.2.2.1]

theorem pin_base_multiplicity (P : Finset Plane) (x a : Plane) :
    ∑ b ∈ P, completions P x a b =
      if a ∈ P.erase x ∧ (fiber P x (dist x a)).card = 3 then 2 else 0 := by
  let F := fiber P x (dist x a)
  simp_rw [completions_eq]
  split
  · rename_i H
    simp only [H.1, H.2, true_and, sum_boole]
    have hsub : F.erase a ⊆ P := fun b hb =>
      mem_of_mem_erase (mem_filter.mp (mem_of_mem_erase hb : b ∈ F)).1
    have hf : P.filter (fun b => b ∈ F.erase a) = F.erase a := by
      ext b; simp only [mem_filter]; exact and_iff_right_of_imp (fun hb => hsub hb)
    change (P.filter (fun b => b ∈ F.erase a)).card = 2
    rw [hf, card_erase_of_mem (show a ∈ F from mem_filter.mpr ⟨H.1, rfl⟩), H.2]
  · rename_i H
    apply sum_eq_zero
    intro b _
    rw [ite_eq_right]
    tauto

/-- For two fixed ordered bases there is at most one quadruple per equidistant pin. -/
theorem base_base_multiplicity {P : Finset Plane} (h : NoThreeCollinear P) (a b : Plane) :
    ∑ x ∈ P, completions P x a b ≤ 2 := by
  by_cases hab : a = b
  · subst b; simp [completions_eq]
  calc
    _ ≤ ∑ x ∈ P, (if dist x a = dist x b then 1 else 0 : ℕ) := by
      apply sum_le_sum
      intro x _
      rw [completions_eq]
      split
      · rename_i H
        rw [ite_eq_left (mem_filter.mp (mem_of_mem_erase H.2.2)).2.symm]
      · exact Nat.zero_le _
    _ ≤ 2 := by simpa only [sum_boole, Nat.cast_id] using bisector_card_le_two h hab

def quadrupleCount (P : Finset Plane) : ℝ :=
  ∑ x ∈ P, ∑ a ∈ P, ∑ b ∈ P, (completions P x a b : ℝ)

theorem quadrupleCount_eq (P : Finset Plane) :
    quadrupleCount P = 2 * (pairMass P - exceptionalPairs P) := by
  unfold quadrupleCount exceptionalPairs
  have hc (x a : Plane) : ∑ b ∈ P, (completions P x a b : ℝ) =
      ((if a ∈ P.erase x ∧ (fiber P x (dist x a)).card = 3 then 2 else 0 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, pin_base_multiplicity]
  simp_rw [hc]
  have perPin (x : Plane) : ∑ a ∈ P, (↑(if a ∈ P.erase x ∧
      (fiber P x (dist x a)).card = 3 then 2 else 0 : ℕ) : ℝ) =
      2 * (((P.erase x).card : ℝ) - ∑ a ∈ P.erase x,
        if (fiber P x (dist x a)).card = 3 then 0 else 1) := by
    rw [← sum_erase P (a := x) (show (↑(if x ∈ P.erase x ∧
      (fiber P x (dist x x)).card = 3 then 2 else 0 : ℕ) : ℝ) = 0 by simp)]
    rw [show ((P.erase x).card : ℝ) = ∑ _a ∈ P.erase x, (1 : ℝ) by simp,
      ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro a ha
    by_cases H : (fiber P x (dist x a)).card = 3 <;> simp [ha,H]
  simp_rw [perPin, ← mul_sum, sum_sub_distrib]
  congr 2
  rw [← fiber_mass]
  simp only [← Nat.cast_sum, sum_fiber_card]

end
end ErdosPinnedDistances
