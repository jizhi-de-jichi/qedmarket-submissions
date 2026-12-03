import Conjectures.ErdosPinnedDistanceIncidenceIntersections
import Mathlib.Data.Nat.Choose.Bounds

/-! Grid cells for the Cartesian incidence estimate in Appendix A. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section

abbrev MixedCurve := (ℝ × ℝ) × (ℝ × ℝ)

def MixedCurve.Valid (c : MixedCurve) : Prop :=
  0 < c.1.2 ∧ 0 < c.2.2 ∧ c.1 ≠ c.2

def MixedCurve.atParameter (c : MixedCurve) (t : ℝ) : ℝ × ℝ :=
  (mixedPin c.1.1 c.1.2 t, mixedPin c.2.1 c.2.2 t)

def MixedCurve.Contains (c : MixedCurve) (z : ℝ × ℝ) : Prop :=
  ∃ t, t ≠ c.1.1 ∧ t ≠ c.2.1 ∧ c.atParameter t = z

/-- Any finite subset of the intersection of two distinct curves has at most eight points. -/
theorem MixedCurve.common_points_le_eight {c d : MixedCurve} (hc : c.Valid) (hd : d.Valid)
    (hne : c ≠ d) {Z : Finset (ℝ × ℝ)}
    (hZ : ∀ z ∈ Z, c.Contains z ∧ d.Contains z) : Z.card ≤ 8 := by
  classical
  let witness (z : ℝ × ℝ) := if hz : z ∈ Z then Classical.choose (hZ z hz).1 else 0
  have hw (z) (hz : z ∈ Z) : witness z ≠ c.1.1 ∧ witness z ≠ c.2.1 ∧ c.atParameter (witness z) = z := by
    simpa [witness,hz] using Classical.choose_spec (hZ z hz).1
  have hinj : Set.InjOn witness (Z : Set (ℝ × ℝ)) := by
    intro z hz w hW he
    exact ((hw z hz).2.2).symm.trans ((congrArg c.atParameter he).trans (hw w hW).2.2)
  rw [← card_image_iff.mpr hinj]
  apply mixedPin_common_parameters_le_eight hc.1 hc.2.1 hd.1 hd.2.1 hc.2.2 hne
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  obtain ⟨r,hr,hs,he⟩ := (hZ z hz).2
  have hh := (hw z hz).2.2.trans he.symm
  exact ⟨(hw z hz).1,(hw z hz).2.1,r,hr,hs,congrArg Prod.fst hh,congrArg Prod.snd hh⟩

/-- Count incidences in one grid cell. A curve through at least nine points owns a
nine-point subset which cannot occur on any other curve. -/
theorem mixedCurve_cell_bound (F : Finset MixedCurve) (hF : ∀ c ∈ F, c.Valid)
    (C : Finset (ℝ × ℝ)) [DecidableRel MixedCurve.Contains] :
    ∑ c ∈ F, (C.filter c.Contains).card ≤
      8 * (F.filter (fun c => (C.filter c.Contains).Nonempty)).card + C.card^10 := by
  classical
  let B (c : MixedCurve) := C.filter c.Contains
  let Rich := F.filter fun c => 9 ≤ (B c).card
  have hExists (c) (hc : c ∈ Rich) : ∃ T ⊆ B c, T.card = 9 :=
    exists_subset_card_eq (mem_filter.mp hc).2
  let chosen (c) := if hc : c ∈ Rich then Classical.choose (hExists c hc) else ∅
  have hch (c) (hc : c ∈ Rich) : chosen c ⊆ B c ∧ (chosen c).card = 9 := by
    simpa [chosen,hc] using Classical.choose_spec (hExists c hc)
  have hRich : Rich.card ≤ C.card^9 := by
    calc
      _ ≤ (C.powersetCard 9).card := by
        apply card_le_card_of_injOn chosen
        · intro c hc
          exact mem_powersetCard.mpr ⟨(hch c hc).1.trans (filter_subset ..),(hch c hc).2⟩
        · intro c hc d hd hcd
          by_contra hne
          have h8 := MixedCurve.common_points_le_eight (hF c (mem_filter.mp hc).1)
            (hF d (mem_filter.mp hd).1) hne (Z := chosen c) (by
              intro z hz
              exact ⟨(mem_filter.mp ((hch c hc).1 hz)).2,
                (mem_filter.mp ((hch d hd).1 (hcd ▸ hz))).2⟩)
          rw [(hch c hc).2] at h8
          omega
      _ ≤ _ := by rw [card_powersetCard]; exact Nat.choose_le_pow ..
  have per (c : MixedCurve) : (B c).card ≤
      (if (B c).Nonempty then 8 else 0) + (if 9 ≤ (B c).card then C.card else 0) := by
    have hb := card_le_card (filter_subset c.Contains C)
    by_cases hr : 9 ≤ (B c).card
    · simp only [hr,ite_true]; unfold B; omega
    · by_cases ha : (B c).Nonempty
      · simp [ha,hr]; omega
      · simp [not_nonempty_iff_eq_empty.mp ha]
  calc
    _ ≤ ∑ c ∈ F, ((if (B c).Nonempty then 8 else 0) + (if 9 ≤ (B c).card then C.card else 0)) :=
      sum_le_sum fun c _ => per c
    _ = 8*(F.filter (fun c => (B c).Nonempty)).card + C.card*Rich.card := by
      rw [sum_add_distrib]; simp [Rich,sum_ite,mul_comm]
    _ ≤ _ := by
      have := Nat.mul_le_mul_left C.card hRich
      rw [show C.card^10 = C.card*C.card^9 by ring]
      exact Nat.add_le_add_left this _

end
end ErdosPinnedDistances
