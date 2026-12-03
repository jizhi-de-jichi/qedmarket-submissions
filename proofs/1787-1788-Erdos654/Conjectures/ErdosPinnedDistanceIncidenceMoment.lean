import Conjectures.ErdosPinnedDistanceIncidenceBlocks
import Mathlib.Algebra.Order.Chebyshev

/-! The second moment converts the Cartesian curve estimate into an estimate for
mixed incidences on a line, in axis coordinates. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section

/-- Functions in the family whose value is an axis site at the given parameter. -/
def activePins (A : Finset ℝ) (F : Finset (ℝ × ℝ)) (t : ℝ) :=
  F.filter fun u => t ≠ u.1 ∧ mixedPin u.1 u.2 t ∈ A

private def mixedParameters (A : Finset ℝ) (c : MixedCurve) :=
  A.filter fun t => t ≠ c.1.1 ∧ t ≠ c.2.1 ∧ c.atParameter t ∈ A ×ˢ A

private theorem parameter_card (c : MixedCurve) (hc : c.Valid) (A : Finset ℝ)
    [DecidablePred c.Contains] :
    (mixedParameters A c).card ≤ 2*((A ×ˢ A).filter c.Contains).card := by
  classical
  let Z := (A ×ˢ A).filter c.Contains
  let f (t : ℝ) := (decide (t < c.1.1), c.atParameter t)
  have hh : (mixedParameters A c).card ≤ ((univ : Finset Bool) ×ˢ Z).card := by
    apply card_le_card_of_injOn f
    · intro t ht
      obtain ⟨_,ht₁,ht₂,htA⟩ := mem_filter.mp ht
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨htA,t,ht₁,ht₂,rfl⟩⟩
    · intro r hr t ht he
      have hrt : decide (r<c.1.1) = decide (t<c.1.1) := congrArg Prod.fst he
      have hx : mixedPin c.1.1 c.1.2 r = mixedPin c.1.1 c.1.2 t :=
        congrArg (fun z : Bool × (ℝ × ℝ) => z.2.1) he
      have step {a b : ℝ} (hab : a < b) (ha : a ≠ c.1.1)
          (hs : decide (a<c.1.1) = decide (b<c.1.1)) :
          mixedPin c.1.1 c.1.2 a < mixedPin c.1.1 c.1.2 b := by
        apply mixedPin_strictMono_on_branch hc.1 hab
        by_cases hside : a<c.1.1
        · left; simpa [hside] using hs.symm
        · exact Or.inr (lt_of_le_of_ne (le_of_not_gt hside) ha.symm)
      rcases lt_trichotomy r t with h | h | h
      · exact False.elim ((step h (mem_filter.mp hr).2.1 hrt).ne hx)
      · exact h
      · exact False.elim ((step h (mem_filter.mp ht).2.1 hrt.symm).ne hx.symm)
  simpa [Z] using hh

/-- A finite form of Appendix A's mixed-incidence estimate. Here `A` contains axis
coordinates, and each member of `F` consists of a pole and a positive squared height. -/
theorem mixedPin_second_moment (A : Finset ℝ) (F : Finset (ℝ × ℝ))
    (hF : ∀ f ∈ F, 0 < f.2) {b : ℕ} (hb : 0 < b) :
    (∑ t ∈ A, (activePins A F t).card)^2 ≤
      A.card*(A.card*F.card + 2*(64*F.card^2*(A.card/b+1) + (A.card/b+1)^2*b^20)) := by
  classical
  let K : Finset MixedCurve := F.offDiag
  have valid (c) (hc : c ∈ K) : c.Valid :=
    ⟨hF _ (mem_offDiag.mp hc).1,hF _ (mem_offDiag.mp hc).2.1,(mem_offDiag.mp hc).2.2⟩
  have H (t : ℝ) : (activePins A F t).offDiag = K.filter (fun c => t ≠ c.1.1 ∧ t ≠ c.2.1 ∧ c.atParameter t ∈ A ×ˢ A) := by
    ext c; simp [activePins,K,mem_offDiag,MixedCurve.atParameter,and_assoc,and_left_comm,and_comm]
  have HD : ∑ t ∈ A, (activePins A F t).offDiag.card = ∑ c ∈ K, (mixedParameters A c).card := by
    simp_rw [H]; simp only [card_filter,mixedParameters]; rw [sum_comm]
  have hK : K.card ≤ F.card^2 := by simp [K,offDiag_card,pow_two]
  let bound := 64*F.card^2*(A.card/b+1) + (A.card/b+1)^2*b^20
  have hB : ∑ c ∈ K, ((A ×ˢ A).filter c.Contains).card ≤ bound := by
    exact (mixedCurve_grid_bound K valid A hb).trans (by change 64*K.card*(A.card/b+1) + _ ≤ 64*F.card^2*(A.card/b+1) + _; gcongr)
  have hSum : ∑ t ∈ A, (activePins A F t).card^2 ≤ A.card*F.card + 2*bound := by
    have h₁ (t : ℝ) : (activePins A F t).card^2 = (activePins A F t).card + (activePins A F t).offDiag.card := by
      rw [offDiag_card,pow_two]; have := Nat.le_mul_self (activePins A F t).card; omega
    simp_rw [h₁]; rw [sum_add_distrib,HD]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _t ∈ A, F.card := sum_le_sum fun t _ => card_le_card (filter_subset ..)
        _ = _ := by simp
    · calc
        _ ≤ ∑ c ∈ K, 2*((A ×ˢ A).filter c.Contains).card := sum_le_sum fun c hc => parameter_card c (valid c hc) A
        _ = _ := (mul_sum ..).symm
        _ ≤ _ := Nat.mul_le_mul_left 2 hB
  exact (sq_sum_le_card_mul_sum_sq (s := A) (f := fun t => (activePins A F t).card)).trans
    (Nat.mul_le_mul_left A.card hSum)

/-- For any width `b` with `b^19 ≤ n`, the square of the incidence count gains a
factor `b` over the trivial fourth-power estimate. -/
theorem mixedPin_power_saving (A : Finset ℝ) (F : Finset (ℝ × ℝ))
    (hF : ∀ f ∈ F, 0 < f.2) {n b : ℕ} (hA : A.card ≤ n) (hFn : F.card ≤ n)
    (hb : 0 < b) (hn : b^19 ≤ n) :
    b*(∑ t ∈ A, (activePins A F t).card)^2 ≤ 265*n^4 := by
  let Q := A.card/b+1
  have hbn : b ≤ n := (Nat.le_self_pow (by decide : 19 ≠ 0) b).trans hn
  have hQ : Q*b ≤ 2*n := by
    have h := Nat.div_mul_le_self A.card b
    dsimp [Q]; rw [Nat.add_mul]; omega
  have hFirst : b*A.card^2*F.card ≤ n^4 := by calc
    _ ≤ n*n^2*n := by gcongr
    _ = _ := by ring
  have hSecond : 128*(Q*b)*A.card*F.card^2 ≤ 256*n^4 := by calc
    _ ≤ 128*(2*n)*n*n^2 := by gcongr
    _ = _ := by ring
  have hThird : 2*A.card*(Q*b)^2*b^19 ≤ 8*n^4 := by calc
    _ ≤ 2*n*(2*n)^2*n := by gcongr
    _ = _ := by ring
  calc
    _ ≤ b*(A.card*(A.card*F.card + 2*(64*F.card^2*Q + Q^2*b^20))) :=
      Nat.mul_le_mul_left b (mixedPin_second_moment A F hF hb)
    _ = b*A.card^2*F.card + 128*(Q*b)*A.card*F.card^2 + 2*A.card*(Q*b)^2*b^19 := by ring
    _ ≤ n^4 + 256*n^4 + 8*n^4 := Nat.add_le_add (Nat.add_le_add hFirst hSecond) hThird
    _ = _ := by ring

end
end ErdosPinnedDistances
