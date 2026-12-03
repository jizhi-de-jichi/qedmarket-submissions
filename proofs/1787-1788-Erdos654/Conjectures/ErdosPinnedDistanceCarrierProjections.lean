import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Common projection coordinates of two source lines in Appendix B. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

/-- Cauchy–Schwarz on a finite ambient set bounds the overlaps of its source subsets. -/
private theorem overlap_sq_bound {ι α : Type*} (I : Finset ι) (C : Finset α) (N : ι → Finset α)
    (hN : ∀ i ∈ I, N i ⊆ C) :
    (∑ i ∈ I, (N i).card)^2 ≤ C.card * ∑ p ∈ I ×ˢ I, ((N p.1) ∩ (N p.2)).card := by
  let n := fun z => (I.filter (fun i => z ∈ N i)).card
  have rows (i : ι) (hi : i ∈ I) : C.bipartiteAbove (fun j z => z ∈ N j) i = N i := by
    ext z
    rw [mem_bipartiteAbove]
    exact and_iff_right_of_imp (fun h => hN i hi h)
  have rowSum : ∑ i ∈ I, (N i).card = ∑ z ∈ C, n z := by
    calc
      _ = ∑ i ∈ I, (C.bipartiteAbove (fun j z => z ∈ N j) i).card := sum_congr rfl fun i hi => congrArg card (rows i hi).symm
      _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun j z => z ∈ N j)
  let both := fun (p : ι × ι) z => z ∈ N p.1 ∧ z ∈ N p.2
  have rowPair (p) (hp : p ∈ I ×ˢ I) : C.bipartiteAbove both p = N p.1 ∩ N p.2 := by
    ext z
    simp only [mem_bipartiteAbove,both,mem_inter]
    exact and_iff_right_of_imp (fun h => hN _ (mem_product.mp hp).1 h.1)
  have colPair z : (I ×ˢ I).bipartiteBelow both z =
      (I.filter (fun i => z ∈ N i)) ×ˢ (I.filter (fun i => z ∈ N i)) := by
    ext p
    simp only [mem_bipartiteBelow,both,mem_filter,mem_product]
    tauto
  have pairSum : (∑ p ∈ I ×ˢ I, ((N p.1) ∩ (N p.2)).card) = ∑ z ∈ C, (n z)^2 := by
    calc
      _ = ∑ p ∈ I ×ˢ I, (C.bipartiteAbove both p).card := sum_congr rfl fun p hp => congrArg card (rowPair p hp).symm
      _ = ∑ z ∈ C, ((I ×ˢ I).bipartiteBelow both z).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow both
      _ = _ := sum_congr rfl fun z _ => by rw [colPair,card_product,sq]
  rw [rowSum,pairSum]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) C 1 n

/-- The sum of the squares bound on the common coordinates on all targets j. -/
theorem projection_overlap_bound {ι κ α : Type*} (I : Finset ι) (J : Finset κ) (S : κ → Finset α)
    (X : ι → κ → Finset α) (hX : ∀ i ∈ I, ∀ j ∈ J, X i j ⊆ S j) :
    (∑ i ∈ I, ∑ j ∈ J, (X i j).card)^2 ≤
      (∑ j ∈ J, (S j).card) * ∑ p ∈ I ×ˢ I, ∑ j ∈ J, ((X p.1 j) ∩ (X p.2 j)).card := by
  let _ : DecidableEq (Σ _ : κ, α) := Classical.decEq _
  let C := J.sigma S
  let N := fun i => J.sigma (X i)
  have inc (i) (hi : i ∈ I) : N i ⊆ C := fun z hz => by
    obtain ⟨hj,hz⟩ := mem_sigma.mp hz
    exact mem_sigma.mpr ⟨hj,hX i hi z.1 hj hz⟩
  have h := overlap_sq_bound I C N inc
  have inter (i k : ι) : N i ∩ N k = J.sigma (fun j => X i j ∩ X k j) := by
    ext z
    simp [N,and_assoc,and_left_comm]
  have he : (∑ p ∈ I ×ˢ I, (N p.1 ∩ N p.2).card) = ∑ p ∈ I ×ˢ I, ∑ j ∈ J, (X p.1 j ∩ X p.2 j).card := by
    apply sum_congr rfl
    intro p _
    rw [inter,card_sigma]
  calc
    _ ≤ C.card * ∑ p ∈ I ×ˢ I, (N p.1 ∩ N p.2).card := by simpa only [card_sigma,N] using h
    _ = _ := by rw [he]; simp [C,card_sigma]


/-- Quantitative projection pigeonhole. A set of at most a 1/(4k²) fraction of
forbidden ordered pairs can exclude all parallel sources. Among the remaining pairs,
one has at least |J|/(4k²) targets with at least T/(4k²) shared coordinates. -/
theorem exists_common_projection_targets {ι κ α : Type*} {I : Finset ι} {J : Finset κ}
    (hi : I.Nonempty) (hj : J.Nonempty) (S : κ → Finset α) (X : ι → κ → Finset α)
    (hX : ∀ i ∈ I, ∀ j ∈ J, X i j ⊆ S j) {T k : ℝ} (hT : 0 < T) (hk : 1 ≤ k)
    (hcap : ∀ j ∈ J, ((S j).card : ℝ) ≤ T)
    (dense : T*I.card*J.card ≤ k * ∑ i ∈ I, ∑ j ∈ J, ((X i j).card : ℝ))
    (F : Finset (ι × ι)) (few : 4*k^2*F.card ≤ (I.card : ℝ)^2) :
    ∃ u ∈ I ×ˢ I, u ∉ F ∧ (J.card : ℝ) ≤ 4*k^2*((J.filter (fun j =>
      T ≤ 4*k^2 * ((X u.1 j ∩ X u.2 j).card : ℝ))).card : ℝ) := by
  let c := 4*k^2
  let pairs := I ×ˢ I
  let n := fun (u : ι × ι) j => ((X u.1 j ∩ X u.2 j).card : ℝ)
  let m := ∑ i ∈ I, ∑ j ∈ J, ((X i j).card : ℝ)
  let g := fun u => J.filter (fun j => T ≤ c*n u j)
  let v := fun u => ∑ j ∈ J, n u j
  let V := ∑ u ∈ pairs, v u
  have hp : 0 < (I.card : ℝ) := by exact_mod_cast hi.card_pos
  have hq : 0 < (J.card : ℝ) := by exact_mod_cast hj.card_pos
  have hc : 0 < c := by dsimp [c]; positivity
  have hV : 0 ≤ V := by dsimp [V,v,n]; positivity
  have htotal : (∑ j ∈ J, ((S j).card : ℝ)) ≤ (J.card : ℝ)*T := by
    simpa using sum_le_sum hcap
  have hcs : m^2 ≤ (∑ j ∈ J, ((S j).card : ℝ))*V := by
    dsimp [m,V,v,pairs,n]
    exact_mod_cast projection_overlap_bound I J S X hX
  have hlower : T*(I.card : ℝ)^2*J.card ≤ k^2*V := by
    apply (mul_le_mul_iff_left₀ (mul_pos hT hq)).mp
    change T*I.card*J.card ≤ k*m at dense
    have hs := pow_le_pow_left₀ (show (0:ℝ) ≤ T*I.card*J.card by positivity) dense 2
    have hh := hcs.trans (mul_le_mul_of_nonneg_right htotal hV)
    nlinarith only [hs,mul_le_mul_of_nonneg_left hh (sq_nonneg k)]
  have hmax (u : ι × ι) (hu : u ∈ pairs) (j) (h : j ∈ J) : n u j ≤ T := by
    have hinc := (inter_subset_left : X u.1 j ∩ X u.2 j ⊆ X u.1 j).trans (hX _ (mem_product.mp hu).1 _ h)
    exact (Nat.cast_le.mpr (card_le_card hinc)).trans (hcap j h)
  by_contra! none
  have row (u) (hu : u ∈ pairs) (hF : u ∉ F) : c*v u ≤ 2*J.card*T := by
    have pt (j) (hj' : j ∈ J) : c*n u j ≤ T + (if j ∈ g u then c*T else 0) := by
      by_cases hg : j ∈ g u
      · rw [ite_eq_left hg]
        linarith [mul_le_mul_of_nonneg_left (hmax u hu j hj') hc.le]
      · rw [ite_eq_right hg,add_zero]
        exact le_of_lt (lt_of_not_ge (fun ht => hg (mem_filter.mpr ⟨hj',ht⟩)))
    have h := sum_le_sum pt
    have hg : J.filter (fun j => j ∈ g u) = g u := by ext j; simp [g]
    rw [← mul_sum,sum_add_distrib,← sum_filter,hg] at h
    have hn : c*((g u).card : ℝ) < J.card := none u hu hF
    dsimp [v]
    simp only [sum_const,nsmul_eq_mul] at h
    nlinarith only [h,mul_le_mul_of_nonneg_right hn.le hT.le]
  have per (u) (hu : u ∈ pairs) :
      c*v u ≤ 2*J.card*T + (if u ∈ F then c*J.card*T else 0) := by
    by_cases hf : u ∈ F
    · rw [ite_eq_left hf]
      have h : v u ≤ J.card*T := by simpa [v] using sum_le_sum (hmax u hu)
      nlinarith only [mul_le_mul_of_nonneg_left h hc.le,mul_nonneg hq.le hT.le]
    · simpa [hf] using row u hu hf
  have h := sum_le_sum per
  rw [← mul_sum,sum_add_distrib] at h
  have cardPairs : (pairs.card : ℝ) = (I.card : ℝ)^2 := by simp [pairs,sq]
  have FF : pairs.filter (fun u => u ∈ F) ⊆ F := fun u hu => (mem_filter.mp hu).2
  have hF : ((pairs.filter (fun u => u ∈ F)).card : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast card_le_card FF
  rw [← sum_filter] at h
  simp only [sum_const,nsmul_eq_mul,cardPairs] at h
  change c*V ≤ _ at h
  change c*F.card ≤ (I.card : ℝ)^2 at few
  have pos : 0 < T*(I.card : ℝ)^2*J.card := by positivity
  have hfk := mul_le_mul_of_nonneg_right hF (show 0 ≤ c*J.card*T by positivity)
  have hadd := mul_le_mul_of_nonneg_right few (show 0 ≤ (J.card : ℝ)*T by positivity)
  dsimp [c] at h hfk hadd
  nlinarith only [h,hfk,hadd,hlower,pos]

end
end ErdosPinnedDistances
