import Conjectures.ErdosPinnedDistanceCarrierGroups

/-! Dyadic blocks of actual positive-density comparable carrier pairs. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

def carrierGroup {ι : Type*} (I : Finset ι) (size : ι → ℕ) (g : ℕ) :=
  I.filter (fun i => Nat.log 2 (size i)=g)

set_option maxHeartbeats 600000 in
/-- Dense comparable carrier pairs supply two nearby dyadic groups, each containing
a fixed fraction of the entire assigned site mass, with a fixed fraction of all pairs
between them. Weights may already discard unmatched incidents. -/
theorem dense_comparable_block {ι : Type*} (I : Finset ι) (size : ι → ℕ) (w : ι → ι → ℝ)
    {N δ u : ℝ} (hN : 0 < N) (hδ : 0 < δ) (hu : 0 < u) {A d : ℕ} (hA : A ≤ 2^d)
    (cutoff : 8*(2*(d : ℝ)+1)*u ≤ δ) (mass : ∑ i ∈ I, (size i : ℝ) ≤ N)
    (bound : ∀ i ∈ I, ∀ j ∈ I, w i j ≤ (size i : ℝ)*size j)
    (support : ∀ i ∈ I, ∀ j ∈ I, ¬(size i ≤ A*size j ∧ size j ≤ A*size i) → w i j=0)
    (dense : δ*N^2 ≤ ∑ i ∈ I, ∑ j ∈ I, w i j) :
    ∃ g h : ℕ, g ≤ h+d ∧ h ≤ g+d ∧
      u*N ≤ ∑ i ∈ carrierGroup I size g, (size i : ℝ) ∧
      u*N ≤ ∑ j ∈ carrierGroup I size h, (size j : ℝ) ∧
      δ*u^2/2*N^2 ≤ ∑ i ∈ carrierGroup I size g, ∑ j ∈ carrierGroup I size h, w i j := by
  let bin := fun i => Nat.log 2 (size i)
  let K := I.image bin
  let G := carrierGroup I size
  let m := fun g => ∑ i ∈ G g, (size i : ℝ)
  let H := fun g h => ∑ i ∈ G g, ∑ j ∈ G h, w i j
  let near := fun g h => g ≤ h+d ∧ h ≤ g+d
  have groupSum (f : ι → ℝ) : ∑ g ∈ K, ∑ i ∈ G g, f i = ∑ i ∈ I, f i :=
    sum_fiberwise_of_maps_to (g := bin) (t := K) (fun i hi => mem_image_of_mem bin hi) f
  have total : (∑ g ∈ K, ∑ h ∈ K, H g h) = ∑ i ∈ I, ∑ j ∈ I, w i j := by
    have row g : (∑ h ∈ K, H g h) = ∑ i ∈ G g, ∑ j ∈ I, w i j := by
      dsimp only [H]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => groupSum (w i)
    simp_rw [row]
    exact groupSum _
  have hm : (∑ g ∈ K, m g / N) ≤ 1 := by
    rw [← sum_div,div_le_one hN]
    exact (groupSum _).trans_le mass
  have hmpos (g) (_ : g ∈ K) : 0 ≤ m g / N := div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) hN.le
  have hbound (g) (_ : g ∈ K) (h) (_ : h ∈ K) : H g h / N^2 ≤ m g/N*(m h/N) := by
    have hab : H g h ≤ m g*m h := by
      dsimp only [H,m]
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      rw [mul_sum]
      exact sum_le_sum fun j hj => bound i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    rw [div_mul_div_comm,← sq]
    exact div_le_div_of_nonneg_right hab (sq_nonneg N)
  have hsupp (g) (_ : g ∈ K) (h) (_ : h ∈ K) (nf : ¬near g h) : H g h/N^2=0 := by
    apply div_eq_zero_iff.mpr (Or.inl ?_)
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    obtain ⟨hi,eg⟩ := mem_filter.mp hi
    obtain ⟨hj,eh⟩ := mem_filter.mp hj
    apply support _ hi _ hj
    rintro ⟨h₁,h₂⟩
    apply nf
    rw [← eg,← eh]
    exact ⟨comparable_dyadic_indices hA h₁,comparable_dyadic_indices hA h₂⟩
  have hdense : δ ≤ ∑ g ∈ K, ∑ h ∈ K, H g h/N^2 := by
    simp only [← sum_div,total]
    exact (le_div_iff₀ (sq_pos_of_pos hN)).mpr dense
  have rows (g) (_ : g ∈ K) : (K.filter (near g)).card ≤ 2*d+1 := neighboring_dyadic_count K g d
  have cols (h) (_ : h ∈ K) : (K.filter (fun g => near g h)).card ≤ 2*d+1 := by
    simpa only [near,and_comm] using neighboring_dyadic_count K h d
  obtain ⟨g,_,h,_,ne,mg,mh,gh⟩ := heavy_neighboring_carrier_groups K K near
    (fun g hg => by convert rows g hg using 1; congr 1; ext; simp)
    (fun h hh => by convert cols h hh using 1; congr 1; ext; simp)
    (fun g => m g/N) (fun g => m g/N) (fun g h => H g h/N^2) hδ hu (by exact_mod_cast cutoff)
    hmpos hmpos hm hm hbound hsupp hdense
  exact ⟨g,h,ne.1,ne.2,(le_div_iff₀ hN).mp mg,(le_div_iff₀ hN).mp mh,
    (le_div_iff₀ (sq_pos_of_pos hN)).mp gh⟩

end
end ErdosPinnedDistances
