import Conjectures.ErdosPinnedDistanceHullActive

/-! A linear bound for the actual clipped farthest-site pieces on the ambient pins. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset Set
noncomputable section
open Classical

def activeIds (P S : Finset Plane) (u : Plane) (K : ℝ) (lo : Bool) :=
  (edgeIds S u lo).filter fun i => (active P S u K lo i).Nonempty

theorem active_multiplicity {P S : Finset Plane} {u : Plane} {K x : ℝ} {lo : Bool}
    (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K) (hu : u ∈ S) (hc : NoFourCocircular S)
    (hy : Set.InjOn (fun p : Plane => p 1) (S : Set Plane)) :
    ((activeIds P S u K lo).filter (x ∈ active P S u K lo ·)).card ≤ 4 := by
  let H := (activeIds P S u K lo).filter (x ∈ active P S u K lo ·)
  by_cases h : H.Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨hm,hx⟩ := mem_filter.mp hi
    obtain ⟨y,_,he⟩ := active_contact hframe hu hy (mem_filter.mp hm).1 hx
    let R := S.filter fun z => dist y z = dist y u
    have hs : H ⊆ insert none (R.image some) := by
      intro j hJ
      cases j with
      | none => exact mem_insert_self ..
      | some z =>
        obtain ⟨hm,hx⟩ := mem_filter.mp hJ
        have hz := (mem_filter.mp hm).1
        exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr
          ⟨mem_of_mem_erase (some_edge.mp hz).1,(he z hz hx).symm⟩))
    have hcard := (Finset.card_le_card hs).trans (card_insert_le ..)
    have hr : R.card ≤ 3 := hc y _
    have hi : (R.image some).card ≤ R.card := card_image_le
    exact hcard.trans (by omega)
  · change H.card ≤ 4
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

def rivals (S : Finset Plane) (u : Plane) := S.filter fun z => (u,z) ∈ coFarthestPairs S

theorem activeIds_card {P S : Finset Plane} {u : Plane} {K : ℝ} {lo : Bool}
    (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K) (hu : u ∈ S)
    (hy : Set.InjOn (fun p : Plane => p 1) (S : Set Plane)) :
    (activeIds P S u K lo).card ≤ (rivals S u).card+1 := by
  have hs : activeIds P S u K lo ⊆ insert none ((rivals S u).image some) := by
    intro i hi
    cases i with
    | none => exact mem_insert_self ..
    | some z =>
      obtain ⟨hz,x,hx⟩ := mem_filter.mp hi
      obtain ⟨y,hyF,ht⟩ := active_contact hframe hu hy hz hx
      obtain ⟨hz',hzS⟩ := mem_erase.mp (some_edge.mp hz).1
      have he := ht z hz hx
      have hp : (u,z) ∈ coFarthestPairs S := mem_filter.mpr
        ⟨mem_product.mpr ⟨hu,hzS⟩,hz'.symm,y,hyF,fun d hd => (hyF d hd).trans_eq he⟩
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hzS,hp⟩))
  exact (Finset.card_le_card hs).trans ((card_insert_le ..).trans (by
    exact Nat.add_le_add_right card_image_le 1))

private theorem matched {P S : Finset Plane} {u : Plane} {i j : Option Plane} {K : ℝ}
    (hS : S ⊆ P) (hu : u ∈ S) (hi : i ∈ edgeIds S u true) (hj : j ∈ edgeIds S u false)
    (hy : Set.InjOn (fun p : Plane => p 1) (S : Set Plane)) {p : Plane}
    (hp : p ∈ (realize P S K u (i,j)).pins) :
    u ∈ hullVertices S ∧ p 0 ∈ active P S u K true i ∧ p 0 ∈ active P S u K false j := by
  obtain ⟨hpP,hl₀,hu₀,_,_,hbound⟩ := mem_filter.mp hp
  have hd := mem_pieces_of hu hi hj ⟨p,hp⟩
  have hh : p ∈ farthestCell S u := by
    intro z hz
    by_contra! hbeat
    exact Finset.disjoint_left.mp (piece_disjoint hy hd) hz (mem_filter.mpr ⟨hS hz,p,hp,hbeat⟩)
  have hx : p 0 ∈ abscissas P S u := mem_image.mpr ⟨p,mem_filter.mpr ⟨hpP,hh⟩,rfl⟩
  refine ⟨farthest_mem_hullVertices hu hh,mem_filter.mpr ⟨hx,?_⟩,mem_filter.mpr ⟨hx,?_⟩⟩
  · intro t ht
    cases t with
    | none => simpa [score,edgeHeight,AffineHeight.eval] using hl₀
    | some z =>
      obtain ⟨hz,hl⟩ := some_edge.mp ht
      simpa [score,edgeHeight,hl] using hbound z hz
  · intro t ht
    cases t with
    | none => rw [score_upper,score_upper,neg_le_neg_iff]; simpa [edgeHeight,AffineHeight.eval] using hu₀
    | some z =>
      obtain ⟨hz,hl⟩ := some_edge.mp ht
      simpa [score_upper,edgeHeight,hl] using hbound z hz

/-- Every regular sample with a generic frame has at most 152 vertical pieces per hull vertex. -/
theorem piecesOf_card {P S : Finset Plane} {K : ℝ} (hS : S ⊆ P)
    (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K) (hs : NoThreeCollinear S)
    (hc : NoFourCocircular S) (hn : 3 ≤ S.card)
    (hx : Set.InjOn (fun p : Plane => p 0) (S : Set Plane))
    (hy : Set.InjOn (fun p : Plane => p 1) (S : Set Plane)) :
    (piecesOf P K S).card ≤ 152 * (hullVertices S).card := by
  let I (u : Plane) (b : Bool) := activeIds P S u K b
  let A (u : Plane) (b : Bool) := active P S u K b
  let Q (u : Plane) := ((I u true) ×ˢ (I u false)).filter
    (fun ij => ((A u true ij.1) ∩ (A u false ij.2)).Nonempty)
  let H := hullVertices S
  have hsub : piecesOf P K S ⊆ H.biUnion (fun u => (Q u).image (realize P S K u)) := by
    intro d hd
    obtain ⟨hne,u,hu,i,hi,j,hj,he⟩ := piece_data hd
    subst d
    obtain ⟨p,hp⟩ := hne
    obtain ⟨huH,h₁,h₂⟩ := matched hS hu hi hj hy hp
    refine mem_biUnion.mpr ⟨u,huH,mem_image.mpr ⟨(i,j),?_,rfl⟩⟩
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨hi,⟨_,h₁⟩⟩,mem_filter.mpr ⟨hj,⟨_,h₂⟩⟩⟩,_,mem_inter.mpr ⟨h₁,h₂⟩⟩
  have qcount (u : Plane) (hu : u ∈ H) : (Q u).card ≤ 8*((rivals S u).card+1) := by
    have huS := (mem_filter.mp hu).1
    have ho := interval_overlay (abscissas P S u) (I u true) (I u false) (A u true) (A u false)
      4 (fun i _ => active_interval ..) (fun i _ => active_interval ..)
      (fun x _ => active_multiplicity hframe huS hc hy) (fun x _ => active_multiplicity hframe huS hc hy)
    have h₁ := activeIds_card (lo := true) hframe huS hy
    have h₂ := activeIds_card (lo := false) hframe huS hy
    exact ho.trans (by dsimp [I]; omega)
  have rc : ∑ u ∈ H, (rivals S u).card ≤ (coFarthestPairs S).card := by
    have hr (u : Plane) : (rivals S u).card ≤ ((coFarthestPairs S).filter (fun q => q.1 = u)).card :=
      card_le_card_of_injOn (fun z => (u,z))
        (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).2,rfl⟩)
        (fun _ _ _ _ he => congrArg Prod.snd he)
    refine (sum_le_sum fun u _ => hr u).trans ?_
    apply le_of_eq
    symm
    exact card_eq_sum_card_fiberwise (fun q hq => by
      obtain ⟨hm,_,o,ho,_⟩ := mem_filter.mp hq
      exact farthest_mem_hullVertices (mem_product.mp hm).1 ho)
  have cc := coFarthestPairs_card S hs hc hn hx
  calc
    _ ≤ _ := (Finset.card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ u ∈ H, 8*((rivals S u).card+1) :=
      sum_le_sum fun u hu => card_image_le.trans (qcount u hu)
    _ ≤ _ := by rw [← mul_sum,sum_add_distrib]; simp; dsimp [H] at *; omega

end
end HullSampling
end ErdosPinnedDistances
