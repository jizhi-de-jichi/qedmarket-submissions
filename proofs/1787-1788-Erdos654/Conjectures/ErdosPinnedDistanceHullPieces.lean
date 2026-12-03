import Conjectures.ErdosPinnedDistanceHullSlabs

/-! Clipped farthest-site vertical pieces, their conflict sets, coverage and deletion certificates. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset Set
noncomputable section
open Classical

def bisectorHeight (u z : Plane) : AffineHeight :=
  ⟨-(z 0-u 0)/(z 1-u 1), (z 0^2+z 1^2-u 0^2-u 1^2)/(2*(z 1-u 1))⟩

private theorem sqdist (p z : Plane) :
    dist p z ^ 2 = (p 0-z 0)^2+(p 1-z 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]; simp [Real.dist_eq]

theorem farther_iff {u z p : Plane} (hne : z 1 ≠ u 1) :
    dist p z ≤ dist p u ↔
      if u 1 < z 1 then (bisectorHeight u z).eval (p 0) ≤ p 1
      else p 1 ≤ (bisectorHeight u z).eval (p 0) := by
  rw [← pow_le_pow_iff_left₀ (a := dist p z) dist_nonneg dist_nonneg (by decide : 2 ≠ 0),
      sqdist,sqdist]
  have hn := sub_ne_zero.mpr hne
  have hid : 2*(z 1-u 1)*(bisectorHeight u z).eval (p 0) =
       z 0^2+z 1^2-u 0^2-u 1^2-2*(z 0-u 0)*p 0 := by
    unfold bisectorHeight AffineHeight.eval
    field_simp; ring
  split
  · rename_i h
    conv_rhs => rw [← mul_le_mul_iff_right₀ (a := 2*(z 1-u 1)) (by linarith),hid]
    constructor <;> intro hh <;> nlinarith only [hh]
  · rename_i h
    have hn' : 2*(z 1-u 1) < 0 := by rcases lt_or_gt_of_ne hne with hh | hh <;> linarith
    conv_rhs => rw [← mul_le_mul_iff_right₀ (a := -(2*(z 1-u 1))) (by linarith)]
    constructor <;> intro hh <;> nlinarith only [hh,hid]

def edgeIds (S : Finset Plane) (u : Plane) (lo : Bool) : Finset (Option Plane) :=
  insert none (((S.erase u).filter fun z => decide (u 1 < z 1) = lo).image some)

def edgeHeight (u : Plane) (frame : ℝ) : Option Plane → AffineHeight
  | none => ⟨0,frame⟩
  | some z => bisectorHeight u z

def pieceRegion (S : Finset Plane) (u : Plane) (K : ℝ) (i j : Option Plane) : Set Plane :=
  {p | -K ≤ (edgeHeight u (-K) i).eval (p 0) ∧ (edgeHeight u K j).eval (p 0) ≤ K ∧
    p ∈ slab (S.erase u) (bisectorHeight u) (fun z => decide (u 1 < z 1))
      (edgeHeight u (-K) i) (edgeHeight u K j)}

structure Piece where
  owner : Plane
  pins : Finset Plane

def realize (P S : Finset Plane) (K : ℝ) (u : Plane) (ij : Option Plane × Option Plane) : Piece :=
  ⟨u,P.filter (· ∈ pieceRegion S u K ij.1 ij.2)⟩

def piecesOf (P : Finset Plane) (K : ℝ) (S : Finset Plane) : Finset Piece :=
  (S.biUnion fun u =>
    ((edgeIds S u true ×ˢ edgeIds S u false).image (realize P S K u))).filter (fun d => d.pins.Nonempty)

def pieceConflicts (P : Finset Plane) (d : Piece) : Finset Plane :=
  P.filter fun z => ∃ p ∈ d.pins, dist p d.owner < dist p z

theorem piece_data {P S : Finset Plane} {K : ℝ} {d : Piece} (hd : d ∈ piecesOf P K S) :
    d.pins.Nonempty ∧ ∃ u ∈ S, ∃ i ∈ edgeIds S u true, ∃ j ∈ edgeIds S u false,
      realize P S K u (i,j) = d := by
  obtain ⟨h,hp⟩ := mem_filter.mp hd
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp h
  obtain ⟨⟨i,j⟩,hij,he⟩ := mem_image.mp h
  exact ⟨hp,u,hu,i,(mem_product.mp hij).1,j,(mem_product.mp hij).2,he⟩

theorem mem_pieces_of {P S : Finset Plane} {K : ℝ} {u : Plane} {i j : Option Plane}
    (hu : u ∈ S) (hi : i ∈ edgeIds S u true) (hj : j ∈ edgeIds S u false)
    (hn : (realize P S K u (i,j)).pins.Nonempty) : realize P S K u (i,j) ∈ piecesOf P K S :=
  mem_filter.mpr ⟨mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩⟩,hn⟩

theorem piece_disjoint {P S : Finset Plane} {K : ℝ} (hproj : Set.InjOn (fun z : Plane => z 1) (S : Set Plane))
    {d : Piece} (hd : d ∈ piecesOf P K S) : Disjoint S (pieceConflicts P d) := by
  obtain ⟨_,u,hu,i,_,j,_,rfl⟩ := piece_data hd
  apply Finset.disjoint_left.mpr
  intro z hz hB
  obtain ⟨p,hp,hbeat⟩ := (mem_filter.mp hB).2
  obtain ⟨_,_,hL,hU,h⟩ := (mem_filter.mp hp).2
  change dist p u < dist p z at hbeat
  by_cases he : z = u
  · simp [he] at hbeat
  have hn := hproj.ne hz hu he
  have H := h z (mem_erase_of_ne_of_mem he hz)
  apply hbeat.not_ge
  apply (farther_iff hn).mpr
  by_cases hy : u 1 < z 1
  · simp [hy] at H ⊢
    exact H.trans hL
  · simp [hy] at H ⊢
    exact hU.trans H

private theorem edge_certificate {S : Finset Plane} {u : Plane} {lo : Bool} {i : Option Plane}
    (hi : i ∈ edgeIds S u lo) : ∃ D ⊆ S, D.card ≤ 1 ∧ ∀ R, D ⊆ R → i ∈ edgeIds R u lo := by
  cases i with
  | none => exact ⟨∅,empty_subset _,by simp,fun _ _ => mem_insert_self ..⟩
  | some z =>
    have hm : z ∈ S ∧ z ≠ u ∧ decide (u 1 < z 1) = lo := by
      simpa [edgeIds,and_comm,and_left_comm,and_assoc] using hi
    refine ⟨{z},singleton_subset_iff.mpr hm.1,by simp,?_⟩
    intro R hR
    simp [edgeIds,hm.2.1,hm.2.2,hR (mem_singleton_self _)]

/-- The farthest-site pieces used for the finite pins require at most five defining sites.
The two horizontal endpoint constraints are selected by the one-dimensional certificate. -/
theorem piece_certificate {P S : Finset Plane} {K : ℝ} {d : Piece} (hd : d ∈ piecesOf P K S) :
    ∃ D ⊆ S, D.card ≤ 5 ∧ ∀ R, D ⊆ R → R ⊆ S → d ∈ piecesOf P K R := by
  obtain ⟨hne,u,hu,i,hi,j,hj,he⟩ := piece_data hd
  subst d
  obtain ⟨p,hp⟩ := hne
  obtain ⟨_,_,hslab⟩ := (mem_filter.mp hp).2
  obtain ⟨D,hD,hd,hpersist⟩ := slab_certificate _ _ _ _ _ ⟨p,hslab⟩
  obtain ⟨I,hI,hi',hkeepI⟩ := edge_certificate hi
  obtain ⟨J,hJ,hj',hkeepJ⟩ := edge_certificate hj
  let E := insert u ((D ∪ I) ∪ J)
  have hs : D ⊆ S := hD.trans (erase_subset ..)
  refine ⟨E,insert_subset hu (union_subset (union_subset hs hI) hJ),?_,?_⟩
  · have h1 := card_union_le D I
    have h2 := card_union_le (D ∪ I) J
    dsimp [E]
    have h3 := card_insert_le u ((D ∪ I) ∪ J)
    omega
  intro R hER hRS
  have huR : u ∈ R := hER (mem_insert_self ..)
  have hdR : D ⊆ R.erase u := fun z hz =>
    mem_erase_of_ne_of_mem (mem_erase.mp (hD hz)).1 (hER (by simp [E,hz]))
  have hreg := hpersist (R.erase u) hdR (erase_subset_erase u hRS)
  have eq : realize P R K u (i,j) = realize P S K u (i,j) := by
    apply congrArg (Piece.mk u)
    change P.filter (· ∈ pieceRegion R u K i j) = P.filter (· ∈ pieceRegion S u K i j)
    apply filter_congr
    intro z _
    simp only [pieceRegion,Set.mem_ofPred_eq,hreg]
  rw [← eq]
  exact mem_pieces_of huR (hkeepI R fun z hz => hER (by simp [E,hz]))
    (hkeepJ R fun z hz => hER (by simp [E,hz])) (eq ▸ ⟨p,hp⟩)

/-- Every ambient pin inside the frame belongs to a vertical piece. -/
theorem pieces_cover (P S : Finset Plane) (K : ℝ)
    (hproj : Set.InjOn (fun z : Plane => z 1) (S : Set Plane)) (hs : S.Nonempty)
    {p : Plane} (hp : p ∈ P) (hlo : -K ≤ p 1) (hhi : p 1 ≤ K) :
    ∃ d ∈ piecesOf P K S, p ∈ d.pins := by
  obtain ⟨u,hu,huFar⟩ := S.exists_max_image (dist p) hs
  let L := edgeIds S u true
  let U := edgeIds S u false
  have hL : none ∈ L := mem_insert_self ..
  have hU : none ∈ U := mem_insert_self ..
  let lo (i : Option Plane) := (edgeHeight u (-K) i).eval (p 0)
  let hi (i : Option Plane) := (edgeHeight u K i).eval (p 0)
  obtain ⟨i,hiL,hmax⟩ := L.exists_max_image lo ⟨none,hL⟩
  obtain ⟨j,hjU,hmin⟩ := U.exists_min_image hi ⟨none,hU⟩
  have actual {z : Plane} (hz : z ∈ S.erase u) := (farther_iff (p := p)
    (hproj.ne (mem_of_mem_erase hz) hu (mem_erase.mp hz).1)).mp (huFar z (mem_of_mem_erase hz))
  have lo_ok (a : Option Plane) (ha : a ∈ L) : lo a ≤ p 1 := by
    cases a with
    | none => simpa [lo,edgeHeight,AffineHeight.eval] using hlo
    | some z =>
      have h : z ∈ S.erase u ∧ u 1 < z 1 := by simpa [L,edgeIds] using ha
      simpa [lo,edgeHeight,h.2] using actual h.1
  have hi_ok (a : Option Plane) (ha : a ∈ U) : p 1 ≤ hi a := by
    cases a with
    | none => simpa [hi,edgeHeight,AffineHeight.eval] using hhi
    | some z =>
      have h : z ∈ S.erase u ∧ ¬ u 1 < z 1 := by simpa [U,edgeIds] using ha
      simpa [hi,edgeHeight,h.2] using actual h.1
  have hpin : p ∈ (realize P S K u (i,j)).pins := by
    apply mem_filter.mpr ⟨hp,?_⟩
    refine ⟨by simpa [lo,edgeHeight,AffineHeight.eval] using hmax none hL,
      by simpa [hi,edgeHeight,AffineHeight.eval] using hmin none hU,
      lo_ok i hiL,hi_ok j hjU,?_⟩
    intro z hz
    by_cases h : u 1 < z 1
    · simp [h]
      exact hmax (some z) (by simp [L,edgeIds,h,(mem_erase.mp hz).1,(mem_erase.mp hz).2])
    · simp [h]
      exact hmin (some z) (by simp [U,edgeIds,le_of_not_gt h,(mem_erase.mp hz).1,(mem_erase.mp hz).2])
  exact ⟨_,mem_pieces_of hu hiL hjU ⟨p,hpin⟩,hpin⟩

end
end HullSampling
end ErdosPinnedDistances
