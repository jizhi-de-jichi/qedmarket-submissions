import Conjectures.ErdosPinnedDistanceHullGeometry
import Mathlib.Geometry.Euclidean.Circumcenter

/-! Every pair of co-farthest sites belongs to a farthest triple. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Set Finset EuclideanGeometry AffineSubspace
noncomputable section
open Classical

/-- Move along the pair's bisector toward the circumcenter of any third site.
The first contact with the remaining sites produces a triple center. -/
theorem farthest_pair_extends {S : Finset Plane} (hs : NoThreeCollinear S)
    (hn : 3 ≤ S.card) {u v x : Plane} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v)
    (hx : x ∈ farthestCell S u) (hx' : x ∈ farthestCell S v) :
    ∃ y, TripleCenter S y ∧ y ∈ farthestCell S u ∧ y ∈ farthestCell S v := by
  let Q := (S.erase u).erase v
  have hv' := mem_erase_of_ne_of_mem hne.symm hv
  have hQ : Q.Nonempty := by
    apply card_pos.mp
    rw [show Q = _ from rfl,card_erase_of_mem hv',card_erase_of_mem hu]
    omega
  obtain ⟨w,hw⟩ := id hQ
  obtain ⟨hwv,hwu,hwS⟩ : w ≠ v ∧ w ≠ u ∧ w ∈ S := by simpa [Q,and_assoc] using hw
  have hNC := hs _ hu _ hv _ hwS hne hwu.symm hwv.symm
  let T : Affine.Simplex ℝ Plane 2 := ⟨![u,v,w],affineIndependent_iff_not_collinear_set.mpr hNC⟩
  let z := T.circumcenter
  have huz : dist z u = T.circumradius := T.dist_circumcenter_eq_circumradius' 0
  have hvz : dist z v = T.circumradius := T.dist_circumcenter_eq_circumradius' 1
  have hwz : dist z w = T.circumradius := T.dist_circumcenter_eq_circumradius' 2
  let f (p : Plane) := Q.sup' hQ (dist p)
  have hf : Continuous f := Continuous.finset_sup'_apply hQ fun _ _ => continuous_id.dist continuous_const
  have hbis (p : Plane) : p ∈ perpBisector u v ↔ dist p u = dist p v := mem_perpBisector_iff_dist_eq
  have hxB := (hbis x).mpr ((hx' u hu).antisymm (hx v hv))
  have hzB := (hbis z).mpr (huz.trans hvz.symm)
  have hxf : f x ≤ dist x u := sup'_le hQ _ (fun a ha => hx a (mem_of_mem_erase (mem_of_mem_erase ha)))
  have hzf : dist z u ≤ f z := by rw [huz,← hwz]; exact le_sup' (dist z) hw
  obtain ⟨y,hy,he⟩ := (perpBisector u v).convex.isPreconnected.intermediate_value₂
    hxB hzB hf.continuousOn (continuous_id.dist continuous_const).continuousOn hxf hzf
  obtain ⟨a,ha,hya⟩ := exists_mem_eq_sup' hQ (dist y)
  obtain ⟨hav,hau,haS⟩ : a ≠ v ∧ a ≠ u ∧ a ∈ S := by simpa [Q,and_assoc] using ha
  have huv := (hbis y).mp hy
  have hye : dist y a = dist y u := hya.symm.trans he
  have hF : y ∈ farthestCell S u := by
    intro b hb
    by_cases hu' : b = u
    · simp [hu']
    by_cases hv' : b = v
    · simpa [hv'] using huv.ge
    exact (le_sup' (dist y) (mem_erase_of_ne_of_mem hv' (mem_erase_of_ne_of_mem hu' hb))).trans he.le
  have hV : y ∈ farthestCell S v := fun b hb => (hF b hb).trans_eq huv
  exact ⟨y,⟨u,hu,v,hv,a,haS,hne,hav.symm,hau.symm,hF,hV,fun b hb => (hF b hb).trans_eq hye.symm⟩,
    hF,hV⟩

def coFarthestPairs (S : Finset Plane) : Finset (Plane × Plane) :=
  (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ∃ x, x ∈ farthestCell S p.1 ∧ x ∈ farthestCell S p.2)

/-- There are at most eighteen ordered co-farthest pairs per hull vertex. -/
theorem coFarthestPairs_card (S : Finset Plane) (hs : NoThreeCollinear S) (hc : NoFourCocircular S)
    (hn : 3 ≤ S.card) (hp : Set.InjOn (fun x : Plane => x 0) (S : Set Plane)) :
    (coFarthestPairs S).card ≤ 18 * (hullVertices S).card := by
  let A := coFarthestPairs S
  have ext (q : Plane × Plane) (hq : q ∈ A) :
      ∃ x, TripleCenter S x ∧ x ∈ farthestCell S q.1 ∧ x ∈ farthestCell S q.2 := by
    obtain ⟨hm,hne,x,h₁,h₂⟩ := mem_filter.mp hq
    exact farthest_pair_extends hs hn (mem_product.mp hm).1 (mem_product.mp hm).2 hne h₁ h₂
  let C (q : Plane × Plane) := if h : q ∈ A then (ext q h).choose else 0
  have hC (q : Plane × Plane) (hq : q ∈ A) :
      TripleCenter S (C q) ∧ C q ∈ farthestCell S q.1 ∧ C q ∈ farthestCell S q.2 := by
    simpa [C,hq] using (ext q hq).choose_spec
  let V := A.image C
  have hV := triple_centers_le S V hp (fun x hx => by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx; exact (hC q hq).1)
  have hnon : S.Nonempty := card_pos.mp (by omega)
  let row (x : Plane) := S.filter fun z => dist x z = S.sup' hnon (dist x)
  have hrow (x : Plane) : (row x).card ≤ 3 := hc x _
  have hmem {x z : Plane} (h : x ∈ farthestCell S z) (hz : z ∈ S) : z ∈ row x := by
    exact mem_filter.mpr ⟨hz,(le_sup' (dist x) hz).antisymm (sup'_le hnon _ h)⟩
  have hin (x : Plane) : A.filter (C · = x) ⊆ row x ×ˢ row x := by
    intro q hq
    obtain ⟨hA,he⟩ := mem_filter.mp hq
    rw [← he]
    obtain ⟨hm,_⟩ := mem_filter.mp hA
    exact mem_product.mpr ⟨hmem (hC q hA).2.1 (mem_product.mp hm).1,
      hmem (hC q hA).2.2 (mem_product.mp hm).2⟩
  calc
    A.card = ∑ x ∈ V, (A.filter (C · = x)).card := card_eq_sum_card_fiberwise (fun _ h => mem_image_of_mem _ h)
    _ ≤ ∑ _x ∈ V, 9 := sum_le_sum fun x _ => (Finset.card_le_card (hin x)).trans
      (by rw [card_product]; exact Nat.mul_le_mul (hrow x) (hrow x))
    _ ≤ _ := by simp; omega

end
end HullSampling
end ErdosPinnedDistances
