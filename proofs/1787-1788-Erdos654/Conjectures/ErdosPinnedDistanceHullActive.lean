import Conjectures.ErdosPinnedDistanceHullPieces
import Conjectures.ErdosPinnedDistanceHullNeighbors
import Conjectures.ErdosPinnedDistanceHullOverlay

/-! Active lower and upper edges form interval families of multiplicity at most four. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset Set
noncomputable section
open Classical

def abscissas (P S : Finset Plane) (u : Plane) : Finset ℝ :=
  (P.filter (· ∈ farthestCell S u)).image (fun p => p 0)

def score (u : Plane) (K : ℝ) (lo : Bool) (i : Option Plane) : AffineHeight :=
  if lo then edgeHeight u (-K) i else
    ⟨-(edgeHeight u K i).slope,-(edgeHeight u K i).intercept⟩

theorem score_upper (u : Plane) (K : ℝ) (i : Option Plane) (x : ℝ) :
    (score u K false i).eval x = -(edgeHeight u K i).eval x := by
  simp [score,AffineHeight.eval]; ring

def active (P S : Finset Plane) (u : Plane) (K : ℝ) (lo : Bool) (i : Option Plane) : Finset ℝ :=
  (abscissas P S u).filter fun x =>
    ∀ j ∈ edgeIds S u lo, (score u K lo j).eval x ≤ (score u K lo i).eval x

private theorem linear_between (f g : AffineHeight) {a b x : ℝ}
    (ha : f.eval a ≤ g.eval a) (hb : f.eval b ≤ g.eval b) (hl : a ≤ x) (hu : x ≤ b) :
    f.eval x ≤ g.eval x := by
  unfold AffineHeight.eval at *
  rcases le_total f.slope g.slope with hs | hs
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)]

theorem active_interval (P S : Finset Plane) (u : Plane) (K : ℝ) (lo : Bool) (i : Option Plane) :
    IntervalOn (abscissas P S u) (active P S u K lo i) :=
  ⟨filter_subset ..,fun _ ha _ hb _ hx hl hu => mem_filter.mpr
    ⟨hx,fun j hj => linear_between _ _ ((mem_filter.mp ha).2 j hj) ((mem_filter.mp hb).2 j hj) hl hu⟩⟩

theorem some_edge {S : Finset Plane} {u z : Plane} {lo : Bool} :
    some z ∈ edgeIds S u lo ↔ z ∈ S.erase u ∧ decide (u 1 < z 1) = lo := by simp [edgeIds]

private def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

private theorem xy₀ (x y : ℝ) : xy x y 0 = x := rfl
private theorem xy₁ (x y : ℝ) : xy x y 1 = y := rfl

/-- Move the pin vertically to the extreme active edge at its abscissa. The owner stays
farthest, and all active site bounds become ties at this same point. -/
theorem active_contact {P S : Finset Plane} {u : Plane} {K x : ℝ} {lo : Bool} {i : Option Plane}
    (hframe : ∀ p ∈ P, -K ≤ p 1 ∧ p 1 ≤ K) (hu : u ∈ S)
    (hproj : Set.InjOn (fun p : Plane => p 1) (S : Set Plane))
    (hi : i ∈ edgeIds S u lo) (hx : x ∈ active P S u K lo i) :
    ∃ y ∈ farthestCell S u, ∀ z, some z ∈ edgeIds S u lo → x ∈ active P S u K lo (some z) →
      dist y u = dist y z := by
  obtain ⟨hxX,hmax⟩ := mem_filter.mp hx
  obtain ⟨p,hp,he⟩ := mem_image.mp hxX
  obtain ⟨hpP,hpF⟩ := mem_filter.mp hp
  subst x
  let f (i : Option Plane) := edgeHeight u (if lo then -K else K) i
  let h := (f i).eval (p 0)
  let y := xy (p 0) h
  have et (z : Plane) (hz : z ∈ S.erase u) := farther_iff (u := u) (p := p)
    (hproj.ne (mem_of_mem_erase hz) hu (mem_erase.mp hz).1)
  have orig (z : Plane) (hz : z ∈ S.erase u) := (et z hz).mp (hpF z (mem_of_mem_erase hz))
  have bound : if lo then h ≤ p 1 else p 1 ≤ h := by
    cases i with
    | none => cases lo <;> simp [h,f,edgeHeight,AffineHeight.eval,hframe p hpP]
    | some z =>
      obtain ⟨hz,hl⟩ := some_edge.mp hi
      have H := orig z hz
      cases lo
      · have hn : ¬ u 1 < z 1 := by simpa using hl
        simpa [h,f,hn,edgeHeight] using H
      · have hp : u 1 < z 1 := by simpa using hl
        simpa [h,f,hp,edgeHeight] using H
  have far : y ∈ farthestCell S u := by
    intro z hz
    by_cases he : z=u
    · simp [he]
    have hz' := mem_erase_of_ne_of_mem he hz
    apply (farther_iff (hproj.ne hz hu he)).mpr
    have ho := orig z hz'
    change (if u 1 < z 1 then (bisectorHeight u z).eval (p 0) ≤ h
      else h ≤ (bisectorHeight u z).eval (p 0))
    cases lo <;> by_cases hzlo : u 1 < z 1
    · simpa [hzlo] using (show (bisectorHeight u z).eval (p 0) ≤ h from
        (by simpa [hzlo] using ho : (bisectorHeight u z).eval (p 0) ≤ p 1).trans bound)
    · have hh := hmax (some z) (some_edge.mpr ⟨hz',by simp [hzlo]⟩)
      simpa [hzlo,h,f,score_upper,edgeHeight] using hh
    · have hh := hmax (some z) (some_edge.mpr ⟨hz',by simp [hzlo]⟩)
      simpa [hzlo,h,f,score,edgeHeight] using hh
    · simpa [hzlo] using (show h ≤ (bisectorHeight u z).eval (p 0) from bound.trans
        (by simpa [hzlo] using ho))
  refine ⟨y,far,?_⟩
  intro z hz hzx
  have H := (hmax _ hz).antisymm ((mem_filter.mp hzx).2 i hi)
  obtain ⟨hzS,hlo⟩ := some_edge.mp hz
  have H' : (bisectorHeight u z).eval (p 0) = h := by
    cases lo
    · simpa only [score_upper,neg_inj,edgeHeight,h,f, Bool.false_eq_true, ↓reduceIte] using H
    · exact H
  have hn := (hproj.ne (mem_of_mem_erase hzS) hu (mem_erase.mp hzS).1)
  have e : dist y z = dist y u := by
    apply (pow_left_inj₀ dist_nonneg dist_nonneg (by decide : 2 ≠ 0)).mp
    rw [EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
    simp only [Real.dist_eq,sq_abs]
    change (p 0-z 0)^2+(h-z 1)^2 = (p 0-u 0)^2+(h-u 1)^2
    unfold bisectorHeight AffineHeight.eval at H'
    field_simp [sub_ne_zero.mpr hn] at H'
    nlinarith only [H']
  exact e.symm

end
end HullSampling
end ErdosPinnedDistances
