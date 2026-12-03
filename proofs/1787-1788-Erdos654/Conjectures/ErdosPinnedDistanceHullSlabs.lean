import Conjectures.ErdosPinnedDistanceHullGeometry

/-! Vertical pieces of an intersection of affine half-planes admit bounded defining sets. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset Set
noncomputable section
open Classical

/-- A feasible finite system of affine inequalities in one real variable is defined
by at most one lower-bound inequality and one upper-bound inequality. -/
theorem interval_certificate {α : Type*} (S : Finset α) (a b : α → ℝ)
    {x₀ : ℝ} (hfeas : ∀ i ∈ S, 0 ≤ a i*x₀+b i) :
    ∃ D ⊆ S, D.card ≤ 2 ∧ ∀ x : ℝ,
      (∀ i ∈ D, 0 ≤ a i*x+b i) → ∀ i ∈ S, 0 ≤ a i*x+b i := by
  let takeLower (f g : α → ℝ) :
      ∃ D ⊆ S, D.card ≤ 1 ∧ ∀ x : ℝ,
        (∀ i ∈ D, 0 ≤ f i*x+g i) → ∀ i ∈ S, 0 < f i → 0 ≤ f i*x+g i := by
    let pos := S.filter fun i => 0 < f i
    by_cases h : pos.Nonempty
    · obtain ⟨i,hi,hmax⟩ := pos.exists_max_image (fun j => -g j / f j) h
      obtain ⟨hiS,hfi⟩ := mem_filter.mp hi
      refine ⟨{i},singleton_subset_iff.mpr hiS,by simp,?_⟩
      intro x hx j hj hfj
      have hh := hmax j (mem_filter.mpr ⟨hj,hfj⟩)
      have hb := hx i (mem_singleton_self _)
      have hm : -g i / f i ≤ x := (div_le_iff₀ hfi).mpr (by linarith)
      linarith [(div_le_iff₀ hfj).mp (hh.trans hm)]
    · exact ⟨∅,empty_subset _,by simp,fun _ _ i hi hfi =>
        False.elim (h ⟨i,mem_filter.mpr ⟨hi,hfi⟩⟩)⟩
  obtain ⟨L,hL,hl,hleft⟩ := takeLower a b
  obtain ⟨U,hU,hu,hright⟩ := takeLower (fun i => -a i) b
  refine ⟨L ∪ U,union_subset hL hU,(card_union_le L U).trans (by omega),?_⟩
  intro x hx i hi
  rcases lt_trichotomy (a i) 0 with hneg | hzero | hpos
  · have hu := hright (-x) (fun j hj => by simpa using hx j (mem_union_right _ hj))
      i hi (by simpa using hneg)
    simpa using hu
  · simpa [hzero] using hfeas i hi
  · exact hleft x (fun j hj => hx j (mem_union_left _ hj)) i hi hpos

structure AffineHeight where
  slope : ℝ
  intercept : ℝ

def AffineHeight.eval (f : AffineHeight) (x : ℝ) : ℝ := f.slope*x+f.intercept

def AffineHeight.sub (f g : AffineHeight) : AffineHeight :=
  ⟨f.slope-g.slope,f.intercept-g.intercept⟩

theorem AffineHeight.sub_eval (f g : AffineHeight) (x : ℝ) :
    (f.sub g).eval x = f.eval x - g.eval x := by
  unfold AffineHeight.sub AffineHeight.eval
  ring

/-- A continuous domain bounded by two candidate graph edges and the remaining half-planes. -/
def slab {α : Type*} (S : Finset α) (edge : α → AffineHeight) (lower : α → Bool)
    (l u : AffineHeight) : Set Plane :=
  {p | l.eval (p 0) ≤ p 1 ∧ p 1 ≤ u.eval (p 0) ∧ ∀ i ∈ S,
    if lower i then (edge i).eval (p 0) ≤ l.eval (p 0) else u.eval (p 0) ≤ (edge i).eval (p 0)}

/-- Once the top and bottom edges of a nonempty vertical piece are retained, at most
two further inequalities certify its entire horizontal interval, including its boundary. -/
theorem slab_certificate {α : Type*} (S : Finset α) (edge : α → AffineHeight)
    (lower : α → Bool) (l u : AffineHeight) (hne : (slab S edge lower l u).Nonempty) :
    ∃ D ⊆ S, D.card ≤ 2 ∧ ∀ R, D ⊆ R → R ⊆ S →
      slab R edge lower l u = slab S edge lower l u := by
  let cut (i : α) := if lower i then l.sub (edge i) else (edge i).sub u
  have hcut (i : α) (x : ℝ) : 0 ≤ (cut i).slope*x+(cut i).intercept ↔
      (if lower i then (edge i).eval x ≤ l.eval x else u.eval x ≤ (edge i).eval x) := by
    change 0 ≤ (cut i).eval x ↔ _
    by_cases h : lower i <;> simp [cut,h,AffineHeight.sub_eval]
  obtain ⟨p,hp⟩ := hne
  obtain ⟨D,hD,hd,hI⟩ := interval_certificate S (fun i => (cut i).slope)
    (fun i => (cut i).intercept) (fun i hi => (hcut i _).mpr (hp.2.2 i hi))
  refine ⟨D,hD,hd,?_⟩
  intro R hDR hRS
  ext q
  constructor
  · rintro ⟨hL,hU,h⟩
    exact ⟨hL,hU,fun j hj => (hcut j _).mp
      (hI (q 0) (fun i hi => (hcut i _).mpr (h i (hDR hi))) j hj)⟩
  · rintro ⟨hL,hU,h⟩
    exact ⟨hL,hU,fun i hi => h i (hRS hi)⟩

end
end HullSampling
end ErdosPinnedDistances
