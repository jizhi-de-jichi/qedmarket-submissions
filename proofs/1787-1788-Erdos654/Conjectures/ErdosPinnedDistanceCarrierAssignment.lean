import Conjectures.ErdosPinnedDistanceCarrierFrames
import Conjectures.ErdosPinnedDistanceIncidenceOverlap

/-! Disjoint assigned site sets on the actual large carriers of Appendix C. -/

namespace ErdosPinnedDistances
open Finset AffineSubspace
noncomputable section
open Classical

namespace CarrierFrame
private theorem exists_frame_of_pair {p q : Plane} (hne : p≠q) :
    ∃ D : CarrierFrame, D.line = line[ℝ,p,q] := by
  let v := q-p
  let n := Real.sqrt (v 0^2+v 1^2)
  have hv : 0 < v 0^2 + v 1^2 := by
    by_contra! h
    have h₀ : v 0=0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
    have h₁ : v 1=0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
    exact hne (sub_eq_zero.mp (show v=0 by ext i; fin_cases i <;> assumption)).symm
  have hn : 0 < n := Real.sqrt_pos.mpr hv
  have hn2 : n^2 = v 0^2+v 1^2 := Real.sq_sqrt hv.le
  let D : CarrierFrame := ⟨p,n⁻¹ • v,by
    simp only [PiLp.smul_apply,smul_eq_mul]
    field_simp; linarith only [hn2]⟩
  have zero : D.site 0 = p := by simp [site,D]
  have step : D.site n = q := by simp [site,D,smul_smul,hn.ne',v]
  rw [← zero,← step]
  exact ⟨D,(D.pair_line hn.ne).symm⟩

private def trivialFrame : CarrierFrame := ⟨0,WithLp.toLp 2 ![1,0],by norm_num⟩

def chart (l : AffineSubspace ℝ Plane) : CarrierFrame :=
  if h : ∃ D : CarrierFrame, D.line=l then Classical.choose h else trivialFrame

theorem chart_line {L : Finset (AffineSubspace ℝ Plane)} (hp : ProperLineFamily L)
    {l} (hl : l ∈ L) : (chart l).line = l := by
  obtain ⟨a,b,hab,eq⟩ := hp l hl
  have h : ∃ D : CarrierFrame, D.line=l := eq ▸ exists_frame_of_pair hab
  simpa [chart,h] using Classical.choose_spec h

theorem site_projection {D : CarrierFrame} {p : Plane} (hp : p ∈ D.line) :
    D.site (D.projection p) = p := by
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (mem_mk'.mp hp)
  have eq : D.site t=p := by
    change t • D.axis+D.origin=p
    rw [ht]; simp
  rw [←eq,project_site]
  have ho : D.offset D=0 := by simp [offset,projection]
  have hc : D.coeff D=1 := by simpa [coeff,sq] using D.unit
  rw [ho,hc,one_mul,zero_add]

end CarrierFrame

abbrev PlanarLine := AffineSubspace ℝ Plane

def exclusiveSites (P : Finset Plane) (L : Finset PlanarLine) (l : PlanarLine) :=
  (P.filter (fun x => x ∈ l)) \ sharedCarrierSites P L

def carrierAbscissae (P : Finset Plane) (L : Finset PlanarLine) (l : PlanarLine) :=
  (exclusiveSites P L l).image (CarrierFrame.chart l).projection

theorem exclusive_members_unique {P : Finset Plane} {L : Finset PlanarLine} {l m : PlanarLine}
    (hl : l ∈ L) (hm : m ∈ L) {x : Plane} (hx : x ∈ exclusiveSites P L l) (hy : x ∈ m) : l=m := by
  by_contra ne
  obtain ⟨hp,hs⟩ := mem_sdiff.mp hx
  obtain ⟨hP,hx⟩ := mem_filter.mp hp
  exact hs (mem_filter.mpr ⟨hP,(l,m),mem_offDiag.mpr ⟨hl,hm,ne⟩,hx,hy⟩)

theorem carrierAbscissae_card {P : Finset Plane} {L : Finset PlanarLine} (hp : ProperLineFamily L)
    {l : PlanarLine} (hl : l ∈ L) : (carrierAbscissae P L l).card = (exclusiveSites P L l).card := by
  apply card_image_of_injOn
  intro x hx y hy e
  have repr (z) (hz : z ∈ exclusiveSites P L l) : (CarrierFrame.chart l).site ((CarrierFrame.chart l).projection z) = z :=
    CarrierFrame.site_projection (by rw [CarrierFrame.chart_line hp hl]; exact (mem_filter.mp (mem_sdiff.mp hz).1).2)
  exact (repr x hx).symm.trans ((congrArg (CarrierFrame.chart l).site e).trans (repr y hy))

theorem carrierAbscissae_sites {P : Finset Plane} {L : Finset PlanarLine} (hp : ProperLineFamily L)
    {l : PlanarLine} (hl : l ∈ L) {b : ℝ} (hb : b ∈ carrierAbscissae P L l) :
    (CarrierFrame.chart l).site b ∈ P := by
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hb
  have h := mem_filter.mp (mem_sdiff.mp hp').1
  rw [CarrierFrame.site_projection (by rw [CarrierFrame.chart_line hp hl]; exact h.2)]
  exact h.1

theorem exclusive_population_bound (P : Finset Plane) (L : Finset PlanarLine) {I : Finset PlanarLine}
    (hI : I ⊆ L) : ∑ l ∈ I, (exclusiveSites P L l).card ≤ P.card := by
  have dis : (I : Set PlanarLine).PairwiseDisjoint (exclusiveSites P L) := by
    intro i hi j hj hn
    exact disjoint_left.mpr fun x hx hy => hn (exclusive_members_unique (hI hi) (hI hj) hx
      (mem_filter.mp (mem_sdiff.mp hy).1).2)
  rw [← card_biUnion dis]
  exact card_le_card (fun x hx => by
    obtain ⟨_,_,hh⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (mem_sdiff.mp hh).1).1)

def siteAssignment (P : Finset Plane) (L I : Finset PlanarLine) (x : Plane) : Option PlanarLine :=
  if h : ∃ l ∈ I, x ∈ exclusiveSites P L l then some h.choose else none

theorem assigned_iff {P : Finset Plane} {L I : Finset PlanarLine} (hI : I ⊆ L) (x : Plane) (l : PlanarLine) :
    siteAssignment P L I x = some l ↔ l ∈ I ∧ x ∈ exclusiveSites P L l := by
  unfold siteAssignment
  split
  · rename_i h
    obtain ⟨hi,hx⟩ := h.choose_spec
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨hi,hx⟩
    · rintro ⟨hl,h'⟩
      exact exclusive_members_unique (hI hi) (hI hl) hx (mem_filter.mp (mem_sdiff.mp h').1).2
  · rename_i h
    constructor
    · intro e; cases e
    · intro hl; exact (h ⟨l,hl⟩).elim

theorem assignment_representation {P : Finset Plane} {L I : Finset PlanarLine} (hp : ProperLineFamily L)
    (hI : I ⊆ L) {x : Plane} {l : PlanarLine} (h : siteAssignment P L I x = some l) :
    l ∈ I ∧ ∃ b ∈ carrierAbscissae P L l, (CarrierFrame.chart l).site b = x := by
  obtain ⟨hl,hx⟩ := (assigned_iff hI x l).mp h
  exact ⟨hl,_,mem_image_of_mem _ hx,CarrierFrame.site_projection (by
    rw [CarrierFrame.chart_line hp (hI hl)]
    exact (mem_filter.mp (mem_sdiff.mp hx).1).2)⟩

end
end ErdosPinnedDistances
