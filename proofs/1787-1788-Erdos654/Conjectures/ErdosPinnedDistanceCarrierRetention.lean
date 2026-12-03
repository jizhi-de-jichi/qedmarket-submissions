import Conjectures.ErdosPinnedDistanceCarrierAssignment

/-! Removing shared sites and heavily populated directions from large carriers. -/

namespace ErdosPinnedDistances
open Finset AffineSubspace
noncomputable section
open Classical

theorem exclusive_population_loss {P : Finset Plane} {L : Finset PlanarLine}
    (hp : ProperLineFamily L) {l : PlanarLine} (hl : l ∈ L) :
    lineOccupancy P l ≤ (exclusiveSites P L l).card + L.card := by
  let U := P.filter fun x => x ∈ l
  let T := U ∩ sharedCarrierSites P L
  have competitor (x : Plane) (hx : x ∈ T) : ∃ m ∈ L, l≠m ∧ x ∈ m := by
    obtain ⟨_,h⟩ := mem_inter.mp hx
    obtain ⟨⟨i,j⟩,hj,hi',hj'⟩ := (mem_filter.mp h).2
    obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp hj
    by_cases e : l=i
    · exact ⟨j,hj,e ▸ ne,hj'⟩
    · exact ⟨i,hi,e,hi'⟩
  let tag (x : Plane) := if hx : x ∈ T then (competitor x hx).choose else l
  have spec x (hx : x ∈ T) : tag x ∈ L ∧ l ≠ tag x ∧ x ∈ tag x := by
    simpa [tag,hx] using (competitor x hx).choose_spec
  have bound : T.card ≤ L.card := by
    apply card_le_card_of_injOn tag (fun x hx => (spec x hx).1)
    intro x hx y hy eq
    have hxl := (mem_filter.mp (mem_inter.mp hx).1).2
    have hyl := (mem_filter.mp (mem_inter.mp hy).1).2
    obtain ⟨hm,ne,hxm⟩ := spec x hx
    have hym := (spec y hy).2.2
    rw [← eq] at hym
    obtain ⟨_,_,_,el⟩ := hp l hl
    obtain ⟨_,_,_,em⟩ := hp _ hm
    rw [el] at hxl hyl; rw [em] at hxm hym
    by_contra hn
    exact ne (el.trans ((affineSpan_pair_eq_of_mem_of_mem_of_ne hxl hyl hn).symm.trans
      ((affineSpan_pair_eq_of_mem_of_mem_of_ne hxm hym hn).trans em.symm)))
  have hsum := card_sdiff_add_card_inter U (sharedCarrierSites P L)
  change (U ∩ sharedCarrierSites P L).card ≤ L.card at bound
  change U.card ≤ (U \ sharedCarrierSites P L).card + L.card
  omega

def orientationSites (P : Finset Plane) (L : Finset PlanarLine) (V : Submodule ℝ Plane) :=
  ∑ l ∈ L.filter (fun l => l.direction=V), (exclusiveSites P L l).card

def heavyDirections (P : Finset Plane) (L : Finset PlanarLine) (t : ℝ) :=
  (L.image (fun l => l.direction)).filter fun V => t < orientationSites P L V

def retainedCarriers (P : Finset Plane) (L : Finset PlanarLine) (t : ℝ) :=
  L.filter fun l => l.direction ∉ heavyDirections P L t

theorem heavy_direction_cost (P : Finset Plane) (L : Finset PlanarLine) (t : ℝ) :
    t*(heavyDirections P L t).card ≤ P.card := by
  let D := heavyDirections P L t
  have hsum : ∑ V ∈ L.image (fun l => l.direction), orientationSites P L V =
      ∑ l ∈ L, (exclusiveSites P L l).card := sum_fiberwise_of_maps_to (fun l hl => mem_image_of_mem _ hl) _
  have hle : ∑ V ∈ D, orientationSites P L V ≤ P.card :=
    (sum_le_sum_of_subset (filter_subset ..)).trans (hsum ▸ exclusive_population_bound P L Subset.rfl)
  calc
    _ = ∑ _V ∈ D, t := by simp [D,mul_comm]
    _ ≤ ∑ V ∈ D, (orientationSites P L V : ℝ) := sum_le_sum fun _ h => (mem_filter.mp h).2.le
    _ ≤ _ := by exact_mod_cast hle

theorem retained_orientation_bound {P : Finset Plane} {L : Finset PlanarLine}
    (hp : ProperLineFamily L) (t : ℝ) {i : PlanarLine} (hi : i ∈ retainedCarriers P L t) :
    (∑ j ∈ (retainedCarriers P L t).filter (fun j => (CarrierFrame.chart i).parallel (CarrierFrame.chart j)),
      ((carrierAbscissae P L j).card : ℝ)) ≤ t := by
  obtain ⟨hiL,hiV⟩ := mem_filter.mp hi
  have ht : (orientationSites P L i.direction : ℝ) ≤ t := by
    by_contra! h
    exact hiV (mem_filter.mpr ⟨mem_image_of_mem _ hiL,h⟩)
  let V := L.filter (fun l => l.direction = i.direction)
  let J := (retainedCarriers P L t).filter (fun j => (CarrierFrame.chart i).parallel (CarrierFrame.chart j))
  have incl : J ⊆ V := by
    intro j hj
    obtain ⟨hj',hp'⟩ := mem_filter.mp hj
    have hjL := (mem_filter.mp hj').1
    have eq := CarrierFrame.parallel_direction_eq hp'
    rw [CarrierFrame.chart_line hp hiL,CarrierFrame.chart_line hp hjL] at eq
    exact mem_filter.mpr ⟨hjL,eq.symm⟩
  have eq : ∑ j ∈ J, (carrierAbscissae P L j).card = ∑ j ∈ J, (exclusiveSites P L j).card :=
    sum_congr rfl fun j hj => carrierAbscissae_card hp (mem_filter.mp (incl hj)).1
  have hn : ∑ j ∈ J, (carrierAbscissae P L j).card ≤ orientationSites P L i.direction :=
    eq ▸ sum_le_sum_of_subset incl
  exact (by exact_mod_cast hn : (∑ j ∈ J, ((carrierAbscissae P L j).card : ℝ)) ≤ _).trans ht

end
end ErdosPinnedDistances
