import Conjectures.ErdosPinnedDistanceIncidenceLineDrawing
import Conjectures.ErdosPinnedDistanceIncidenceBands

/-! Szemerédi–Trotter for genuine affine lines in the Euclidean plane, proved from
the crossing lemma. Vertical lines are counted separately. -/

namespace ErdosPinnedDistances
open Finset AffineSubspace LineDrawing
noncomputable section
open Classical

private theorem graphs_incidence_bound (P : Finset Plane) (L : Finset LineDrawing.Line) :
    (∑ l ∈ L, ((coordinates P l).card:ℝ)) ≤
      32*P.card + 9*(P.card:ℝ)^(2/3:ℝ)*(L.card:ℝ)^(2/3:ℝ) + L.card := by
  by_cases hP : P.card=0
  · have he := card_eq_zero.mp hP
    simp [he,coordinates]
  by_cases hL : L.card=0
  · have he := card_eq_zero.mp hL
    simp [he]
  let a := (P.card:ℝ)^(1/3:ℝ)
  let b := (L.card:ℝ)^(2/3:ℝ)
  have hP' : 0 < (P.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hP
  have hL' : 0 < (L.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
  have ha : 0 < a := Real.rpow_pos_of_pos hP' _
  have hb : 0 < b := Real.rpow_pos_of_pos hL' _
  have ha₃ : a^3 = P.card := by rw [show a^3 = (P.card:ℝ)^((1/3:ℝ)*(3:ℕ)) from (Real.rpow_mul_natCast hP'.le _ _).symm]; norm_num
  have hb₃ : b^3 = (L.card:ℝ)^2 := by rw [show b^3 = (L.card:ℝ)^((2/3:ℝ)*(3:ℕ)) from (Real.rpow_mul_natCast hL'.le _ _).symm]; norm_num
  have ha₂ : a^2 = (P.card:ℝ)^(2/3:ℝ) := by
    rw [show a^2 = (P.card:ℝ)^((1/3:ℝ)*(2:ℕ)) from (Real.rpow_mul_natCast hP'.le _ _).symm]; norm_num
  let q := min (1/4:ℝ) (a/b)
  have hq : 0 < q := lt_min (by norm_num) (div_pos ha hb)
  have hqb : q*b ≤ a := (le_div_iff₀ hb).mp (min_le_right ..)
  have cr : q^2*(L.card:ℝ)^2 ≤ a^2*b := by
    rw [← hb₃,show q^2*b^3=(q*b)^2*b by ring]; gcongr
  have h₁ : 8*P.card/q ≤ 32*(P.card:ℝ)+8*a^2*b := by
    rcases le_total (1/4:ℝ) (a/b) with h | h
    · rw [show q=1/4 from min_eq_left h]; nlinarith [mul_pos (sq_pos_of_pos ha) hb]
    · rw [show q=a/b from min_eq_right h]
      have he : 8*P.card/(a/b) = 8*a^2*b := by rw [← ha₃]; field_simp
      rw [he]; linarith only [hP']
  have h₂ := line_edges_bound P L hq (min_le_left ..)
  have h₃ : (∑ l ∈ L, ((coordinates P l).card:ℝ)) ≤ (edges P L).card + (L.card:ℝ) := by exact_mod_cast count_edges P L
  rw [← ha₂]; change _ ≤ 32*(P.card:ℝ)+9*a^2*b+L.card
  linarith only [h₃,h₂,h₁,cr]

private def Vertical (L : AffineSubspace ℝ Plane) := ∃ u : ℝ, ∀ z : Plane, z ∈ L ↔ z 0 = u
private def GraphOf (L : AffineSubspace ℝ Plane) (f : LineDrawing.Line) := ∀ z : Plane, z ∈ L ↔ z 1 = value f (z 0)

/-- A line determined by any two different sites has a vertical or slope-intercept equation. -/
private theorem vertical_or_graph (a b : Plane) (hne : a ≠ b) :
    Vertical line[ℝ,a,b] ∨ ∃ f, GraphOf line[ℝ,a,b] f := by
  have lineCoord (t : ℝ) (i : Fin 2) : AffineMap.lineMap a b t i = t*(b i-a i)+a i := by
    simp only [AffineMap.lineMap_apply_module',PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  have two {v w : Plane} (h₀ : v 0=w 0) (h₁ : v 1=w 1) : v=w := PiLp.ext (by intro i; fin_cases i <;> assumption)
  by_cases hx : a 0 = b 0
  · have hy : b 1-a 1 ≠ 0 := by
      intro he; apply hne; apply PiLp.ext; intro i; fin_cases i; exact hx; exact (sub_eq_zero.mp he).symm
    left; refine ⟨a 0,?_⟩; intro z; rw [mem_affineSpan_pair_iff_exists_lineMap_eq]; constructor
    · rintro ⟨t,rfl⟩; rw [lineCoord,hx]; ring
    · intro hz; refine ⟨(z 1-a 1)/(b 1-a 1),two ?_ ?_⟩
      · simpa [lineCoord,hx] using (hz.trans hx).symm
      · rw [lineCoord]; field_simp; ring
  · have hd : b 0-a 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    let m := (b 1-a 1)/(b 0-a 0)
    right; refine ⟨(m,a 1-m*a 0),?_⟩; intro z
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]; constructor
    · rintro ⟨t,rfl⟩; simp only [value,lineCoord,m]; field_simp; ring
    · intro hz; refine ⟨(z 0-a 0)/(b 0-a 0),two ?_ ?_⟩
      · rw [lineCoord]; field_simp; ring
      · simp only [value,m] at hz; rw [lineCoord,hz]; field_simp; ring

/-- Every member of the finite family is the affine span of two distinct points. -/
def ProperLineFamily (L : Finset (AffineSubspace ℝ Plane)) : Prop :=
  ∀ l ∈ L, ∃ a b : Plane, a ≠ b ∧ l = line[ℝ,a,b]

/-- Ordinary unweighted point-line incidence bound, uniformly for all subfamilies. -/
theorem pointLineBound_of_proper (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
    (hL : ProperLineFamily L) : PointLineBound 40 P L := by
  intro U hU
  let V := U.filter Vertical
  let G := U.filter (fun l => ¬ Vertical l)
  have vert : ∑ l ∈ V, (lineOccupancy P l:ℝ) ≤ P.card := by
    have per (z : Plane) : (V.filter fun l => z ∈ l).card ≤ 1 := by
      apply card_le_one.mpr; intro l hl m hm
      obtain ⟨hl',hz⟩ := mem_filter.mp hl
      obtain ⟨hm',hz'⟩ := mem_filter.mp hm
      obtain ⟨u,hu⟩ := (mem_filter.mp hl').2
      obtain ⟨v,hv⟩ := (mem_filter.mp hm').2
      have he := ((hu z).mp hz).symm.trans ((hv z).mp hz')
      ext w; rw [hu,hv,he]
    have he : ∑ l ∈ V, lineOccupancy P l = ∑ z ∈ P, (V.filter fun l => z ∈ l).card := by
      simp only [lineOccupancy,card_filter]; rw [sum_comm]
    have h : ∑ l ∈ V, lineOccupancy P l ≤ P.card := by
      rw [he]; exact (sum_le_sum fun z _ => per z).trans_eq (by simp)
    exact_mod_cast h
  have existsGraph (l) (hl : l ∈ G) : ∃ f, GraphOf l f := by
    obtain ⟨a,b,hne,rfl⟩ := hL _ (hU (mem_filter.mp hl).1)
    exact (vertical_or_graph a b hne).resolve_left (mem_filter.mp hl).2
  let f (l) := if h : l ∈ G then Classical.choose (existsGraph l h) else (0,0)
  have hf (l) (hl : l ∈ G) : GraphOf l (f l) := by simpa [f,hl] using Classical.choose_spec (existsGraph l hl)
  have hinj : Set.InjOn f (G : Set _) := by
    intro l hl m hm h; ext z; rw [hf l hl z, hf m hm z,h]
  have eqG : ∑ l ∈ G, (lineOccupancy P l:ℝ) = ∑ g ∈ G.image f, ((coordinates P g).card:ℝ) := by
    rw [sum_image hinj]; apply sum_congr rfl; intro l hl
    rw [coordinates_card]; simp only [lineOccupancy]; congr 2; ext z; simp [hf l hl z]
  have hcard : ((G.image f).card:ℝ) ≤ U.card := by exact_mod_cast card_image_le.trans (card_le_card (filter_subset _ U))
  have H := graphs_incidence_bound P (G.image f)
  have hGrid : (∑ l ∈ G, (lineOccupancy P l:ℝ)) ≤
      32*P.card + 9*(P.card:ℝ)^(2/3:ℝ)*(U.card:ℝ)^(2/3:ℝ) + U.card := by rw [eqG]; exact H.trans (by gcongr)
  have split : (∑ l ∈ V, (lineOccupancy P l:ℝ)) + ∑ l ∈ G, (lineOccupancy P l:ℝ) = ∑ l ∈ U, (lineOccupancy P l:ℝ) :=
    sum_filter_add_sum_filter_not U _ _
  have prod : 0 ≤ (P.card:ℝ)^(2/3:ℝ)*(U.card:ℝ)^(2/3:ℝ) := by positivity
  nlinarith only [vert,hGrid,split,prod,Nat.cast_nonneg (α := ℝ) P.card,Nat.cast_nonneg (α := ℝ) U.card]

end
end ErdosPinnedDistances
