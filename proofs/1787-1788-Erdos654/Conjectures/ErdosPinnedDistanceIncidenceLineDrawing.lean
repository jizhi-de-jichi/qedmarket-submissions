import Conjectures.ErdosPinnedDistanceIncidenceCrossing

/-! Consecutive-site drawing for the incidence graph of ordinary nonvertical lines. -/

namespace ErdosPinnedDistances.LineDrawing
open Finset Crossing
noncomputable section
open Classical

abbrev Line := ℝ × ℝ
abbrev Edge := Σ _ : Line, ℝ

def value (l : Line) (x : ℝ) := l.1*x+l.2

def coordinates (P : Finset E) (l : Line) :=
  (P.filter fun z => z 1 = value l (z 0)).image fun z => z 0

private theorem point_eq {z : E} {l : Line} (h : z 1 = value l (z 0)) : pt2 (z 0) (value l (z 0)) = z :=
  PiLp.ext (by intro i; fin_cases i; exact rfl; exact h.symm)

theorem mem_coordinates {P : Finset E} {l : Line} {u : ℝ} :
    u ∈ coordinates P l ↔ pt2 u (value l u) ∈ P := by
  constructor
  · intro h; obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    rw [point_eq (mem_filter.mp hz).2]; exact (mem_filter.mp hz).1
  · intro h; exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem coordinates_card (P : Finset E) (l : Line) :
    (coordinates P l).card = (P.filter fun z => z 1 = value l (z 0)).card := by
  apply card_image_iff.mpr; intro z hz w hw h
  rw [← point_eq (mem_filter.mp hz).2,← point_eq (mem_filter.mp hw).2]
  change z 0 = w 0 at h; rw [h]

private def rightOf (S : Finset ℝ) (u : ℝ) := S.filter (u < ·)
private def eligible (S : Finset ℝ) := S.filter fun u => (rightOf S u).Nonempty
private def successor (S : Finset ℝ) (u : ℝ) := if h : (rightOf S u).Nonempty then (rightOf S u).min' h else u
private theorem next_mem {S : Finset ℝ} {u : ℝ} (h : (rightOf S u).Nonempty) :
    successor S u ∈ S ∧ u < successor S u := by
  simpa only [successor,dite_eq_left h] using mem_filter.mp ((rightOf S u).min'_mem h)
private theorem next_le {S : Finset ℝ} {u v : ℝ} (hv : v ∈ S) (huv : u<v) : successor S u ≤ v := by
  have hv' : v ∈ rightOf S u := mem_filter.mpr ⟨hv,huv⟩
  simp only [successor,dite_eq_left (show (rightOf S u).Nonempty from ⟨v,hv'⟩)]
  exact min'_le _ _ hv'

private theorem card_le_eligible (S : Finset ℝ) : S.card ≤ (eligible S).card + 1 := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  · have hs : S ⊆ insert (S.max' h) (eligible S) := by
      intro u hu
      rcases (S.le_max' _ hu).eq_or_lt with he | hl
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hu,S.max' h,mem_filter.mpr ⟨S.max'_mem _,hl⟩⟩))
    exact (card_le_card hs).trans (card_insert_le ..)

def edges (P : Finset E) (L : Finset Line) : Finset Edge := L.sigma fun l => eligible (coordinates P l)

def arc (P : Finset E) (e : Edge) : Arc := ⟨e.2,successor (coordinates P e.1) e.2,value e.1⟩

theorem count_edges (P : Finset E) (L : Finset Line) :
    ∑ l ∈ L, (coordinates P l).card ≤ (edges P L).card + L.card := by
  calc
    _ ≤ ∑ l ∈ L, ((eligible (coordinates P l)).card+1) := sum_le_sum fun l _ => card_le_eligible _
    _ = _ := by simp [edges,card_sigma,sum_add_distrib]

private theorem edge_data {P : Finset E} {L : Finset Line} {e : Edge} (he : e ∈ edges P L) :
    e.1 ∈ L ∧ e.2 ∈ coordinates P e.1 ∧ successor (coordinates P e.1) e.2 ∈ coordinates P e.1 ∧
      e.2 < successor (coordinates P e.1) e.2 := by
  obtain ⟨h,h'⟩ := mem_sigma.mp he
  exact ⟨h,(mem_filter.mp h').1,next_mem (mem_filter.mp h').2⟩

private theorem line_unique {l m : Line} {x y : ℝ} (hx : value l x = value m x) (hy : value l y = value m y)
    (hxy : x ≠ y) : l = m := by
  unfold value at hx hy
  have H : (l.1-m.1)*(x-y) = 0 := by linear_combination hx-hy
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hxy))
  exact Prod.ext hs (by rw [hs] at hx; linarith)

/-- Two open consecutive intervals on a fixed line can meet only if their edges agree. -/
private theorem edge_unique {P : Finset E} {L : Finset Line} {a b : Edge}
    (ha : a ∈ edges P L) (hb : b ∈ edges P L) (hl : a.1=b.1) {u : ℝ}
    (hu : u ∈ Set.Ioo (arc P a).l (arc P a).r) (hv : u ∈ Set.Ioo (arc P b).l (arc P b).r) : a=b := by
  obtain ⟨l,x⟩ := a; obtain ⟨m,y⟩ := b; dsimp at hl; subst m
  change x<u ∧ u<successor (coordinates P l) x at hu
  change y<u ∧ u<successor (coordinates P l) y at hv
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim ((hv.1.trans hu.2).not_ge (next_le (edge_data hb).2.1 h))
  · subst y; rfl
  · exact False.elim ((hu.1.trans hv.2).not_ge (next_le (edge_data ha).2.1 h))

private theorem different_lines {P : Finset E} {L : Finset Line} {a b : Edge}
    (ha : a ∈ edges P L) (hb : b ∈ edges P L) (hne : a ≠ b) (h : (arc P a).Crosses (arc P b)) : a.1 ≠ b.1 := by
  obtain ⟨u,hu,hv,_⟩ := h; exact fun hl => hne (edge_unique ha hb hl hu hv)

private theorem no_adjacent_crossing (P : Finset E) (L : Finset Line) : crossAdj (edges P L) (arc P) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr; intro ab hab
  obtain ⟨hA,hs⟩ := mem_filter.mp hab
  simp only [crossAll,mem_filter] at hA
  obtain ⟨ha,hne,h⟩ := hA
  obtain ⟨u,hu,hv,he⟩ := h
  have hl := different_lines (mem_product.mp ha).1 (mem_product.mp ha).2 hne ⟨u,hu,hv,he⟩
  rcases hs with h | h | h | h
  all_goals
    have hx := congrArg (fun z : E => z 0) h
    have hy := congrArg (fun z : E => z 1) h
    simp only [Arc.left,Arc.right,pt2_zero,pt2_one] at hx hy
    rw [← hx] at hy
    exact hl (line_unique he hy (by first | exact hu.1.ne' | exact hu.2.ne))

private theorem crossings_bound (P : Finset E) (L : Finset Line) :
    (crossDisj (edges P L) (arc P)).card ≤ L.card^2 := by
  let A := edges P L
  let X := crossAll A (arc P)
  have get {ab : Edge × Edge} (h : ab ∈ X) : ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 ≠ ab.2 ∧ (arc P ab.1).Crosses (arc P ab.2) := by
    simp only [X,crossAll,mem_filter] at h
    obtain ⟨hm,hn,hc⟩ := h; exact ⟨(mem_product.mp hm).1,(mem_product.mp hm).2,hn,hc⟩
  calc
    _ ≤ X.card := card_le_card (filter_subset ..)
    _ ≤ (L ×ˢ L).card := by
      apply card_le_card_of_injOn (fun ab : Edge × Edge => (ab.1.1,ab.2.1))
      · intro ab h; exact mem_product.mpr ⟨(edge_data (get h).1).1,(edge_data (get h).2.1).1⟩
      · intro ab h cd h' he
        obtain ⟨ha,hb,hne,hc⟩ := get h
        obtain ⟨hd,hf,_,hc'⟩ := get h'
        obtain ⟨u,hu,hv,he₁⟩ := hc; obtain ⟨v,hu',hv',he₂⟩ := hc'
        have h₁ : ab.1.1 = cd.1.1 := congrArg Prod.fst he
        have h₂ : ab.2.1 = cd.2.1 := congrArg Prod.snd he
        change value cd.1.1 v = value cd.2.1 v at he₂
        rw [← h₁,← h₂] at he₂
        have huv : u=v := by
          by_contra hn
          exact different_lines ha hb hne ⟨u,hu,hv,he₁⟩ (line_unique he₁ he₂ hn)
        subst v
        exact Prod.ext (edge_unique ha hd h₁ hu hu') (edge_unique hb hf h₂ hv hv')
    _ = _ := by simp [pow_two]

/-- Crossing-lemma estimate with a free sampling probability. -/
theorem line_edges_bound (P : Finset E) (L : Finset Line) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/4) :
    ((edges P L).card : ℝ) ≤ 8*P.card/p + p^2*(L.card:ℝ)^2 := by
  let A := edges P L
  apply (crossing_lemma P A (arc P) ?_ ?_ ?_ ?_ ?_ hp hp').trans
  · gcongr; exact_mod_cast crossings_bound P L
  · intro a ha; exact ⟨(edge_data ha).2.2.2,by unfold arc value; fun_prop⟩
  · intro a ha; exact ⟨mem_coordinates.mp (edge_data ha).2.1,mem_coordinates.mp (edge_data ha).2.2.1⟩
  · intro a ha z hz h
    obtain ⟨⟨h₁,h₂⟩,he⟩ := h
    have hz' : z 0 ∈ coordinates P a.1 := mem_coordinates.mpr ((point_eq he).symm ▸ hz)
    exact h₂.not_ge (next_le hz' h₁)
  · intro a ha b _ h₁ h₂
    have h₀ := congrArg (fun z : E => z 0) h₁
    have h₃ := congrArg (fun z : E => z 1) h₁
    have h₄ := congrArg (fun z : E => z 0) h₂
    have h₅ := congrArg (fun z : E => z 1) h₂
    simp only [Arc.left,Arc.right,pt2_zero,pt2_one] at h₀ h₃ h₄ h₅
    rw [← h₀] at h₃; rw [← h₄] at h₅
    have H := line_unique h₃ h₅ (edge_data ha).2.2.2.ne
    obtain ⟨l,x⟩ := a; obtain ⟨m,y⟩ := b
    change l=m at H; subst m; change x=y at h₀; subst y; rfl
  · rw [show crossAdj A (arc P) = ∅ from no_adjacent_crossing P L]; simp

end
end ErdosPinnedDistances.LineDrawing
