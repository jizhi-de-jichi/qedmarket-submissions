import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! The adjacent-ray bound in Appendix B. Each pair of positive rays in consecutive
directions supplies disjoint sums in the Cartesian product of the two sumsets. -/

namespace ErdosPinnedDistances
open Finset
open scoped Pointwise BigOperators
noncomputable section
open Classical

private theorem ray_sum_wedge {a b x y : ℝ} (hab : a < b) (hx : 0 < x) (hy : 0 < y) :
    a*(x+y) < a*x+b*y ∧ a*x+b*y < b*(x+y) := by
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hab) hy]
  · nlinarith [mul_pos (sub_pos.mpr hab) hx]

private theorem ray_sum_unique {a b x y u v : ℝ} (hab : a ≠ b)
    (h₀ : x+y = u+v) (h₁ : a*x+b*y = a*u+b*v) : x = u ∧ y = v := by
  have h : (a-b)*(x-u) = 0 := by
    linear_combination h₁ - b*h₀
  have e := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab))
  exact ⟨e,by linarith⟩

/-- Counts sums from consecutive rays with increasing slopes. The sets on each ray
are represented by their positive first coordinates in a Cartesian product. -/
theorem adjacent_ray_sum_bound {k : ℕ} (slope : Fin (k+1) → ℝ) (hsl : StrictMono slope)
    (B : Fin (k+1) → Finset ℝ) (U V : Finset ℝ)
    (hB : ∀ i, ∀ x ∈ B i, 0 < x ∧ x ∈ U ∧ slope i*x ∈ V) :
    ∑ i : Fin k, (B i.castSucc).card * (B i.succ).card ≤ (U+U).card * (V+V).card := by
  let choices (i : Fin k) := B i.castSucc ×ˢ B i.succ
  let F (q : Σ _ : Fin k, ℝ × ℝ) : ℝ × ℝ :=
    (q.2.1 + q.2.2, slope q.1.castSucc*q.2.1 + slope q.1.succ*q.2.2)
  have wedges (q : Σ _ : Fin k, ℝ × ℝ) (hq : q ∈ univ.sigma choices) :
      0 < (F q).1 ∧ slope q.1.castSucc * (F q).1 < (F q).2 ∧
        (F q).2 < slope q.1.succ * (F q).1 := by
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_sigma.mp hq).2
    obtain ⟨hxp,_⟩ := hB _ _ hx
    obtain ⟨hyp,_⟩ := hB _ _ hy
    exact ⟨add_pos hxp hyp, ray_sum_wedge (hsl q.1.castSucc_lt_succ) hxp hyp⟩
  have sep (q r : Σ _ : Fin k, ℝ × ℝ) (hq : q ∈ univ.sigma choices) (hr : r ∈ univ.sigma choices)
      (hqr : q.1 < r.1) : F q ≠ F r := by
    intro e
    obtain ⟨hx,_,hy⟩ := wedges q hq
    have hle : q.1.succ ≤ r.1.castSucc := by exact hqr
    have hl := mul_le_mul_of_nonneg_right (hsl.monotone hle) hx.le
    rw [e] at hy hl
    exact (wedges r hr).2.1.not_ge (hy.trans_le hl).le
  have maps : Set.MapsTo F (univ.sigma choices) (((U+U) ×ˢ (V+V) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    intro q hq
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_sigma.mp hq).2
    obtain ⟨_,hxU,hxV⟩ := hB _ _ hx
    obtain ⟨_,hyU,hyV⟩ := hB _ _ hy
    exact mem_product.mpr ⟨add_mem_add hxU hyU,add_mem_add hxV hyV⟩
  have hinj : Set.InjOn F (univ.sigma choices) := by
    rintro ⟨i,x,y⟩ hq ⟨j,u,v⟩ hr h
    have hij : i = j := by
      rcases lt_trichotomy i j with hlt | he | hgt
      · exact False.elim (sep _ _ hq hr hlt h)
      · exact he
      · exact False.elim (sep _ _ hr hq hgt h.symm)
    subst j
    have h₀ := congrArg Prod.fst h
    have h₁ := congrArg Prod.snd h
    obtain ⟨rfl,rfl⟩ := ray_sum_unique (hsl i.castSucc_lt_succ).ne h₀ h₁
    rfl
  simpa only [card_sigma,choices,card_product] using card_le_card_of_injOn F maps hinj

/-- Consequently a Cartesian product with small coordinate sumsets contains only boundedly
many rich rays in any fixed quadrant. -/
theorem rich_ray_count_bound {k t : ℕ} (slope : Fin (k+1) → ℝ) (hsl : StrictMono slope)
    (B : Fin (k+1) → Finset ℝ) (U V : Finset ℝ)
    (hB : ∀ i, ∀ x ∈ B i, 0 < x ∧ x ∈ U ∧ slope i*x ∈ V)
    (ht : ∀ i, t ≤ (B i).card) :
    k * t^2 ≤ (U+U).card * (V+V).card := by
  calc
    _ = ∑ _i : Fin k, t*t := by simp [sq]
    _ ≤ ∑ i : Fin k, (B i.castSucc).card * (B i.succ).card :=
      sum_le_sum fun i _ => Nat.mul_le_mul (ht _) (ht _)
    _ ≤ _ := adjacent_ray_sum_bound slope hsl B U V hB


private theorem sorted_positive_rays (slopes U V : Finset ℝ) (t : ℕ) (rays : ℝ → Finset ℝ)
    (hr : ∀ s ∈ slopes, ∀ x ∈ rays s, 0 < x ∧ x ∈ U ∧ s*x ∈ V)
    (ht : ∀ s ∈ slopes, t ≤ (rays s).card) :
    slopes.card*t^2 ≤ t^2 + (U+U).card*(V+V).card := by
  cases h : slopes.card with
  | zero => simp
  | succ k =>
    let f := slopes.orderEmbOfFin h
    have H := rich_ray_count_bound f f.strictMono (fun i => rays (f i)) U V
      (fun i => hr _ (slopes.orderEmbOfFin_mem h i))
      (fun i => ht _ (slopes.orderEmbOfFin_mem h i))
    rw [Nat.succ_mul]
    omega

/-- For arbitrary lines in the whole Cartesian product, a line with at least 2t+1
sites has t sites with positive or with negative abscissa. Count both orientations.
Neither quadrant choices nor an angular ordering are hypotheses of this bound. -/
theorem cartesian_rich_lines_bound (slopes U V : Finset ℝ) (t : ℕ)
    (hrich : ∀ s ∈ slopes, 2*t+1 ≤ (U.filter (fun x => s*x ∈ V)).card) :
    slopes.card*t^2 ≤ 2*t^2 + 2*(U+U).card*(V+V).card := by
  let R := fun (s : ℝ) => U.filter (fun x => s*x ∈ V)
  let pos := fun s => (R s).filter (fun x => 0 < x)
  let neg := fun s => (R s).filter (fun x => x < 0)
  let S := slopes.filter (fun s => t ≤ (pos s).card)
  have pos_rows (s : ℝ) (_ : s ∈ S) (x : ℝ) (hx : x ∈ pos s) :
      0 < x ∧ x ∈ U ∧ s*x ∈ V := by
    simpa only [pos,R,mem_filter,and_assoc,and_left_comm,and_comm] using hx
  have hp := sorted_positive_rays S U V t pos pos_rows (fun _ hs => (mem_filter.mp hs).2)
  have neg_rich (s : ℝ) (hs : s ∈ slopes \ S) : t ≤ (neg s).card := by
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hs
    have small : (pos s).card < t := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hs,h⟩))
    have cover : R s ⊆ (pos s ∪ neg s) ∪ {0} := by
      intro x hx
      rcases lt_trichotomy 0 x with hx' | h | hx'
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hx'⟩))
      · exact mem_union_right _ (mem_singleton.mpr h.symm)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hx'⟩))
    have hc := (card_le_card cover).trans (card_union_le _ _)
    rw [card_singleton] at hc
    have hpn := card_union_le (pos s) (neg s)
    have hfull : 2*t+1 ≤ (R s).card := hrich s hs
    omega
  let reflected := fun s => -(neg s)
  have hn := sorted_positive_rays (slopes \ S) (-U) (-V) t reflected (by
    intro s _ x hx
    have hx' : -x ∈ neg s := by simpa [reflected] using hx
    obtain ⟨⟨hU,hV⟩,hx₀⟩ := (show (-x ∈ U ∧ s*(-x) ∈ V) ∧ -x < 0 by
      simpa [neg,R] using hx')
    exact ⟨by linarith,by simpa using hU,by simpa using hV⟩) (by
      intro s hs
      simpa [reflected] using neg_rich s hs)
  have hsum (A : Finset ℝ) : -A + -A = -(A+A) := by rw [neg_add_rev]
  simp only [hsum,card_neg] at hn
  have hsplit : (slopes \ S).card + S.card = slopes.card := card_sdiff_add_card_eq_card (filter_subset ..)
  rw [← hsplit,add_mul,mul_assoc 2]
  omega


/-- For source coordinates measured from the lines' intersection, target projections
are affine with a common offset. An overlap on a target forces a rich line with slope
a/b, and the sumsets bound the total number of distinct such slopes. -/
theorem projected_slopes_bound {ι : Type*} (J : Finset ι) (U V : Finset ℝ)
    (a b o : ι → ℝ) (t : ℕ) (hb : ∀ j ∈ J, b j ≠ 0)
    (hits : ∀ j ∈ J, 2*t+1 ≤ ((U.image (fun x => o j+a j*x)) ∩
      (V.image (fun y => o j+b j*y))).card) :
    (J.image (fun j => a j/b j)).card*t^2 ≤ 2*t^2+2*(U+U).card*(V+V).card := by
  apply cartesian_rich_lines_bound
  intro s hs
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  refine (hits j hj).trans ?_
  let T := U.filter (fun x => a j/b j*x ∈ V)
  have cover : (U.image (fun x => o j+a j*x)) ∩ (V.image (fun y => o j+b j*y)) ⊆
      T.image (fun x => o j+a j*x) := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_inter.mp hz
    obtain ⟨x,hx,e⟩ := mem_image.mp hx
    obtain ⟨y,hy,d⟩ := mem_image.mp hy
    have hxy : a j/b j*x = y := by
      field_simp [hb j hj]
      linarith
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hxy ▸ hy⟩,e⟩
  exact (card_le_card cover).trans card_image_le

/-- Nonparallel source directions make the ratio of scalar projections distinguish
target orientations. A direction is represented by either of its two nonzero vectors. -/
theorem projection_ratio_distinguishes {u v w x : ℝ × ℝ}
    (sources : u.1*v.2-u.2*v.1 ≠ 0)
    (wden : v.1*w.1 + v.2*w.2 ≠ 0) (xden : v.1*x.1 + v.2*x.2 ≠ 0)
    (hsame : (u.1*w.1+u.2*w.2)/(v.1*w.1+v.2*w.2) =
      (u.1*x.1+u.2*x.2)/(v.1*x.1+v.2*x.2)) :
    w.1*x.2-w.2*x.1 = 0 := by
  have e := (div_eq_div_iff wden xden).mp hsame
  have h : (u.1*v.2-u.2*v.1)*(w.1*x.2-w.2*x.1) = 0 := by
    linear_combination e
  exact (mul_eq_zero.mp h).resolve_left sources

end
end ErdosPinnedDistances
