import Mathlib

/-!
# Crossing lemma for x-monotone arcs

Adapted from `hongjin-he/erdos-lean`, commit `efede9693a3192e324bc092e5510f16a2aff1804`,
under Apache License 2.0. The original modules are `ErdosLean/Erdos956Upper/Defs.lean`
(arc definitions), `Parts/ArcOrder.lean`, `Parts/PlanarBound.lean`, `Parts/SubsetAverage.lean`,
and `Parts/CrossingLemma.lean`. This copy combines those sections under one project namespace
and omits the unrelated convex-body definitions. The upstream license is included below.
-/

namespace ErdosPinnedDistances.Crossing

abbrev E := EuclideanSpace ℝ (Fin 2)
noncomputable section

def pt2 (x y : ℝ) : E := !₂[x, y]

@[simp] theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := rfl
@[simp] theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := rfl

structure Arc where
  l : ℝ
  r : ℝ
  f : ℝ → ℝ

namespace Arc

/-- Well-formedness: `l < r` and `f` continuous on `[l, r]`. -/
def Valid (a : Arc) : Prop := a.l < a.r ∧ ContinuousOn a.f (Set.Icc a.l a.r)

/-- Left endpoint `(l, f l)`. -/
def left (a : Arc) : E := pt2 a.l (a.f a.l)

/-- Right endpoint `(r, f r)`. -/
def right (a : Arc) : E := pt2 a.r (a.f a.r)

/-- Two arcs cross if they share a point interior to both. -/
def Crosses (a b : Arc) : Prop :=
  ∃ x, x ∈ Set.Ioo a.l a.r ∧ x ∈ Set.Ioo b.l b.r ∧ a.f x = b.f x

/-- The point `z` is not an interior point of the arc. -/
def Avoids (a : Arc) (z : E) : Prop := ¬ (z 0 ∈ Set.Ioo a.l a.r ∧ z 1 = a.f (z 0))

/-- The arcs share an endpoint. -/
def ShareEnd (a b : Arc) : Prop :=
  a.left = b.left ∨ a.left = b.right ∨ a.right = b.left ∨ a.right = b.right

end Arc

/-- Ordered crossing pairs of distinct edges. -/
def crossAll {ι : Type*} (A : Finset ι) (arc : ι → Arc) : Finset (ι × ι) := by
  classical
  exact (A ×ˢ A).filter fun q => q.1 ≠ q.2 ∧ (arc q.1).Crosses (arc q.2)

/-- Ordered crossing pairs of edges sharing an endpoint. -/
def crossAdj {ι : Type*} (A : Finset ι) (arc : ι → Arc) : Finset (ι × ι) := by
  classical
  exact (crossAll A arc).filter fun q => (arc q.1).ShareEnd (arc q.2)

/-- Ordered crossing pairs of edges with four distinct endpoints. -/
def crossDisj {ι : Type*} (A : Finset ι) (arc : ι → Arc) : Finset (ι × ι) := by
  classical
  exact (crossAll A arc).filter fun q => ¬ (arc q.1).ShareEnd (arc q.2)


end
end ErdosPinnedDistances.Crossing

/-!
# Erdős #956 upper bound — P10: vertical order of non-crossing arcs

On the common open interval of two valid non-crossing arcs the sign of `a.f - b.f` is constant (intermediate value theorem).
-/

namespace ErdosPinnedDistances.Crossing

open Metric

theorem Arc.lt_of_lt_of_not_crosses {a b : Arc} (ha : a.Valid) (hb : b.Valid)
    (hnc : ¬ a.Crosses b) {x y : ℝ} (hxa : x ∈ Set.Ioo a.l a.r) (hxb : x ∈ Set.Ioo b.l b.r)
    (hya : y ∈ Set.Ioo a.l a.r) (hyb : y ∈ Set.Ioo b.l b.r) (hlt : a.f x < b.f x) :
    a.f y < b.f y := by
  by_contra hge
  rw [not_lt] at hge
  have hsa : Set.uIcc x y ⊆ Set.Ioo a.l a.r := Set.OrdConnected.uIcc_subset inferInstance hxa hya
  have hsb : Set.uIcc x y ⊆ Set.Ioo b.l b.r := Set.OrdConnected.uIcc_subset inferInstance hxb hyb
  have hca : ContinuousOn a.f (Set.uIcc x y) :=
    ha.2.mono (hsa.trans Set.Ioo_subset_Icc_self)
  have hcb : ContinuousOn b.f (Set.uIcc x y) :=
    hb.2.mono (hsb.trans Set.Ioo_subset_Icc_self)
  have hc : ContinuousOn (fun t => b.f t - a.f t) (Set.uIcc x y) := hcb.sub hca
  have h0 : (0 : ℝ) ∈ Set.uIcc ((fun t => b.f t - a.f t) x) ((fun t => b.f t - a.f t) y) := by
    simp only
    rw [Set.mem_uIcc]
    right
    constructor <;> linarith
  obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hc h0
  exact hnc ⟨z, hsa hz, hsb hz, by simp only at hz0; linarith⟩

end ErdosPinnedDistances.Crossing

/-!
# Erdős #956 upper bound — P11: non-crossing x-monotone drawings have at most 4v edges

Combinatorial replacement of Euler's formula (no Jordan curve theorem): at a vertex `u` with
right-going arcs ordered from bottom to top, every arc `b` that is not the topmost one has an
immediate upper neighbour `a` (its *successor*).  The *wedge* `(b, a)` is closed by the vertex `z`
of smallest abscissa in the closed region between `b` and `a` (to the right of `u`, up to the
first right end among `a`, `b`).  Nothing lies strictly between `b` and `a` to the left of `z`
(*adjacency*), and from this one shows that `b ↦ (z, [z = right end of a])` is injective.
Topmost arcs are determined by their left endpoint.  Hence `e ≤ 2v + v = 3v ≤ 4v`.
-/

namespace ErdosPinnedDistances.Crossing

open Metric Filter Topology

lemma pb_cwa_Ici {f : ℝ → ℝ} {l r p : ℝ} (hf : ContinuousOn f (Set.Icc l r)) (hlp : l ≤ p)
    (hpr : p < r) : ContinuousWithinAt f (Set.Ici p) p :=
  (hf p ⟨hlp, hpr.le⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsGE hpr) (Set.Icc_subset_Icc_left hlp))

lemma pb_cwa_Iic {f : ℝ → ℝ} {l r p : ℝ} (hf : ContinuousOn f (Set.Icc l r)) (hlp : l < p)
    (hpr : p ≤ r) : ContinuousWithinAt f (Set.Iic p) p :=
  (hf p ⟨hlp.le, hpr⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsLE hlp) (Set.Icc_subset_Icc_right hpr))

lemma pb_exists_right {g h : ℝ → ℝ} {p x : ℝ} (hg : ContinuousWithinAt g (Set.Ici p) p)
    (hh : ContinuousWithinAt h (Set.Ici p) p) (hlt : g p < h p) (hpx : p < x) :
    ∃ y, p < y ∧ y < x ∧ g y < h y := by
  have h1 : ∀ᶠ y in 𝓝[≥] p, g y < h y := Filter.Tendsto.eventually_lt hg hh hlt
  have h2 : ∀ᶠ y in 𝓝[>] p, g y < h y :=
    h1.filter_mono (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have h3 : ∀ᶠ y in 𝓝[>] p, y ∈ Set.Ioo p x := Ioo_mem_nhdsGT hpx
  obtain ⟨y, hy, hy'⟩ := (h2.and h3).exists
  exact ⟨y, hy'.1, hy'.2, hy⟩

lemma pb_exists_left {g h : ℝ → ℝ} {q x : ℝ} (hg : ContinuousWithinAt g (Set.Iic q) q)
    (hh : ContinuousWithinAt h (Set.Iic q) q) (hlt : g q < h q) (hxq : x < q) :
    ∃ y, x < y ∧ y < q ∧ g y < h y := by
  have h1 : ∀ᶠ y in 𝓝[≤] q, g y < h y := Filter.Tendsto.eventually_lt hg hh hlt
  have h2 : ∀ᶠ y in 𝓝[<] q, g y < h y :=
    h1.filter_mono (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
  have h3 : ∀ᶠ y in 𝓝[<] q, y ∈ Set.Ioo x q := Ioo_mem_nhdsLT hxq
  obtain ⟨y, hy, hy'⟩ := (h2.and h3).exists
  exact ⟨y, hy'.1, hy'.2, hy⟩

lemma pb_E_ext {z w : E} (h0 : z 0 = w 0) (h1 : z 1 = w 1) : z = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma pb_left_zero (a : Arc) : a.left 0 = a.l := rfl

theorem planar_bound {ι : Type*} (V : Finset E) (A : Finset ι) (arc : ι → Arc)
    (hvalid : ∀ i ∈ A, (arc i).Valid)
    (hend : ∀ i ∈ A, (arc i).left ∈ V ∧ (arc i).right ∈ V)
    (havoid : ∀ i ∈ A, ∀ z ∈ V, (arc i).Avoids z)
    (hsimple : ∀ i ∈ A, ∀ j ∈ A, (arc i).left = (arc j).left →
      (arc i).right = (arc j).right → i = j)
    (hnc : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ (arc i).Crosses (arc j)) :
    A.card ≤ 4 * V.card := by
  classical
  -- order tools
  have ord : ∀ i ∈ A, ∀ j ∈ A, ∀ x y : ℝ, x ∈ Set.Ioo (arc i).l (arc i).r →
      x ∈ Set.Ioo (arc j).l (arc j).r → y ∈ Set.Ioo (arc i).l (arc i).r →
      y ∈ Set.Ioo (arc j).l (arc j).r → (arc i).f x < (arc j).f x → (arc i).f y < (arc j).f y := by
    intro i hi j hj x y hxi hxj hyi hyj hlt
    by_cases hij : i = j
    · subst hij; exact absurd hlt (lt_irrefl _)
    · exact Arc.lt_of_lt_of_not_crosses (hvalid i hi) (hvalid j hj) (hnc i hi j hj hij)
        hxi hxj hyi hyj hlt
  have sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ x, x ∈ Set.Ioo (arc i).l (arc i).r →
      x ∈ Set.Ioo (arc j).l (arc j).r → (arc i).f x < (arc j).f x ∨ (arc j).f x < (arc i).f x := by
    intro i hi j hj hij x hxi hxj
    exact lt_or_gt_of_ne (fun h => hnc i hi j hj hij ⟨x, hxi, hxj, h⟩)
  have leq : ∀ i j, (arc i).left = (arc j).left →
      (arc i).l = (arc j).l ∧ (arc i).f (arc j).l = (arc j).f (arc j).l := by
    intro i j h
    have h0 : (arc i).l = (arc j).l := congrArg (fun p : E => p 0) h
    have h1 : (arc i).f (arc i).l = (arc j).f (arc j).l := congrArg (fun p : E => p 1) h
    refine ⟨h0, ?_⟩
    calc (arc i).f (arc j).l = (arc i).f (arc i).l := by rw [h0]
      _ = _ := h1
  -- a common abscissa just right of each vertex
  have hxs0 : ∀ u : E, ∃ x : ℝ, ∀ j ∈ A, (arc j).left = u → x ∈ Set.Ioo (arc j).l (arc j).r := by
    intro u
    by_cases hne : (A.filter fun j => (arc j).left = u).Nonempty
    · obtain ⟨j0, hj0, hmin⟩ := (A.filter fun j => (arc j).left = u).exists_min_image
        (fun j => (arc j).r) hne
      obtain ⟨hj0A, hj0u⟩ := Finset.mem_filter.1 hj0
      refine ⟨(u 0 + (arc j0).r) / 2, fun j hj hju => ?_⟩
      have hl : (arc j).l = u 0 := congrArg (fun p : E => p 0) hju
      have hl0 : (arc j0).l = u 0 := congrArg (fun p : E => p 0) hj0u
      have h1 := (hvalid j0 hj0A).1
      have h2 := (hvalid j hj).1
      have h3 : (arc j0).r ≤ (arc j).r := hmin j (Finset.mem_filter.2 ⟨hj, hju⟩)
      constructor <;> linarith
    · exact ⟨0, fun j hj hju => absurd ⟨j, Finset.mem_filter.2 ⟨hj, hju⟩⟩ hne⟩
  choose xs hxs using hxs0
  have hxsb : ∀ b ∈ A, xs (arc b).left ∈ Set.Ioo (arc b).l (arc b).r :=
    fun b hb => hxs _ b hb rfl
  -- `Up b j`: `j` starts at the left end of `b` and lies above `b`
  obtain ⟨Up, hUp⟩ : ∃ P : ι → ι → Prop, ∀ b j, P b j ↔ (j ∈ A ∧ (arc j).left = (arc b).left ∧
      (arc b).f (xs (arc b).left) < (arc j).f (xs (arc b).left)) := ⟨_, fun _ _ => Iff.rfl⟩
  -- the successor (immediate upper neighbour)
  have hsucc0 : ∀ b, ∃ a, (∃ j, Up b j) → Up b a ∧
      ∀ c, Up b c → (arc a).f (xs (arc b).left) ≤ (arc c).f (xs (arc b).left) := by
    intro b
    by_cases h : ∃ j, Up b j
    · obtain ⟨j, hj⟩ := h
      have hne : (A.filter (Up b)).Nonempty :=
        ⟨j, Finset.mem_filter.2 ⟨((hUp b j).1 hj).1, hj⟩⟩
      obtain ⟨a, ha, hmin⟩ := (A.filter (Up b)).exists_min_image
        (fun c => (arc c).f (xs (arc b).left)) hne
      exact ⟨a, fun _ => ⟨(Finset.mem_filter.1 ha).2,
        fun c hc => hmin c (Finset.mem_filter.2 ⟨((hUp b c).1 hc).1, hc⟩)⟩⟩
    · exact ⟨b, fun h' => absurd h' h⟩
  choose sc hsc using hsucc0
  have basic : ∀ b ∈ A, (∃ j, Up b j) →
      sc b ∈ A ∧ sc b ≠ b ∧ (arc (sc b)).l = (arc b).l ∧
      (arc (sc b)).f (arc b).l = (arc b).f (arc b).l ∧
      (arc b).l < (arc b).r ∧ (arc b).l < (arc (sc b)).r := by
    intro b hb hT
    obtain ⟨haA, hal, hlt⟩ := (hUp b (sc b)).1 (hsc b hT).1
    obtain ⟨h0, h1⟩ := leq _ _ hal
    refine ⟨haA, ?_, h0, h1, (hvalid b hb).1, ?_⟩
    · intro h; rw [h] at hlt; exact lt_irrefl _ hlt
    · rw [← h0]; exact (hvalid _ haA).1
  have hscleft : ∀ b, (∃ j, Up b j) → (arc (sc b)).left = (arc b).left :=
    fun b hT => ((hUp b (sc b)).1 (hsc b hT).1).2.1
  have hxsa : ∀ b, (∃ j, Up b j) → xs (arc b).left ∈ Set.Ioo (arc (sc b)).l (arc (sc b)).r :=
    fun b hT => hxs _ _ ((hUp b (sc b)).1 (hsc b hT).1).1 (hscleft b hT)
  have hxsab : ∀ b, (∃ j, Up b j) →
      (arc b).f (xs (arc b).left) < (arc (sc b)).f (xs (arc b).left) :=
    fun b hT => ((hUp b (sc b)).1 (hsc b hT).1).2.2
  -- `b` stays weakly below its successor
  have hbelow : ∀ b ∈ A, (∃ j, Up b j) → ∀ x, (arc b).l < x → x ≤ (arc b).r →
      x ≤ (arc (sc b)).r → (arc b).f x ≤ (arc (sc b)).f x := by
    intro b hb hT x h1 h2 h3
    obtain ⟨haA, -, hal, -, -, -⟩ := basic b hb hT
    by_contra hh
    rw [not_le] at hh
    obtain ⟨y, hy1, hy2, hy3⟩ := pb_exists_left
      (pb_cwa_Iic (hvalid _ haA).2 (by rw [hal]; exact h1) h3)
      (pb_cwa_Iic (hvalid b hb).2 h1 h2) hh h1
    have := ord b hb _ haA _ y (hxsb b hb) (hxsa b hT) ⟨hy1, by linarith⟩
      ⟨by linarith, by linarith⟩ (hxsab b hT)
    linarith
  -- the closing vertex of the wedge
  have hz0 : ∀ b, ∃ z : E, (b ∈ A ∧ ∃ j, Up b j) → z ∈ V ∧ (arc b).l < z 0 ∧
      z 0 ≤ (arc b).r ∧ z 0 ≤ (arc (sc b)).r ∧ (arc b).f (z 0) ≤ z 1 ∧
      z 1 ≤ (arc (sc b)).f (z 0) ∧
      ∀ w ∈ V, (arc b).l < w 0 → w 0 ≤ (arc b).r → w 0 ≤ (arc (sc b)).r →
        (arc b).f (w 0) ≤ w 1 → w 1 ≤ (arc (sc b)).f (w 0) → z 0 ≤ w 0 := by
    intro b
    by_cases hbT : b ∈ A ∧ ∃ j, Up b j
    · obtain ⟨hb, hT⟩ := hbT
      obtain ⟨haA, -, hal, -, hbl, hal'⟩ := basic b hb hT
      have hne : (V.filter (fun w : E => (arc b).l < w 0 ∧ w 0 ≤ (arc b).r ∧
          w 0 ≤ (arc (sc b)).r ∧ (arc b).f (w 0) ≤ w 1 ∧ w 1 ≤ (arc (sc b)).f (w 0))).Nonempty := by
        rcases le_total (arc b).r (arc (sc b)).r with hr | hr
        · refine ⟨(arc b).right, Finset.mem_filter.2 ⟨(hend b hb).2, hbl, le_rfl, hr, le_rfl, ?_⟩⟩
          exact hbelow b hb hT (arc b).r hbl le_rfl hr
        · refine ⟨(arc (sc b)).right,
            Finset.mem_filter.2 ⟨(hend _ haA).2, hal', hr, le_rfl, ?_, le_rfl⟩⟩
          exact hbelow b hb hT (arc (sc b)).r hal' hr le_rfl
      obtain ⟨z, hzR, hzmin⟩ := Finset.exists_min_image _ (fun w : E => w 0) hne
      obtain ⟨hzV, hz1, hz2, hz3, hz4, hz5⟩ := Finset.mem_filter.1 hzR
      exact ⟨z, fun _ => ⟨hzV, hz1, hz2, hz3, hz4, hz5,
        fun w hw h1 h2 h3 h4 h5 => hzmin w (Finset.mem_filter.2 ⟨hw, h1, h2, h3, h4, h5⟩)⟩⟩
    · exact ⟨0, fun h => absurd h hbT⟩
  choose z hz using hz0
  -- adjacency: nothing lies strictly between `b` and its successor left of `z b`
  have hadj : ∀ b ∈ A, (∃ j, Up b j) → ∀ c ∈ A, ∀ x, (arc b).l < x → x < z b 0 →
      x ∈ Set.Ioo (arc c).l (arc c).r → (arc b).f x < (arc c).f x →
      (arc c).f x < (arc (sc b)).f x → False := by
    intro b hb hT c hc x hbx hxz hxc h1 h2
    obtain ⟨haA, -, hal, haf, hbl, hal'⟩ := basic b hb hT
    obtain ⟨hzV, hz1, hz2, hz3, hz4, hz5, hzmin⟩ := hz b ⟨hb, hT⟩
    have hxb : x ∈ Set.Ioo (arc b).l (arc b).r := ⟨hbx, by linarith⟩
    have hxa : x ∈ Set.Ioo (arc (sc b)).l (arc (sc b)).r := ⟨by linarith, by linarith⟩
    have hcr := (hvalid c hc).1
    have hxc1 := hxc.1
    have hxc2 := hxc.2
    have hxb2 := hxb.2
    have hxa2 := hxa.2
    rcases lt_or_ge (arc b).l (arc c).l with hcl | hcl
    · have hA : (arc b).f (arc c).l ≤ (arc c).f (arc c).l := by
        by_contra hh
        rw [not_le] at hh
        obtain ⟨y, hy1, hy2, hy3⟩ := pb_exists_right (pb_cwa_Ici (hvalid c hc).2 le_rfl hcr)
          (pb_cwa_Ici (hvalid b hb).2 hcl.le (by linarith)) hh hxc1
        have := ord c hc b hb y x ⟨hy1, by linarith⟩ ⟨by linarith, by linarith⟩ hxc hxb hy3
        linarith
      have hB : (arc c).f (arc c).l ≤ (arc (sc b)).f (arc c).l := by
        by_contra hh
        rw [not_le] at hh
        obtain ⟨y, hy1, hy2, hy3⟩ := pb_exists_right
          (pb_cwa_Ici (hvalid _ haA).2 (by linarith) (by linarith))
          (pb_cwa_Ici (hvalid c hc).2 le_rfl hcr) hh hxc1
        have := ord _ haA c hc y x ⟨by linarith, by linarith⟩ ⟨hy1, by linarith⟩ hxa hxc hy3
        linarith
      have hm : z b 0 ≤ (arc c).l := hzmin (arc c).left (hend c hc).1 hcl
        (by rw [pb_left_zero]; linarith) (by rw [pb_left_zero]; linarith) hA hB
      linarith
    · have hcu : (arc b).l < (arc c).r := hbx.trans hxc2
      rcases lt_trichotomy ((arc c).f (arc b).l) ((arc b).f (arc b).l) with hlt | heq | hgt
      · obtain ⟨y, hy1, hy2, hy3⟩ := pb_exists_right (pb_cwa_Ici (hvalid c hc).2 hcl hcu)
          (pb_cwa_Ici (hvalid b hb).2 le_rfl hbl) hlt hbx
        have := ord c hc b hb y x ⟨by linarith, by linarith⟩ ⟨hy1, by linarith⟩ hxc hxb hy3
        linarith
      · rcases lt_or_eq_of_le hcl with hcl' | hcl'
        · exact havoid c hc _ (hend b hb).1 ⟨⟨hcl', hcu⟩, heq.symm⟩
        · have hcleft : (arc c).left = (arc b).left := by
            apply pb_E_ext hcl'
            show (arc c).f (arc c).l = (arc b).f (arc b).l
            rw [hcl']
            exact heq
          have hxsc := hxs _ c hc hcleft
          have hup : Up b c :=
            (hUp b c).2 ⟨hc, hcleft, ord b hb c hc x _ hxb hxc (hxsb b hb) hxsc h1⟩
          have hle := (hsc b hT).2 c hup
          have := ord c hc (sc b) haA x _ hxc hxa hxsc (hxsa b hT) h2
          linarith
      · have hgt' : (arc (sc b)).f (arc b).l < (arc c).f (arc b).l := by rw [haf]; exact hgt
        obtain ⟨y, hy1, hy2, hy3⟩ := pb_exists_right
          (pb_cwa_Ici (hvalid _ haA).2 hal.le hal') (pb_cwa_Ici (hvalid c hc).2 hcl hcu) hgt' hbx
        have := ord _ haA c hc y x ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hxa hxc hy3
        linarith
  -- an arc ending near `z b` cannot lie above `b` there (unless above the successor)
  have hLB : ∀ b ∈ A, (∃ j, Up b j) → ∀ c ∈ A, (arc c).l < z b 0 → z b 0 ≤ (arc c).r →
      (arc c).f (z b 0) < (arc (sc b)).f (z b 0) → ∀ y, (arc b).l < y → (arc c).l < y →
      y < z b 0 → (arc b).f y < (arc c).f y → False := by
    intro b hb hT c hc hcz hzc hlt y hby hcy hyz hbc
    obtain ⟨haA, -, hal, haf, hbl, hal'⟩ := basic b hb hT
    obtain ⟨hzV, hz1, hz2, hz3, hz4, hz5, hzmin⟩ := hz b ⟨hb, hT⟩
    obtain ⟨y', hy1, hy2, hy3⟩ := pb_exists_left (pb_cwa_Iic (hvalid c hc).2 hcz hzc)
      (pb_cwa_Iic (hvalid _ haA).2 (by linarith) hz3) hlt hyz
    have := ord b hb c hc y y' ⟨hby, by linarith⟩ ⟨hcy, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hbc
    exact hadj b hb hT c hc y' (by linarith) hy2 ⟨by linarith, by linarith⟩ this hy3
  have hLA : ∀ b ∈ A, (∃ j, Up b j) → ∀ c ∈ A, (arc c).l < z b 0 → z b 0 ≤ (arc c).r →
      (arc b).f (z b 0) < (arc c).f (z b 0) → ∀ y, (arc b).l < y → (arc c).l < y →
      y < z b 0 → (arc c).f y < (arc (sc b)).f y → False := by
    intro b hb hT c hc hcz hzc hlt y hby hcy hyz hca
    obtain ⟨haA, -, hal, haf, hbl, hal'⟩ := basic b hb hT
    obtain ⟨hzV, hz1, hz2, hz3, hz4, hz5, hzmin⟩ := hz b ⟨hb, hT⟩
    obtain ⟨y', hy1, hy2, hy3⟩ := pb_exists_left (pb_cwa_Iic (hvalid b hb).2 hz1 hz2)
      (pb_cwa_Iic (hvalid c hc).2 hcz hzc) hlt hyz
    have := ord c hc _ haA y y' ⟨hcy, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hca
    exact hadj b hb hT c hc y' (by linarith) hy2 ⟨by linarith, by linarith⟩ hy3 this
  -- position of `z b`
  have hzA : ∀ b ∈ A, (∃ j, Up b j) → z b ≠ (arc (sc b)).right →
      z b 1 < (arc (sc b)).f (z b 0) := by
    intro b hb hT hne
    obtain ⟨haA, -, hal, haf, hbl, hal'⟩ := basic b hb hT
    obtain ⟨hzV, hz1, hz2, hz3, hz4, hz5, hzmin⟩ := hz b ⟨hb, hT⟩
    rcases lt_or_eq_of_le hz5 with h | h
    · exact h
    · exfalso
      rcases lt_or_eq_of_le hz3 with h' | h'
      · exact havoid _ haA _ hzV ⟨⟨by linarith, h'⟩, h⟩
      · apply hne
        apply pb_E_ext h'
        show z b 1 = (arc (sc b)).f (arc (sc b)).r
        rw [h, h']
  have hzB : ∀ b ∈ A, (∃ j, Up b j) → z b ≠ (arc b).right →
      (arc b).f (z b 0) < z b 1 := by
    intro b hb hT hne
    obtain ⟨hzV, hz1, hz2, hz3, hz4, hz5, hzmin⟩ := hz b ⟨hb, hT⟩
    rcases lt_or_eq_of_le hz4 with h | h
    · exact h
    · exfalso
      rcases lt_or_eq_of_le hz2 with h' | h'
      · exact havoid b hb _ hzV ⟨⟨hz1, h'⟩, h.symm⟩
      · apply hne
        apply pb_E_ext h'
        show z b 1 = (arc b).f (arc b).r
        rw [← h, h']
  have hzAB : ∀ b ∈ A, (∃ j, Up b j) → z b = (arc (sc b)).right → z b ≠ (arc b).right := by
    intro b hb hT h1 h2
    obtain ⟨haA, hne, -⟩ := basic b hb hT
    exact hne (hsimple _ haA b hb (hscleft b hT) (h1.symm.trans h2))
  -- counting
  have hcard := Finset.card_filter_add_card_filter_not (s := A) (fun b => ∃ j, Up b j)
  have hTc : (A.filter fun b => ∃ j, Up b j).card ≤ (V ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn (fun b => (z b, decide (z b = (arc (sc b)).right)))
    · intro b hb
      obtain ⟨hbA, hT⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨(hz b ⟨hbA, hT⟩).1, Finset.mem_univ _⟩)
    · intro b hb b' hb' heq
      obtain ⟨hbA, hT⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      obtain ⟨hbA', hT'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb')
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hzz, hdec⟩ := heq
      have hiff := decide_eq_decide.1 hdec
      obtain ⟨haA, -, hal, haf, hbl, hal'⟩ := basic b hbA hT
      obtain ⟨haA', -, hal2, haf2, hbl2, hal2'⟩ := basic b' hbA' hT'
      obtain ⟨hzV, hz1, hz2, hz3, hz4, hz5, -⟩ := hz b ⟨hbA, hT⟩
      obtain ⟨hzV', hz1', hz2', hz3', hz4', hz5', -⟩ := hz b' ⟨hbA', hT'⟩
      have e0 : z b' 0 = z b 0 := by rw [hzz]
      have e1 : z b' 1 = z b 1 := by rw [hzz]
      rw [e0, e1] at hz4' hz5'
      rw [e0] at hz1' hz2' hz3'
      by_cases hAr : z b = (arc (sc b)).right
      · have hAr' : z b' = (arc (sc b')).right := hiff.1 hAr
        have f0 : z b 0 = (arc (sc b)).r := congrArg (fun p : E => p 0) hAr
        have f1 : z b 1 = (arc (sc b)).f (arc (sc b)).r := congrArg (fun p : E => p 1) hAr
        have f0' : z b' 0 = (arc (sc b')).r := congrArg (fun p : E => p 0) hAr'
        have f1' : z b' 1 = (arc (sc b')).f (arc (sc b')).r := congrArg (fun p : E => p 1) hAr'
        rw [e0] at f0'
        rw [e1] at f1'
        have g1 : (arc (sc b)).f (z b 0) = z b 1 := by rw [f1, f0]
        have g1' : (arc (sc b')).f (z b 0) = z b 1 := by rw [f1', f0']
        have hB1 := hzB b hbA hT (hzAB b hbA hT hAr)
        have hB1' := hzB b' hbA' hT' (hzAB b' hbA' hT' hAr')
        rw [e0, e1] at hB1'
        have haa : sc b = sc b' := by
          by_contra hne
          have hyl : max (arc (sc b)).l (arc (sc b')).l < z b 0 := max_lt (by linarith) (by linarith)
          have hy1 : max (arc (sc b)).l (arc (sc b')).l < (max (arc (sc b)).l (arc (sc b')).l + z b 0) / 2 := by linarith
          have hy2 : (max (arc (sc b)).l (arc (sc b')).l + z b 0) / 2 < z b 0 := by linarith
          have ha1 := le_max_left (arc (sc b)).l (arc (sc b')).l
          have ha2 := le_max_right (arc (sc b)).l (arc (sc b')).l
          set y := (max (arc (sc b)).l (arc (sc b')).l + z b 0) / 2
          rcases sep _ haA _ haA' hne y ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            with h | h
          · refine hLA b' hbA' hT' (sc b) haA (by linarith) (by linarith) ?_ y (by linarith)
              (by linarith) (by linarith) h
            rw [e0]; linarith
          · exact hLA b hbA hT (sc b') haA' (by linarith) (by linarith) (by linarith) y
              (by linarith) (by linarith) (by linarith) h
        by_contra hne
        have hbb : (arc b').left = (arc b).left := by
          rw [← hscleft b' hT', ← hscleft b hT, haa]
        have hXb := hxsb b hbA
        have hXb' := hxs _ b' hbA' hbb
        rcases sep b hbA b' hbA' hne _ hXb hXb' with h | h
        · have hup : Up b b' := (hUp b b').2 ⟨hbA', hbb, h⟩
          have h1 := (hsc b hT).2 b' hup
          have h2 := hxsab b' hT'
          rw [hbb, ← haa] at h2
          linarith
        · have hup : Up b' b := (hUp b' b).2 ⟨hbA, hbb.symm, by rw [hbb]; exact h⟩
          have h1 := (hsc b' hT').2 b hup
          have h2 := hxsab b hT
          rw [hbb, ← haa] at h1
          linarith
      · have hAr' : z b' ≠ (arc (sc b')).right := fun h => hAr (hiff.2 h)
        have hA1 := hzA b hbA hT hAr
        have hA1' := hzA b' hbA' hT' hAr'
        rw [e0, e1] at hA1'
        by_contra hne
        have hyl : max (arc b).l (arc b').l < z b 0 := max_lt (by linarith) (by linarith)
        have hy1 : max (arc b).l (arc b').l < (max (arc b).l (arc b').l + z b 0) / 2 := by linarith
        have hy2 : (max (arc b).l (arc b').l + z b 0) / 2 < z b 0 := by linarith
        have ha1 := le_max_left (arc b).l (arc b').l
        have ha2 := le_max_right (arc b).l (arc b').l
        set y := (max (arc b).l (arc b').l + z b 0) / 2
        rcases sep b hbA b' hbA' hne y ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          with h | h
        · exact hLB b hbA hT b' hbA' (by linarith) (by linarith) (by linarith) y (by linarith)
            (by linarith) (by linarith) h
        · refine hLB b' hbA' hT' b hbA (by linarith) (by linarith) ?_ y (by linarith)
            (by linarith) (by linarith) h
          rw [e0]; linarith
  have hNc : (A.filter fun b => ¬ ∃ j, Up b j).card ≤ V.card := by
    apply Finset.card_le_card_of_injOn (fun b => (arc b).left)
    · intro b hb
      obtain ⟨hbA, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      exact Finset.mem_coe.2 (hend b hbA).1
    · intro b hb b' hb' heq
      obtain ⟨hbA, hT⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      obtain ⟨hbA', hT'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb')
      have heq' : (arc b).left = (arc b').left := heq
      by_contra hne
      have hXb := hxsb b hbA
      have hXb' := hxs _ b' hbA' heq'.symm
      rcases sep b hbA b' hbA' hne _ hXb hXb' with h | h
      · exact hT ⟨b', (hUp b b').2 ⟨hbA', heq'.symm, h⟩⟩
      · exact hT' ⟨b, (hUp b' b).2 ⟨hbA, heq', by rw [← heq']; exact h⟩⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hTc
  omega

end ErdosPinnedDistances.Crossing

/-!
# Erdős #956 upper bound — P12: binomial subset averages

`∑_{T ⊆ S ⊆ V} p^{|S|} (1-p)^{|V|-|S|} = p^{|T|}` (`Finset.prod_add`).
-/

namespace ErdosPinnedDistances.Crossing

open Metric

theorem sum_weight_subset {α : Type*} [DecidableEq α] (V T : Finset α) (hT : T ⊆ V) (p : ℝ) :
    ∑ S ∈ V.powerset, (if T ⊆ S then p ^ S.card * (1 - p) ^ (V.card - S.card) else 0) =
      p ^ T.card := by
  rw [← Finset.sum_filter]
  have hre : ∑ S ∈ V.powerset.filter (fun S => T ⊆ S), p ^ S.card * (1 - p) ^ (V.card - S.card)
      = ∑ U ∈ (V \ T).powerset,
          p ^ (T ∪ U).card * (1 - p) ^ (V.card - (T ∪ U).card) := by
    symm
    apply Finset.sum_nbij' (fun U => T ∪ U) (fun S => S \ T)
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_powerset] at hU ⊢
      exact ⟨Finset.union_subset hT (hU.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact Finset.sdiff_subset_sdiff hS.1 le_rfl
    · intro U hU
      simp only [Finset.mem_powerset] at hU
      have hd : Disjoint T U := by
        rw [Finset.disjoint_iff_ne]
        intro a ha b hb hab
        subst hab
        have := hU hb
        simp [Finset.mem_sdiff] at this
        exact this.2 ha
      rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hd.symm]
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      exact Finset.union_sdiff_of_subset hS.2
    · intro U hU
      rfl
  rw [hre]
  have key : ∀ U ∈ (V \ T).powerset,
      p ^ (T ∪ U).card * (1 - p) ^ (V.card - (T ∪ U).card)
        = p ^ T.card * (p ^ U.card * (1 - p) ^ ((V \ T).card - U.card)) := by
    intro U hU
    rw [Finset.mem_powerset] at hU
    have hd : Disjoint T U := by
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb hab
      subst hab
      have := hU hb
      simp [Finset.mem_sdiff] at this
      exact this.2 ha
    rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hT, pow_add]
    have : V.card - (T.card + U.card) = V.card - T.card - U.card := by omega
    rw [this]; ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
  simp

end ErdosPinnedDistances.Crossing

/-!
# Erdős #956 upper bound — P13: the crossing lemma

Székely's amplification: for every `S ⊆ V`, deleting one edge per crossing pair of the induced drawing and applying P11 gives `e_S ≤ 4|S| + cr_S/2`; averaging with weights `p^{|S|}(1-p)^{v-|S|}` gives `p²e ≤ 4pv + (p⁴·#crossDisj + p³·#crossAdj)/2`, and with `#crossAdj ≤ 4e`, `p ≤ 1/4` this yields the bound.
-/

namespace ErdosPinnedDistances.Crossing

open Metric

lemma Arc.crosses_symm {a b : Arc} (h : a.Crosses b) : b.Crosses a := by
  obtain ⟨x, h1, h2, h3⟩ := h
  exact ⟨x, h2, h1, h3.symm⟩

lemma Arc.left_zero' (a : Arc) : a.left 0 = a.l := by simp [Arc.left]

lemma Arc.right_zero' (a : Arc) : a.right 0 = a.r := by simp [Arc.right]

lemma Arc.left_ne_right' {a : Arc} (ha : a.Valid) : a.left ≠ a.right := by
  intro h
  have h0 : a.left 0 = a.right 0 := by rw [h]
  rw [Arc.left_zero', Arc.right_zero'] at h0
  exact absurd h0 (ne_of_lt ha.1)

/-- Deleting one arc per crossing pair: `|B| ≤ 4|W| + cr(B)/2` (cr counts ordered pairs). -/
lemma crossing_amplify {ι : Type*} (W : Finset E) (arc : ι → Arc) (B : Finset ι)
    (hvalid : ∀ i ∈ B, (arc i).Valid)
    (hend : ∀ i ∈ B, (arc i).left ∈ W ∧ (arc i).right ∈ W)
    (havoid : ∀ i ∈ B, ∀ z ∈ W, (arc i).Avoids z)
    (hsimple : ∀ i ∈ B, ∀ j ∈ B, (arc i).left = (arc j).left →
      (arc i).right = (arc j).right → i = j) :
    (B.card : ℝ) ≤ 4 * W.card + (crossAll B arc).card / 2 := by
  classical
  induction B using Finset.strongInduction with
  | H B ih =>
  by_cases hnc : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ¬ (arc i).Crosses (arc j)
  · have h := planar_bound W B arc hvalid hend havoid hsimple hnc
    have h' : (B.card : ℝ) ≤ 4 * W.card := by exact_mod_cast h
    have : (0:ℝ) ≤ (crossAll B arc).card / 2 := by positivity
    linarith
  · push Not at hnc
    obtain ⟨i, hi, j, hj, hij, hcr⟩ := hnc
    have hsub : B.erase i ⊂ B := Finset.erase_ssubset hi
    have hmem : ∀ k ∈ B.erase i, k ∈ B := fun k hk => Finset.mem_of_mem_erase hk
    have ih' := ih (B.erase i) hsub (fun k hk => hvalid k (hmem k hk))
      (fun k hk => hend k (hmem k hk))
      (fun k hk => havoid k (hmem k hk))
      (fun k hk l hl => hsimple k (hmem k hk) l (hmem l hl))
    have hcard : (B.erase i).card + 1 = B.card := Finset.card_erase_add_one hi
    have hcross : (crossAll (B.erase i) arc).card + 2 ≤ (crossAll B arc).card := by
      have hdisj : Disjoint (crossAll (B.erase i) arc) {(i, j), (j, i)} := by
        rw [Finset.disjoint_left]
        intro q hq hq2
        simp only [crossAll, Finset.mem_filter, Finset.mem_product] at hq
        rcases Finset.mem_insert.1 hq2 with h | h
        · subst h; exact (Finset.notMem_erase i B) hq.1.1
        · have h' := Finset.mem_singleton.1 h
          subst h'
          exact (Finset.notMem_erase i B) hq.1.2
      have hpair : ({(i, j), (j, i)} : Finset (ι × ι)).card = 2 := by
        apply Finset.card_pair
        intro h; exact hij (Prod.mk.inj h).1
      have hsubset : crossAll (B.erase i) arc ∪ {(i, j), (j, i)} ⊆ crossAll B arc := by
        intro q hq
        simp only [crossAll, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_insert, Finset.mem_singleton] at hq ⊢
        rcases hq with ⟨⟨h1, h2⟩, h3, h4⟩ | rfl | rfl
        · exact ⟨⟨hmem _ h1, hmem _ h2⟩, h3, h4⟩
        · exact ⟨⟨hi, hj⟩, hij, hcr⟩
        · exact ⟨⟨hj, hi⟩, hij.symm, Arc.crosses_symm hcr⟩
      have := Finset.card_le_card hsubset
      rw [Finset.card_union_of_disjoint hdisj, hpair] at this
      exact this
    have hcr' : ((crossAll (B.erase i) arc).card : ℝ) + 2 ≤ (crossAll B arc).card := by
      exact_mod_cast hcross
    have hc' : ((B.erase i).card : ℝ) + 1 = B.card := by exact_mod_cast hcard
    linarith

/-- Binomial averaging of a filtered count. -/
lemma weighted_filter_card {α : Type*} [DecidableEq E] (V : Finset E) (p : ℝ) (s : Finset α)
    (F : α → Finset E) (hF : ∀ a ∈ s, F a ⊆ V) :
    ∑ S ∈ V.powerset, p ^ S.card * (1 - p) ^ (V.card - S.card) *
        ((s.filter (fun a => F a ⊆ S)).card : ℝ) = ∑ a ∈ s, p ^ (F a).card := by
  calc ∑ S ∈ V.powerset, p ^ S.card * (1 - p) ^ (V.card - S.card) *
        ((s.filter (fun a => F a ⊆ S)).card : ℝ)
      = ∑ S ∈ V.powerset, ∑ a ∈ s,
          (if F a ⊆ S then p ^ S.card * (1 - p) ^ (V.card - S.card) else 0) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.natCast_card_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
    _ = ∑ a ∈ s, ∑ S ∈ V.powerset,
          (if F a ⊆ S then p ^ S.card * (1 - p) ^ (V.card - S.card) else 0) :=
        Finset.sum_comm
    _ = ∑ a ∈ s, p ^ (F a).card :=
        Finset.sum_congr rfl fun a ha => sum_weight_subset V (F a) (hF a ha) p

theorem crossing_lemma {ι : Type*} (V : Finset E) (A : Finset ι) (arc : ι → Arc)
    (hvalid : ∀ i ∈ A, (arc i).Valid)
    (hend : ∀ i ∈ A, (arc i).left ∈ V ∧ (arc i).right ∈ V)
    (havoid : ∀ i ∈ A, ∀ z ∈ V, (arc i).Avoids z)
    (hsimple : ∀ i ∈ A, ∀ j ∈ A, (arc i).left = (arc j).left →
      (arc i).right = (arc j).right → i = j)
    (hadj : (crossAdj A arc).card ≤ 4 * A.card) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4) :
    (A.card : ℝ) ≤ 8 * V.card / p + p ^ 2 * (crossDisj A arc).card := by
  classical
  have hp1 : p ≤ 1 := by linarith
  set w : Finset E → ℝ := fun S => p ^ S.card * (1 - p) ^ (V.card - S.card) with hw_def
  have hw : ∀ S, 0 ≤ w S := fun S =>
    mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg (by linarith) _)
  set T : ι → Finset E := fun i => {(arc i).left, (arc i).right} with hT_def
  set U : ι × ι → Finset E := fun q =>
    insert (arc q.1).left (insert (arc q.1).right {(arc q.2).left, (arc q.2).right}) with hU_def
  set AS : Finset E → Finset ι := fun S => A.filter (fun i => T i ⊆ S) with hAS_def
  -- per-subset bound
  have hS : ∀ S ∈ V.powerset,
      ((AS S).card : ℝ) ≤ 4 * S.card + (crossAll (AS S) arc).card / 2 := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    have hmem : ∀ i ∈ AS S, i ∈ A ∧ T i ⊆ S := fun i hi => Finset.mem_filter.1 hi
    apply crossing_amplify S arc (AS S)
    · intro i hi; exact hvalid i (hmem i hi).1
    · intro i hi
      have h := (hmem i hi).2
      exact ⟨h (by simp [T]), h (by simp [T])⟩
    · intro i hi z hz; exact havoid i (hmem i hi).1 z (hS hz)
    · intro i hi j hj; exact hsimple i (hmem i hi).1 j (hmem j hj).1
  have hsum : ∑ S ∈ V.powerset, w S * (AS S).card ≤
      ∑ S ∈ V.powerset, w S * (4 * S.card + (crossAll (AS S) arc).card / 2) :=
    Finset.sum_le_sum fun S hS' => mul_le_mul_of_nonneg_left (hS S hS') (hw S)
  have hexp : ∑ S ∈ V.powerset, w S * (4 * S.card + (crossAll (AS S) arc).card / 2) =
      4 * ∑ S ∈ V.powerset, w S * S.card +
        (∑ S ∈ V.powerset, w S * (crossAll (AS S) arc).card) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  -- left side
  have hL : ∑ S ∈ V.powerset, w S * (AS S).card = A.card * p ^ 2 := by
    have := weighted_filter_card V p A T (fun i hi => by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hend i hi).1
      · exact (hend i hi).2)
    rw [this]
    rw [Finset.sum_congr rfl (g := fun _ => p ^ 2)]
    · simp
    · intro i hi
      simp only [T]
      rw [Finset.card_pair (Arc.left_ne_right' (hvalid i hi))]
  -- vertex term
  have hV : ∑ S ∈ V.powerset, w S * S.card = V.card * p := by
    have := weighted_filter_card V p V (fun z => {z}) (fun z hz => by simpa using hz)
    have hc : ∀ S ∈ V.powerset, (V.filter (fun z => ({z} : Finset E) ⊆ S)).card = S.card := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.singleton_subset_iff]
      exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
    rw [Finset.sum_congr rfl (fun S hS => by rw [hc S hS])] at this
    rw [this]
    simp
  -- crossing term
  have hUV : ∀ q ∈ crossAll A arc, U q ⊆ V := by
    intro q hq
    simp only [crossAll, Finset.mem_filter, Finset.mem_product] at hq
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hend _ hq.1.1).1
    · exact (hend _ hq.1.1).2
    · exact (hend _ hq.1.2).1
    · exact (hend _ hq.1.2).2
  have hC1 : ∀ S ∈ V.powerset, ((crossAll (AS S) arc).card : ℝ) ≤
      ((crossAll A arc).filter (fun q => U q ⊆ S)).card := by
    intro S _
    have hsub : crossAll (AS S) arc ⊆ (crossAll A arc).filter (fun q => U q ⊆ S) := by
      intro q hq
      simp only [crossAll, AS, Finset.mem_filter, Finset.mem_product] at hq ⊢
      obtain ⟨⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩, h3, h4⟩ := hq
      refine ⟨⟨⟨h1, h2⟩, h3, h4⟩, ?_⟩
      intro x hx
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h1' (by simp [T])
      · exact h1' (by simp [T])
      · exact h2' (by simp [T])
      · exact h2' (by simp [T])
    exact_mod_cast Finset.card_le_card hsub
  have hC : ∑ S ∈ V.powerset, w S * (crossAll (AS S) arc).card ≤
      ∑ q ∈ crossAll A arc, p ^ (U q).card := by
    rw [← weighted_filter_card V p (crossAll A arc) U hUV]
    exact Finset.sum_le_sum fun S hS' => mul_le_mul_of_nonneg_left (hC1 S hS') (hw S)
  -- cardinalities of `U`
  have hU3 : ∀ q ∈ crossAll A arc, 3 ≤ (U q).card := by
    intro q hq
    simp only [crossAll, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨h1, h2⟩, h3, _⟩ := hq
    set a := arc q.1
    set b := arc q.2
    have ha := hvalid _ h1
    have hb := hvalid _ h2
    have hab : a.left ≠ a.right := Arc.left_ne_right' ha
    have hbb : b.left ≠ b.right := Arc.left_ne_right' hb
    have hex : ∃ x, (x = b.left ∨ x = b.right) ∧ x ≠ a.left ∧ x ≠ a.right := by
      by_cases hl : b.left = a.left ∨ b.left = a.right
      · by_cases hr : b.right = a.left ∨ b.right = a.right
        · exfalso
          rcases hl with hl | hl <;> rcases hr with hr | hr
          · exact hbb (hl.trans hr.symm)
          · exact h3 (hsimple _ h1 _ h2 hl.symm hr.symm)
          · have e1 : b.left 0 = a.right 0 := by rw [hl]
            have e2 : b.right 0 = a.left 0 := by rw [hr]
            rw [Arc.left_zero', Arc.right_zero'] at e1 e2
            linarith [ha.1, hb.1]
          · exact hbb (hl.trans hr.symm)
        · push Not at hr
          exact ⟨b.right, Or.inr rfl, hr.1, hr.2⟩
      · push Not at hl
        exact ⟨b.left, Or.inl rfl, hl.1, hl.2⟩
    obtain ⟨x, hx, hxa, hxb⟩ := hex
    have hsubU : ({x, a.left, a.right} : Finset E) ⊆ U q := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [U, Finset.mem_insert, Finset.mem_singleton]
      rcases hy with rfl | rfl | rfl
      · rcases hx with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have h3c : ({x, a.left, a.right} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxa, hxb⟩
    rw [← h3c]
    exact Finset.card_le_card hsubU
  have hU4 : ∀ q ∈ crossAll A arc, ¬ (arc q.1).ShareEnd (arc q.2) → 4 ≤ (U q).card := by
    intro q hq hns
    simp only [crossAll, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨h1, h2⟩, _, _⟩ := hq
    simp only [Arc.ShareEnd, not_or] at hns
    obtain ⟨n1, n2, n3, n4⟩ := hns
    have hab : (arc q.1).left ≠ (arc q.1).right := Arc.left_ne_right' (hvalid _ h1)
    have hbb : (arc q.2).left ≠ (arc q.2).right := Arc.left_ne_right' (hvalid _ h2)
    simp only [U]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hbb]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨n3, n4⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, n1, n2⟩
  have hsplit : ∑ q ∈ crossAll A arc, p ^ (U q).card ≤
      p ^ 3 * (crossAdj A arc).card + p ^ 4 * (crossDisj A arc).card := by
    rw [← Finset.sum_filter_add_sum_filter_not (crossAll A arc)
      (fun q => (arc q.1).ShareEnd (arc q.2))]
    have e1 : (crossAll A arc).filter (fun q => (arc q.1).ShareEnd (arc q.2)) =
        crossAdj A arc := by
      unfold crossAdj; congr 1
    have e2 : (crossAll A arc).filter (fun q => ¬ (arc q.1).ShareEnd (arc q.2)) =
        crossDisj A arc := by
      unfold crossDisj; congr 1
    rw [e1, e2]
    gcongr
    · calc ∑ q ∈ crossAdj A arc, p ^ (U q).card ≤ ∑ q ∈ crossAdj A arc, p ^ 3 := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq' : q ∈ crossAll A arc := by
              rw [← e1] at hq; exact (Finset.mem_filter.1 hq).1
            exact pow_le_pow_of_le_one hp0.le hp1 (hU3 q hq')
        _ = p ^ 3 * (crossAdj A arc).card := by simp [mul_comm]
    · calc ∑ q ∈ crossDisj A arc, p ^ (U q).card ≤ ∑ q ∈ crossDisj A arc, p ^ 4 := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [← e2] at hq
            obtain ⟨hq', hns⟩ := Finset.mem_filter.1 hq
            exact pow_le_pow_of_le_one hp0.le hp1 (hU4 q hq' hns)
        _ = p ^ 4 * (crossDisj A arc).card := by simp [mul_comm]
  -- final arithmetic
  have hadj' : ((crossAdj A arc).card : ℝ) ≤ 4 * A.card := by exact_mod_cast hadj
  set e : ℝ := (A.card : ℝ) with he
  set v : ℝ := (V.card : ℝ) with hv
  set Dj : ℝ := ((crossDisj A arc).card : ℝ) with hDj
  set Ad : ℝ := ((crossAdj A arc).card : ℝ) with hAd
  have hmain : e * p ^ 2 ≤ 4 * (v * p) + (p ^ 3 * Ad + p ^ 4 * Dj) / 2 := by
    have := hsum
    rw [hexp, hL, hV] at this
    linarith
  have he0 : 0 ≤ e := by positivity
  have hp3 : p ^ 3 * Ad ≤ p ^ 3 * (4 * e) :=
    mul_le_mul_of_nonneg_left hadj' (pow_nonneg hp0.le 3)
  have h2 : 2 * p ^ 3 * e ≤ p ^ 2 * e / 2 := by
    have : 0 ≤ p ^ 2 * e := by positivity
    nlinarith
  have key : p ^ 2 * e ≤ p ^ 2 * (8 * v / p + p ^ 2 * Dj) := by
    have hq : p ^ 2 * (8 * v / p) = 8 * p * v := by field_simp
    rw [mul_add, hq]
    nlinarith
  exact le_of_mul_le_mul_left key (by positivity)

end ErdosPinnedDistances.Crossing

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
