import Mathlib.Analysis.Real.Cardinality
import Conjectures.ErdosPinnedDistanceHullFrames
import Conjectures.ErdosPinnedDistanceHullSectors
import Conjectures.ErdosPinnedDistanceLimit
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! A single orthonormal frame avoids all finite ties and all limiting direction atoms. -/

namespace ErdosPinnedDistances.HullSampling
open MeasureTheory Set Filter
noncomputable section
open Classical

def axisKernel (frame : Plane ≃ₗ[ℝ] Plane) (n : ℝ × ℝ) : Set Plane :=
  {v | v ≠ 0 ∧ project n (frame v) = 0}

theorem measurableSet_axisKernel (e : Plane ≃ₗᵢ[ℝ] Plane) (n : ℝ × ℝ) :
    MeasurableSet (axisKernel e.toLinearEquiv n) := by
  apply MeasurableSet.inter (measurableSet_singleton (0:Plane)).compl
  apply measurableSet_eq_fun _ measurable_const
  exact ((measurable_const.mul ((PiLp.continuous_apply 2 _ 0).comp e.continuous).measurable).add
    (measurable_const.mul ((PiLp.continuous_apply 2 _ 1).comp e.continuous).measurable))

private theorem turn_axis_eq (v : Plane) (n : ℝ × ℝ) (t : ℝ) :
    project n (turn t v) = 0 ↔ (n.1*v 0+n.2*v 1) + t*(n.1*v 1-n.2*v 0) = 0 := by
  rw [project,turn_apply₀,turn_apply₁]
  have h : Real.sqrt (1+t^2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp
  constructor <;> intro H <;> linarith

private theorem turn_axis_disjoint (n : ℝ × ℝ) (hn : n ≠ 0) :
    Pairwise (fun t u : ℝ => Disjoint (axisKernel (turn t).toLinearEquiv n)
      (axisKernel (turn u).toLinearEquiv n)) := by
  intro t u htu
  apply Set.disjoint_left.mpr
  rintro v ⟨hv,ht⟩ ⟨_,hu⟩
  have ht' := (turn_axis_eq v n t).mp ht
  have hu' := (turn_axis_eq v n u).mp hu
  let A := n.1*v 0+n.2*v 1
  let B := n.1*v 1-n.2*v 0
  have q : (t-u)*B=0 := by dsimp [B]; linarith
  have hB := (mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr htu)
  have hA : A = 0 := by change A + t*B=0 at ht'; simpa [hB] using ht'
  have hsum : 0 < n.1^2+n.2^2 := by
    have h : n.1 ≠ 0 ∨ n.2 ≠ 0 := by contrapose! hn; exact Prod.ext hn.1 hn.2
    rcases h with h | h <;> nlinarith [sq_pos_of_ne_zero h,sq_nonneg n.1,sq_nonneg n.2]
  have id : (n.1^2+n.2^2)*((v 0)^2+(v 1)^2) = A^2+B^2 := by dsimp [A,B]; ring
  rw [hA,hB] at id
  have hz : (v 0)^2+(v 1)^2=0 := (mul_eq_zero.mp (by simpa using id)).resolve_left hsum.ne'
  apply hv
  have h₀ : v 0 = 0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 0)]
  have h₁ : v 1 = 0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 0)]
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- The same frame works for a countable family of nonzero site differences and an
arbitrary finite measure of pair directions. An atom at zero is harmless. -/
theorem common_rank_frame (P : ℕ → Finset Plane) (law : Measure Plane) [SFinite law] :
    ∃ e : Plane ≃ₗᵢ[ℝ] Plane, ∀ i : Fin 8, ∀ n ∈ ({(sectorNormals i).1,(sectorNormals i).2} : Finset _),
      law (axisKernel e.toLinearEquiv n) = 0 ∧ ∀ k, Set.InjOn (fun p => project n (e p)) (P k : Set Plane) := by
  let D := ⋃ k, (fun z : Plane × Plane => z.1-z.2) '' ((P k : Set Plane) ×ˢ (P k : Set Plane))
  have hD : D.Countable := countable_iUnion fun k => (((P k).finite_toSet.prod (P k).finite_toSet).image _).countable
  let B (n : ℝ × ℝ) := {t : ℝ | 0 < law (axisKernel (turn t).toLinearEquiv n)} ∪
    ⋃ d ∈ D, {t : ℝ | d ∈ axisKernel (turn t).toLinearEquiv n}
  have hB (n : ℝ × ℝ) (hn : n ≠ 0) : (B n).Countable := by
    apply Set.Countable.union
    · exact Measure.countable_meas_pos_of_disjoint_iUnion (fun t => measurableSet_axisKernel (turn t) n)
        (turn_axis_disjoint n hn)
    · apply hD.biUnion
      intro d _
      apply Set.Subsingleton.countable
      intro t ht u hu
      by_contra h
      exact Set.disjoint_left.mp (turn_axis_disjoint n hn h) ht hu
  have nonzero (i : Fin 8) : (sectorNormals i).1 ≠ 0 ∧ (sectorNormals i).2 ≠ 0 := by
    fin_cases i <;> norm_num [sectorNormals,Prod.ext_iff]
  let bad := ⋃ i : Fin 8, B (sectorNormals i).1 ∪ B (sectorNormals i).2
  have hb : bad.Countable := countable_iUnion fun i =>
    (hB _ (nonzero i).1).union (hB _ (nonzero i).2)
  obtain ⟨t,ht⟩ : ∃ t, t ∉ bad := by
    by_contra! H
    exact Set.not_countable_univ (Set.eq_univ_of_forall H ▸ hb)
  refine ⟨turn t,?_⟩
  intro i n hn
  have hgood : t ∉ B n := by
    intro H
    apply ht (mem_iUnion.mpr ⟨i,?_⟩)
    rcases Finset.mem_insert.mp hn with rfl | h
    · exact Or.inl H
    · exact Or.inr (Finset.mem_singleton.mp h ▸ H)
  refine ⟨nonpos_iff_eq_zero.mp (not_lt.mp fun h => hgood (Or.inl h)),?_⟩
  intro k x hx y hy hxy
  by_contra hne
  have hd : x-y ∈ D := mem_iUnion.mpr ⟨k,⟨(x,y),⟨hx,hy⟩,rfl⟩⟩
  apply hgood (Or.inr (mem_iUnion.mpr ⟨x-y,mem_iUnion.mpr ⟨hd,?_⟩⟩))
  refine ⟨sub_ne_zero.mpr hne,?_⟩
  change project n (turn t (x-y))=0
  rw [map_sub]
  simp only [project,PiLp.sub_apply] at hxy ⊢
  linarith

end
end ErdosPinnedDistances.HullSampling
