import Conjectures.ErdosPinnedDistanceCarrierMidpoints
import Conjectures.ErdosPinnedDistanceCarrierRays
import Conjectures.ErdosPinnedDistanceIncidenceMultiplicity

/-! Actual Euclidean carrier lines supply the scalar projection assumptions. -/

namespace ErdosPinnedDistances
open Finset AffineSubspace
noncomputable section
open Classical

structure CarrierFrame where
  origin : Plane
  axis : Plane
  unit : axis 0^2 + axis 1^2 = 1

namespace CarrierFrame
def site (L : CarrierFrame) (x : ℝ) := x • L.axis + L.origin
def line (L : CarrierFrame) : AffineSubspace ℝ Plane := mk' L.origin (ℝ ∙ L.axis)
def coeff (M L : CarrierFrame) := L.axis 0*M.axis 0+L.axis 1*M.axis 1
def projection (L : CarrierFrame) (x : Plane) :=
  L.axis 0*(x 0-L.origin 0)+L.axis 1*(x 1-L.origin 1)
def offset (M L : CarrierFrame) := L.projection M.origin
def parallel (M L : CarrierFrame) := M.axis 0*L.axis 1-M.axis 1*L.axis 0=0

private theorem axis_ne (L : CarrierFrame) : L.axis ≠ 0 := by
  intro e
  have h := L.unit
  simp [e] at h

theorem site_injective (L : CarrierFrame) : Function.Injective L.site := by
  intro s t e
  have eq : s • L.axis = t • L.axis := add_right_cancel e
  exact (smul_left_injective ℝ L.axis_ne) eq

theorem project_site (L M : CarrierFrame) (s : ℝ) :
    L.projection (M.site s) = M.offset L + M.coeff L*s := by
  simp [projection,offset,coeff,site,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem reflected_equal_distances (L : CarrierFrame) (z : Plane) (s : ℝ) :
    dist z (L.site s) = dist z (L.site (2*L.projection z-s)) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [Real.dist_eq,sq_abs,site,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  let t := 2*L.projection z-s
  change (z 0-(s*L.axis 0+L.origin 0))^2+(z 1-(s*L.axis 1+L.origin 1))^2 =
    (z 0-(t*L.axis 0+L.origin 0))^2+(z 1-(t*L.axis 1+L.origin 1))^2
  have h : t+s=2*L.projection z := by dsimp [t]; ring
  dsimp [projection] at h
  linear_combination (s^2-t^2)*L.unit + (s-t)*h

/-- Conversely, a distinct equidistant site on this carrier is the scalar reflection. -/
theorem other_coordinate_eq {L : CarrierFrame} {z : Plane} {s t : ℝ} (hne : s ≠ t)
    (he : dist z (L.site s) = dist z (L.site t)) : t = 2*L.projection z-s := by
  have eq := congrArg (fun r : ℝ => r^2) he
  simp only [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs,site,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul] at eq
  have h : (s-t)*(s+t-2*L.projection z) = 0 := by
    dsimp [projection]
    linear_combination eq-(s^2-t^2)*L.unit
  linarith only [(mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)]

theorem pair_line (L : CarrierFrame) {s t : ℝ} (hst : s ≠ t) :
    line[ℝ,L.site s,L.site t] = L.line := by
  have hm : L.site s ∈ L.line := vadd_mem_mk' L.origin
    (Submodule.smul_mem (ℝ ∙ L.axis) s (Submodule.mem_span_singleton_self _))
  apply (eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ (L.site s) (L.site t)) hm).mpr
  rw [direction_affineSpan,vectorSpan_pair_rev,line,direction_mk']
  have eq : L.site t -ᵥ L.site s = (t-s) • L.axis := by simp [site,vsub_eq_sub,sub_smul]
  rw [eq,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hst.symm))]

theorem parallel_direction_eq {M L : CarrierFrame} (h : M.parallel L) :
    M.line.direction = L.line.direction := by
  change M.axis 0*L.axis 1-M.axis 1*L.axis 0=0 at h
  let c := M.coeff L
  have hmul : M.axis = c • L.axis := by
    ext i
    fin_cases i
    · simp only [PiLp.smul_apply,smul_eq_mul]
      dsimp [c,coeff]
      linear_combination -(M.axis 0)*L.unit + L.axis 1*h
    · simp only [PiLp.smul_apply,smul_eq_mul]
      dsimp [c,coeff]
      linear_combination -(M.axis 1)*L.unit - L.axis 0*h
  have hc : c ≠ 0 := by intro hz; exact M.axis_ne (by simpa [hz] using hmul)
  simp only [line,direction_mk']
  rw [hmul,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]

theorem crossing {M L : CarrierFrame} (hn : ¬ M.parallel L) :
    ∃ v w : ℝ, M.site v = L.site w := by
  let d := M.axis 0*L.axis 1-M.axis 1*L.axis 0
  let x := L.origin 0-M.origin 0
  let y := L.origin 1-M.origin 1
  refine ⟨(x*L.axis 1-y*L.axis 0)/d,(x*M.axis 1-y*M.axis 0)/d,?_⟩
  have hd : d ≠ 0 := hn
  ext i
  fin_cases i <;> simp only [site,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
    field_simp [hd] <;> dsimp [d,x,y] <;> ring

theorem perpendicular_targets_parallel {M U V : CarrierFrame} (hu : M.coeff U = 0)
    (hv : M.coeff V = 0) : U.parallel V := by
  change U.axis 0*V.axis 1-U.axis 1*V.axis 0 = 0
  dsimp [coeff] at hu hv
  by_contra hn
  have h₀ : M.axis 0*(U.axis 0*V.axis 1-U.axis 1*V.axis 0) = 0 := by
    linear_combination V.axis 1*hu-U.axis 1*hv
  have h₁ : M.axis 1*(U.axis 0*V.axis 1-U.axis 1*V.axis 0) = 0 := by
    linear_combination U.axis 0*hv-V.axis 0*hu
  have e₀ := (mul_eq_zero.mp h₀).resolve_right hn
  have e₁ := (mul_eq_zero.mp h₁).resolve_right hn
  have h := M.unit
  rw [e₀,e₁] at h
  norm_num at h

theorem active_parallel_targets_eq {κ : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    (D : κ → CarrierFrame) (B : κ → Finset ℝ) (J : Finset κ)
    (targets : Set.InjOn (fun j => (D j).line) (J : Set κ))
    (sites : ∀ j ∈ J, ∀ b ∈ B j, (D j).site b ∈ P) {j h : κ} (hj : j ∈ J) (hh : h ∈ J)
    (dp : (D j).parallel (D h)) (z : Plane)
    (jr : (reflectedBases (B j) ((D j).projection z)).Nonempty)
    (hr : (reflectedBases (B h) ((D h).projection z)).Nonempty) : j=h := by
  have reps (i) (hi : i ∈ J) (hrich : (reflectedBases (B i) ((D i).projection z)).Nonempty) :
      ∃ b c, (D i).site b ∈ P ∧ (D i).site c ∈ P ∧ b ≠ c ∧ dist z ((D i).site b) = dist z ((D i).site c) := by
    obtain ⟨b,hb⟩ := hrich
    obtain ⟨hb,hc,he⟩ := mem_filter.mp hb
    exact ⟨b,_,sites i hi b hb,sites i hi _ hc,he.symm,(D i).reflected_equal_distances z b⟩
  obtain ⟨b,c,hb,hc,hbc,he⟩ := reps j hj jr
  obtain ⟨s,t,hs,ht,hst,hf⟩ := reps h hh hr
  have l₁ := (D j).pair_line hbc
  have l₂ := (D h).pair_line hst
  have dir := parallel_direction_eq dp
  rw [← l₁,← l₂] at dir
  apply targets hj hh
  change (D j).line = (D h).line
  rw [← l₁,← l₂]
  exact same_carrier_of_parallel_reflected hP hb hc hs ht ((D j).site_injective.ne hbc)
    ((D h).site_injective.ne hst) dir he hf

/-- No four cocircular sites force exclusivity for the nonsingular projection ratios
of two nonparallel source lines. Distinct targets are indexed by their carrier. -/
theorem exclusive_of_noFour {κ : Type*} {P : Finset Plane} (hP : NoFourCocircular P)
    {M L : CarrierFrame} (np : ¬ M.parallel L) (D : κ → CarrierFrame) (B : κ → Finset ℝ)
    (J : Finset κ) (targets : Set.InjOn (fun j => (D j).line) (J : Set κ))
    (sites : ∀ j ∈ J, ∀ b ∈ B j, (D j).site b ∈ P) {j h : κ} (hj : j ∈ J) (hh : h ∈ J)
    (jd : L.coeff (D j) ≠ 0) (hd : L.coeff (D h) ≠ 0)
    (eqr : M.coeff (D j)/L.coeff (D j) = M.coeff (D h)/L.coeff (D h)) (x : ℝ)
    (jr : (reflectedBases (B j) (M.offset (D j)+M.coeff (D j)*x)).Nonempty)
    (hr : (reflectedBases (B h) (M.offset (D h)+M.coeff (D h)*x)).Nonempty) : j=h := by
  let pair := fun (F : CarrierFrame) => (F.axis 0,F.axis 1)
  have dp : (D j).parallel (D h) := by
    apply projection_ratio_distinguishes (u := pair M) (v := pair L) (w := pair (D j)) (x := pair (D h)) np
    · simpa [pair,coeff,mul_comm] using jd
    · simpa [pair,coeff,mul_comm] using hd
    · simpa [pair,coeff,mul_comm] using eqr
  apply active_parallel_targets_eq hP D B J targets sites hj hh dp (M.site x)
  · rwa [project_site]
  · rwa [project_site]

end CarrierFrame
end
end ErdosPinnedDistances
