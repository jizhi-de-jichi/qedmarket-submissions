import Conjectures.ErdosPinnedDistanceCritical
import Conjectures.ErdosPinnedDistances

/-! Criticality in the original coordinates. Elimination also handles a nondiagonal quadratic
part, so diagonalizing the quadratic part is unnecessary in the algebraic proof. -/

namespace ErdosPinnedDistances
open Polynomial
open scoped Polynomial
noncomputable section

private def mixedSet (b c m u v : ℝ) : Set (ℝ × ℝ) :=
  {p | (radiusSq p - b) * p.1 + m*p.2 = u ∧ m*p.1 + (radiusSq p - c)*p.2 = v}

private theorem mixedSet_finite (b c m u v : ℝ) (hm : m ≠ 0) : (mixedSet b c m u v).Finite := by
  let det : ℝ[X] := (X-C b)*(X-C c)-C (m^2)
  let f : ℝ[X] := C u * (X-C c) - C (m*v)
  let g : ℝ[X] := C v * (X-C b) - C (m*u)
  let q : ℝ[X] := X * det^2 - f^2 - g^2
  have hd : q.natDegree = 5 := by dsimp [q,det,f,g]; compute_degree!
  have hq : q ≠ 0 := by intro he; simp [he] at hd
  have root {p : ℝ × ℝ} (hp : p ∈ mixedSet b c m u v) : q.IsRoot (radiusSq p) := by
    obtain ⟨h₁,h₂⟩ := hp
    simp only [IsRoot.def,q,det,f,g,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
    rw [← h₁, ← h₂]
    unfold radiusSq
    ring
  let S (s : ℝ) := {p ∈ mixedSet b c m u v | radiusSq p = s}
  have slice (s : ℝ) : (S s).Finite := by
    let poly : ℝ[X] := C (m^2)*X^2 + (C u - C (s-b)*X)^2 - C (m^2*s)
    have hp : poly ≠ 0 := by
      intro h
      have coeff := congrArg (fun t : ℝ[X] => t.coeff 2) h
      have ident : poly.coeff 2 = m^2 + (s-b)^2 := by
        dsimp only [poly]
        compute_degree!
        ring
      rw [ident,coeff_zero] at coeff
      nlinarith [sq_pos_of_ne_zero hm,sq_nonneg (s-b)]
    apply ((finite_setOfPred_isRoot hp).image (fun x => (x,(u-(s-b)*x)/m))).subset
    rintro ⟨x,y⟩ ⟨⟨hx,_⟩,hs⟩
    rw [hs] at hx
    change (s-b)*x + m*y = u at hx
    change x^2+y^2 = s at hs
    refine ⟨x, ?_, Prod.ext rfl ?_⟩
    · change poly.IsRoot x
      simp only [IsRoot.def,poly,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C]
      rw [← hx, ← hs]
      ring
    · apply (div_eq_iff hm).mpr; linarith [mul_comm m y]
  apply ((finite_setOfPred_isRoot hq).biUnion (fun s _ => slice s)).subset
  intro p hp
  exact Set.mem_iUnion₂.mpr ⟨radiusSq p,root hp,hp,rfl⟩

/-- The two tangent components of the normality equation for the lifted paraboloid.
The six quadratic coefficients are the entries of a symmetric three-by-three matrix,
and the remaining three coefficients are the constant vector from centering. -/
def normalSet (a b c d e f l m n : ℝ) : Set (ℝ × ℝ) :=
  {p | let x := p.1; let y := p.2; let s := radiusSq p
       let t := d*x + e*y + f*s + n
       (a*x + b*y + d*s + l) + 2*x*t = 0 ∧ (b*x + c*y + e*s + m) + 2*y*t = 0}

/-- The normality condition from the covariance argument forces finitely many points
or one circle together with its center, in the original coordinates. -/
theorem normalSet_finite_or_circle (a b c d e f l m n : ℝ) (hf : f ≠ 0) :
    (normalSet a b c d e f l m n).Finite ∨ ∃ o : ℝ × ℝ, ∃ s : ℝ,
      ∀ p ∈ normalSet a b c d e f l m n, p = o ∨ radiusSq (p-o) = s := by
  let i := -d/(2*f)
  let j := -e/(2*f)
  let k := n - f*(i^2+j^2)
  let B := -(a-4*f*i^2+2*k)/(2*f)
  let C := -(c-4*f*j^2+2*k)/(2*f)
  let M := (b-4*f*i*j)/(2*f)
  let U := -(a*i+b*j-2*f*i*(i^2+j^2)+l+2*i*k)/(2*f)
  let V := -(b*i+c*j-2*f*j*(i^2+j^2)+m+2*j*k)/(2*f)
  have hi : d = -2*f*i := by dsimp [i]; field_simp
  have hj : e = -2*f*j := by dsimp [j]; field_simp
  let shift (p : ℝ × ℝ) := p - (i,j)
  have hs {p : ℝ × ℝ} (hp : p ∈ normalSet a b c d e f l m n) :
      shift p ∈ mixedSet B C M U V := by
    rcases p with ⟨x,y⟩
    obtain ⟨h₁,h₂⟩ := hp
    dsimp [radiusSq] at h₁ h₂
    rw [hi,hj] at h₁ h₂
    constructor
    · dsimp [shift,radiusSq,B,M,U,k]
      field_simp
      linear_combination h₁
    · dsimp [shift,radiusSq,C,M,V,k]
      field_simp
      linear_combination h₂
  have hinj : Function.Injective shift := fun _ _ h => sub_left_inj.mp h
  have transfer (h : (mixedSet B C M U V).Finite) : (normalSet a b c d e f l m n).Finite :=
    (h.preimage hinj.injOn).subset (fun _ h => hs h)
  by_cases hM : M = 0
  · have same : mixedSet B C M U V = criticalSet B C U V := by
      ext p; simp [mixedSet,criticalSet,hM]
    rcases criticalSet_finite_or_radial B C U V with h | h
    · exact Or.inl (transfer (same ▸ h))
    · refine Or.inr ⟨(i,j),B,fun p hp => ?_⟩
      rcases h.2.2.2 (shift p) (same ▸ hs hp) with hz | hr
      · exact Or.inl (sub_eq_zero.mp (show p - (i,j) = 0 from hz))
      · exact Or.inr hr
  · exact Or.inl (transfer (mixedSet_finite B C M U V hM))

end
end ErdosPinnedDistances
