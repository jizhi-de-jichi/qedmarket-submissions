import Conjectures.ErdosPinnedDistanceIncidenceCurves

/-! An elementary uniform bound for the intersections of the real parametrized curves
from Appendix A. The polynomial uses displacement from the first pole as coordinate. -/

namespace ErdosPinnedDistances
open Polynomial
open scoped Polynomial
noncomputable section

private def S (u h : ℝ) : ℝ[X] := X^2 + C (2*u)*X - C h
private def A (u h v : ℝ) : ℝ[X] := S u h * (X + C (u-v))
private def B (u v j : ℝ) : ℝ[X] := ((X + C (u+v))*(X+C (u-v)) - C j)*X
private def D (u v : ℝ) : ℝ[X] := 2*X*(X + C (u-v))
private def L (u h v j : ℝ) : ℝ[X] :=
  2*(C (u-v)*X^2 + C ((u-v)^2+j-h)*X - C (h*(u-v)))
private def M (u h v j p k q l : ℝ) : ℝ[X] :=
  C (2*p)*A u h v - C (2*q)*B u v j + C (q^2+l-p^2-k)*D u v
private def obstruction (u h v j p k q l : ℝ) : ℝ[X] :=
  (2*X*M u h v j p k q l - S u h*L u h v j)^2 -
    (L u h v j)^2*pinDiscriminant (u-p) h k

private theorem obstruction_natDegree (u h v j p k q l : ℝ) :
    (obstruction u h v j p k q l).natDegree ≤ 8 := by
  unfold obstruction S M A B D L pinDiscriminant S
  compute_degree!

private theorem L_ne_zero {u h v j : ℝ} (hh : 0 < h) (hne : (u,h) ≠ (v,j)) :
    L u h v j ≠ 0 := by
  intro hz
  have h₀ := congrArg (fun f : ℝ[X] => f.eval 0) hz
  simp [L] at h₀
  have huv : u = v := by rcases h₀ with h₀ | h₀ <;> linarith
  subst v
  have h₁ := congrArg (fun f : ℝ[X] => f.eval 1) hz
  simp [L] at h₁
  exact hne (Prod.ext rfl (by linarith))

private theorem obstruction_ne_zero {u h v j p k q l : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hne : (u,h) ≠ (v,j)) (hfirst : (u,h) ≠ (p,k)) : obstruction u h v j p k q l ≠ 0 := by
  intro hz
  let ι := algebraMap ℝ[X] (RatFunc ℝ)
  let N := 2*X*M u h v j p k q l - S u h*L u h v j
  have hL : ι (L u h v j) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).mpr (L_ne_zero hh hne)
  have hEq : ι (N^2) = ι ((L u h v j)^2*pinDiscriminant (u-p) h k) :=
    congrArg ι (sub_eq_zero.mp hz)
  have hfrac : (ι N/ι (L u h v j))^2 = ι (pinDiscriminant (u-p) h k) := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ hL)]
    simpa [map_pow,map_mul,mul_comm] using hEq
  obtain ⟨hup,hkh⟩ := pinDiscriminant_fraction_square_rigid hh hk _ hfrac
  exact hfirst (Prod.ext (sub_eq_zero.mp hup) hkh.symm)

private theorem obstruction_eval {u h v j p k q l t r : ℝ}
    (hu : t ≠ u) (hv : t ≠ v) (hp : r ≠ p) (hq : r ≠ q)
    (hX : mixedPin u h t = mixedPin p k r) (hY : mixedPin v j t = mixedPin q l r) :
    (obstruction u h v j p k q l).eval (t-u) = 0 := by
  let s := t-u
  let x := mixedPin u h t
  let y := mixedPin v j t
  have hS : (S u h).eval s = 2*s*x := by
    simp [S,s,x,mixedPin]
    field_simp [sub_ne_zero.mpr hu]
    ring
  have hA : (A u h v).eval s = (D u v).eval s*x := by
    simp only [A,eval_mul,hS,D,eval_add,eval_X,eval_C,eval_ofNat]
    ring
  have hB : (B u v j).eval s = (D u v).eval s*y := by
    simp [B,D,s,y,mixedPin]
    field_simp [sub_ne_zero.mpr hv]
    ring
  have hL : (L u h v j).eval s = 2*(D u v).eval s*(x-y) := by
    have hy : (L u h v j).eval s = 2*((A u h v).eval s-(B u v j).eval s) := by
      simp [L,A,B,S]; ring
    rw [hy,hA,hB]; ring
  have hR := mixedPin_inverse_identity p k q l r hp hq
  rw [← hX,← hY] at hR
  have hM : (M u h v j p k q l).eval s = (L u h v j).eval s*r := by
    simp only [M,eval_add,eval_sub,eval_mul,eval_C,hA,hB,hL]
    linear_combination -(D u v).eval s*hR
  have hsq : (r-x)^2=(x-p)^2+k := by
    change (r-mixedPin u h t)^2 = (mixedPin u h t-p)^2+k
    rw [hX]; unfold mixedPin
    field_simp [sub_ne_zero.mpr hp]; ring
  have hDis : (pinDiscriminant (u-p) h k).eval s = (2*s*(x-p))^2 + 4*k*s^2 := by
    have H : s^2 + 2*u*s - h = 2*s*x := by simpa [S] using hS
    simp only [pinDiscriminant,eval_add,eval_pow,eval_sub,eval_X,eval_mul,eval_C]
    have HH : s^2+2*(u-p)*s-h=2*s*(x-p) := by linarith only [H]
    rw [HH]
  change (obstruction u h v j p k q l).eval s = 0
  simp only [obstruction,eval_sub,eval_pow,eval_mul,eval_ofNat,eval_X,hM,hS,hDis]
  linear_combination 4*s^2*((L u h v j).eval s)^2*hsq

private theorem parameters_le_eight_of_first_ne {u h v j p k q l : ℝ} {T : Finset ℝ}
    (hh : 0 < h) (hk : 0 < k) (hne : (u,h) ≠ (v,j)) (hfirst : (u,h) ≠ (p,k))
    (hT : ∀ t ∈ T, t ≠ u ∧ t ≠ v ∧ ∃ r, r ≠ p ∧ r ≠ q ∧
      mixedPin u h t = mixedPin p k r ∧ mixedPin v j t = mixedPin q l r) :
    T.card ≤ 8 := by
  classical
  let f := obstruction u h v j p k q l
  let τ : ℝ ↪ ℝ := ⟨fun t => t-u,fun _ _ h => sub_left_inj.mp h⟩
  have hroots : (T.map τ).val ⊆ f.roots := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨hu,hv,r,hp,hq,hx,hy⟩ := hT t ht
    exact (Polynomial.mem_roots (obstruction_ne_zero hh hk hne hfirst)).mpr
      (obstruction_eval hu hv hp hq hx hy)
  exact (Finset.card_map (f := τ)).symm ▸
    ((card_le_degree_of_subset_roots hroots).trans (obstruction_natDegree ..))

/-- Any two different ordered pairs of distinct poles/residues have at most eight
parameters on the first curve whose image lies on the second curve. -/
theorem mixedPin_common_parameters_le_eight {u h v j p k q l : ℝ} {T : Finset ℝ}
    (hh : 0 < h) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hne : (u,h) ≠ (v,j)) (hdiff : ((u,h),(v,j)) ≠ ((p,k),(q,l)))
    (hT : ∀ t ∈ T, t ≠ u ∧ t ≠ v ∧ ∃ r, r ≠ p ∧ r ≠ q ∧
      mixedPin u h t = mixedPin p k r ∧ mixedPin v j t = mixedPin q l r) :
    T.card ≤ 8 := by
  by_cases hfirst : (u,h) = (p,k)
  · have hsecond : (v,j) ≠ (q,l) := fun he => hdiff (Prod.ext hfirst he)
    apply parameters_le_eight_of_first_ne hj hl (Ne.symm hne) hsecond
    intro t ht
    obtain ⟨hu,hv,r,hp,hq,hx,hy⟩ := hT t ht
    exact ⟨hv,hu,r,hq,hp,hy,hx⟩
  · exact parameters_le_eight_of_first_ne hh hk hne hfirst hT

end
end ErdosPinnedDistances
