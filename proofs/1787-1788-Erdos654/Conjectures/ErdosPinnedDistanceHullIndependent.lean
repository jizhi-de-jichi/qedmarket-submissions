import Conjectures.ErdosPinnedDistanceHullAverages
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.Ring.Pow

/-! Compare fixed-size uniform subsets to independent uniform sampled sites. -/

namespace ErdosPinnedDistances
namespace HullSampling
open Finset
noncomputable section
open Classical

def sampleSites {m : ℕ} (x : Fin m → Plane) : Finset Plane := univ.image x

def independentAverage (P : Finset Plane) (m : ℕ) (f : (Fin m → Plane) → ℝ) : ℝ :=
  (∑ v : Fin m → P, f (fun i => (v i : Plane))) / (P.card:ℝ)^m

private theorem many_enumerations (P S : Finset Plane) {m : ℕ} (hS : S ⊆ P) (hs : S.card=m) :
    m.factorial ≤ (univ.filter (fun v : Fin m → P => sampleSites (fun i => (v i : Plane)) = S)).card := by
  let T := univ.filter (fun v : Fin m → P => sampleSites (fun i => (v i : Plane)) = S)
  let lift (e : Fin m ≃ S) (i : Fin m) : P := ⟨e i, hS (e i).property⟩
  have mem (e : Fin m ≃ S) : lift e ∈ T := by
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (e i).property
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  let g (e : Fin m ≃ S) : T := ⟨lift e,mem e⟩
  have hinj : Function.Injective g := by
    intro e e' h
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact congrArg (fun q : T => (q.val i : Plane)) h
  have hc := Fintype.card_le_of_injective g hinj
  simpa only [Fintype.card_equiv (Finset.equivFinOfCardEq hs).symm,Fintype.card_fin,Fintype.card_coe,T] using hc

private theorem falling_fraction {n m : ℕ} (hm : 0 < m) (hn : 2*m^2 ≤ n) :
    (n:ℝ)^m ≤ 2*n.descFactorial m := by
  have hmn : m ≤ n := by nlinarith [Nat.le_mul_self m]
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hm' : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hd : ((n:ℝ)-m)^m ≤ n.descFactorial m := by
    have h : (n-m)^m ≤ n.descFactorial m := (Nat.pow_le_pow_left (by omega : n-m ≤ n+1-m) m).trans
      (n.pow_sub_le_descFactorial m)
    rw [← Nat.cast_sub hmn (R := ℝ)]
    exact_mod_cast h
  have he : -2 ≤ -((m:ℝ)/n) := by have hh := (div_le_one hn').mpr hmn'; linarith
  have hbern := one_add_mul_le_pow he m
  have hfrac : (1/2:ℝ) ≤ (1-(m:ℝ)/n)^m := by
    have H : (m:ℝ)*((m:ℝ)/n) ≤ 1/2 := by
      rw [← mul_div_assoc,div_le_div_iff₀ hn' (by norm_num)]
      exact_mod_cast (by nlinarith : m*m*2 ≤ 1*n)
    rw [← sub_eq_add_neg] at hbern
    linarith only [H,hbern]
  have hmul := mul_le_mul_of_nonneg_right hfrac (pow_nonneg hn'.le m)
  rw [← mul_pow,sub_mul,one_mul,div_mul_cancel₀ _ hn'.ne'] at hmul
  linarith only [hd,hmul]

/-- Every statistic depending on the unordered support of independent draws captures
at least half its uniform-without-replacement expectation when n ≥ 2m². -/
theorem half_average_independent (P : Finset Plane) (m : ℕ) (hm : 0 < m) (hn : 2*m^2 ≤ P.card)
    (f : Finset Plane → ℝ) (hf : ∀ S, 0 ≤ f S) :
    sampleAverage P m f / 2 ≤ independentAverage P m (fun x => f (sampleSites x)) := by
  let T := P.powersetCard m
  let support (v : Fin m → P) := sampleSites fun i => (v i : Plane)
  have hrow (S : Finset Plane) (hs : S ∈ T) : (m.factorial:ℝ)*f S ≤
      ∑ v ∈ univ.filter (support · = S), f (support v) := by
    have hmN := many_enumerations P S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2
    have he : ∑ v ∈ univ.filter (support · = S), f (support v) =
        ((univ.filter (support · = S)).card:ℝ)*f S := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl (fun v hv => congrArg f (mem_filter.mp hv).2)
    rw [he]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmN) (hf S)
  have H : (m.factorial:ℝ)*(∑ S ∈ T, f S) ≤ ∑ v : Fin m → P, f (support v) := by
    rw [mul_sum]
    apply (sum_le_sum hrow).trans
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun v _ _ => hf _)
  have h1 := falling_fraction hm hn
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at h1
  have hmn : m ≤ P.card := by nlinarith [Nat.le_mul_self m]
  have hn' : (0:ℝ) < P.card := by exact_mod_cast (show 0 < P.card by omega)
  have hcf : (0:ℝ) < P.card.choose m := by exact_mod_cast Nat.choose_pos hmn
  unfold sampleAverage independentAverage
  rw [div_div,div_le_div_iff₀ (by positivity) (pow_pos hn' _)]
  have H' := mul_le_mul_of_nonneg_right H (show 0 ≤ (P.card.choose m:ℝ)*2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 (sum_nonneg (s := T) fun S _ => hf S)
  change (∑ S ∈ T, f S)*(P.card:ℝ)^m ≤ (∑ v, f (support v))*_
  exact h2.trans (by convert H' using 1; ring)

end
end HullSampling
end ErdosPinnedDistances
