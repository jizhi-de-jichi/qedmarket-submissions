import Conjectures.ErdosPinnedDistanceConcentration

/-! Counts for ordered quadruples with three good bases, including all ordered projections. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

abbrev SamplePoint := Plane × Plane × Plane × Plane

def sampleCoord (q : SamplePoint) : Fin 4 → Plane :=
  ![q.1,q.2.1,q.2.2.1,q.2.2.2]

def goodSamples (P : Finset Plane) : Finset SamplePoint :=
  (P ×ˢ P ×ˢ P ×ˢ P).filter fun q => GoodTriple P q.1 q.2.1 q.2.2.1 q.2.2.2

theorem goodSamples_card (P : Finset Plane) : ((goodSamples P).card : ℝ) = quadrupleCount P := by
  unfold goodSamples quadrupleCount completions
  rw [← Finset.sum_boole]
  simp only [sum_product, ← Finset.sum_boole]

private theorem swap_first_sum (P : Finset Plane) (F : Plane → Plane → Plane → Plane → ℝ) :
    ∑ q ∈ goodSamples P, F q.1 q.2.1 q.2.2.1 q.2.2.2 =
      ∑ q ∈ goodSamples P, F q.1 q.2.2.1 q.2.1 q.2.2.2 := by
  let T (q : SamplePoint) : SamplePoint := (q.1,q.2.2.1,q.2.1,q.2.2.2)
  have inv (q : SamplePoint) : T (T q) = q := rfl
  have mem (q : SamplePoint) (hq : q ∈ goodSamples P) : T q ∈ goodSamples P := by
    simp only [goodSamples, mem_filter, mem_product] at hq ⊢
    obtain ⟨⟨hx,ha,hb,hc⟩,hg⟩ := hq
    exact ⟨⟨hx,hb,ha,hc⟩,hg.swap_first⟩
  exact sum_nbij' T T (fun q hq => mem q hq) (fun q hq => mem q hq)
    (fun q _ => inv q) (fun q _ => inv q) (fun _ _ => rfl)

private theorem swap_last_sum (P : Finset Plane) (F : Plane → Plane → Plane → Plane → ℝ) :
    ∑ q ∈ goodSamples P, F q.1 q.2.1 q.2.2.1 q.2.2.2 =
      ∑ q ∈ goodSamples P, F q.1 q.2.1 q.2.2.2 q.2.2.1 := by
  let T (q : SamplePoint) : SamplePoint := (q.1,q.2.1,q.2.2.2,q.2.2.1)
  have inv (q : SamplePoint) : T (T q) = q := rfl
  have mem (q : SamplePoint) (hq : q ∈ goodSamples P) : T q ∈ goodSamples P := by
    simp only [goodSamples, mem_filter, mem_product] at hq ⊢
    obtain ⟨⟨hx,ha,hb,hc⟩,hg⟩ := hq
    exact ⟨⟨hx,ha,hc,hb⟩,hg.swap_last⟩
  exact sum_nbij' T T (fun q hq => mem q hq) (fun q hq => mem q hq)
    (fun q _ => inv q) (fun q _ => inv q) (fun _ _ => rfl)

private theorem sum_two_base (P : Finset Plane) (F : Plane → Plane → Plane → ℝ) :
    ∑ q ∈ goodSamples P, F q.1 q.2.1 q.2.2.1 =
      ∑ x ∈ P, ∑ a ∈ P, ∑ b ∈ P, (completions P x a b : ℝ) * F x a b := by
  unfold goodSamples completions
  rw [sum_filter]
  simp only [sum_product]
  apply sum_congr rfl fun x _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]

/-- For any distinct two coordinates, the unnormalized projected law is dominated by
twice the uniform counting measure on all ordered pairs. -/
theorem good_projection_le {P : Finset Plane} (h : NoThreeCollinear P) (i j : Fin 4) (hij : i ≠ j)
    (f : Plane → Plane → ℝ) (hf : ∀ x y, 0 ≤ f x y) :
    ∑ q ∈ goodSamples P, f (sampleCoord q i) (sampleCoord q j) ≤
      2 * ∑ x ∈ P, ∑ y ∈ P, f x y := by
  let Q (i j : Fin 4) (g : Plane → Plane → ℝ) :=
    ∑ q ∈ goodSamples P, g (sampleCoord q i) (sampleCoord q j)
  let B (g : Plane → Plane → ℝ) := 2 * ∑ x ∈ P, ∑ y ∈ P, g x y
  have h01 (g : Plane → Plane → ℝ) (hg : ∀ x y, 0 ≤ g x y) : Q 0 1 g ≤ B g := by
    change (∑ q ∈ goodSamples P, (fun x a _ => g x a) q.1 q.2.1 q.2.2.1) ≤ _
    rw [sum_two_base P (fun x a _ => g x a)]
    unfold B
    simp_rw [← sum_mul, ← Nat.cast_sum, pin_base_multiplicity, mul_sum]
    apply sum_le_sum fun x _ => sum_le_sum fun a _ => ?_
    split <;> simp [hg]
  have h12 (g : Plane → Plane → ℝ) (hg : ∀ x y, 0 ≤ g x y) : Q 1 2 g ≤ B g := by
    change (∑ q ∈ goodSamples P, (fun _ a b => g a b) q.1 q.2.1 q.2.2.1) ≤ _
    rw [sum_two_base P (fun _ a b => g a b),sum_comm]
    conv_lhs => enter [2,a]; rw [sum_comm]
    unfold B
    simp_rw [← sum_mul, ← Nat.cast_sum, mul_sum]
    exact sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast base_base_multiplicity h a b) (hg a b)
  have forward (u v : Fin 4) (huv : u < v) (g : Plane → Plane → ℝ) (hg : ∀ x y, 0 ≤ g x y) :
      Q u v g ≤ B g := by
    have e02 : Q 0 2 g = Q 0 1 g := swap_first_sum P (fun x _ b _ => g x b)
    have e03 : Q 0 3 g = Q 0 2 g := swap_last_sum P (fun x _ _ c => g x c)
    have e13 : Q 1 3 g = Q 1 2 g := swap_last_sum P (fun _ a _ c => g a c)
    have e23 : Q 2 3 g = Q 1 3 g := swap_first_sum P (fun _ _ b c => g b c)
    fin_cases u <;> fin_cases v <;> first
      | exact h01 g hg | exact h12 g hg | exact e02.trans_le (h01 g hg)
      | exact (e03.trans e02).trans_le (h01 g hg) | exact e13.trans_le (h12 g hg)
      | exact (e23.trans e13).trans_le (h12 g hg) | contradiction
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact forward i j hlt f hf
  · have hh := forward j i hgt (fun a b => f b a) (fun a b => hf b a)
    change Q j i (fun a b => f b a) ≤ B f
    unfold B at hh ⊢
    rwa [sum_comm] at hh

def nearSamples (P A : Finset Plane) := (goodSamples P).filter fun q => ∀ i, sampleCoord q i ∈ A

theorem goodSamples_coord_mem {P : Finset Plane} {q : SamplePoint} (hq : q ∈ goodSamples P)
    (i : Fin 4) : sampleCoord q i ∈ P := by
  obtain ⟨x,a,b,c⟩ := q
  obtain ⟨hx,ha,hb,hc⟩ := (show x∈P ∧ a∈P ∧ b∈P ∧ c∈P by
    simpa only [mem_product] using (mem_filter.mp hq).1)
  fin_cases i <;> assumption

theorem discarded_samples_le {P : Finset Plane} (h : NoThreeCollinear P) (A : Finset Plane) :
    ((goodSamples P).card : ℝ) - (nearSamples P A).card ≤
      8 * P.card * ((P \ A).card : ℝ) := by
  let G := goodSamples P
  let Q := nearSamples P A
  have hsub : Q ⊆ G := filter_subset ..
  have hdiff : ((G \ Q).card : ℝ) = (G.card : ℝ) - Q.card := by
    rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
  change (G.card : ℝ) - Q.card ≤ _
  have hfilter : G \ Q = G.filter (fun q => q ∉ Q) := by ext; simp
  rw [← hdiff,hfilter, ← sum_boole (s := G) (p := fun q => q ∉ Q)]
  let bad (i : Fin 4) (q : SamplePoint) : ℝ := if sampleCoord q i ∈ P \ A then 1 else 0
  have coord (i : Fin 4) : ∑ q ∈ G, bad i q ≤ 2 * P.card * ((P \ A).card : ℝ) := by
    obtain ⟨j,hj⟩ := exists_ne i
    have hh := good_projection_le h i j hj.symm
      (fun x _ => if x ∈ P \ A then 1 else 0) (fun x _ => by split <;> norm_num)
    change _ ≤ 2 * (∑ x ∈ P, ∑ _y ∈ P, (if x ∈ P \ A then 1 else 0 : ℝ)) at hh
    have hf : P.filter (fun x => x ∈ P \ A) = P \ A := by
      ext; simp
    refine hh.trans_eq ?_
    simp only [sum_const, nsmul_eq_mul, ← mul_sum, sum_boole, hf]
    ring
  calc
    _ ≤ ∑ q ∈ G, ∑ i, bad i q := by
      apply sum_le_sum
      intro q hq
      split
      · rename_i hn
        have badQ : ¬ ∀ i, sampleCoord q i ∈ A := fun hh => hn (mem_filter.mpr ⟨hq,hh⟩)
        obtain ⟨i,hi⟩ := not_forall.mp badQ
        have hb : bad i q = 1 := by simp [bad,goodSamples_coord_mem hq i,hi]
        exact hb ▸ single_le_sum (f := fun k => bad k q)
          (fun _ _ => by unfold bad; split <;> norm_num) (mem_univ i)
      · exact sum_nonneg (fun _ _ => by unfold bad; split <;> norm_num)
    _ = ∑ i, ∑ q ∈ G, bad i q := sum_comm
    _ ≤ ∑ _i : Fin 4, 2 * P.card * ((P \ A).card : ℝ) := sum_le_sum (fun i _ => coord i)
    _ = _ := by simp; ring

theorem near_projection_le {P A : Finset Plane} (h : NoThreeCollinear P) (hA : A ⊆ P)
    (i j : Fin 4) (hij : i ≠ j) (f : Plane → Plane → ℝ) (hf : ∀ x y, 0 ≤ f x y) :
    ∑ q ∈ nearSamples P A, f (sampleCoord q i) (sampleCoord q j) ≤
      2 * ∑ x ∈ A, ∑ y ∈ A, f x y := by
  let f' (x y : Plane) : ℝ := if x ∈ A ∧ y ∈ A then f x y else 0
  have hpos (x y : Plane) : 0 ≤ f' x y := by dsimp [f']; split <;> simp [hf]
  have hsub : nearSamples P A ⊆ goodSamples P := filter_subset ..
  calc
    _ = ∑ q ∈ nearSamples P A, f' (sampleCoord q i) (sampleCoord q j) := by
      apply sum_congr rfl
      intro q hq
      simp [f',(mem_filter.mp hq).2 i,(mem_filter.mp hq).2 j]
    _ ≤ ∑ q ∈ goodSamples P, f' (sampleCoord q i) (sampleCoord q j) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hpos ..)
    _ ≤ _ := by
      refine (good_projection_le h i j hij f' hpos).trans_eq ?_
      congr 1
      symm
      calc
        _ = ∑ x ∈ A, ∑ y ∈ A, f' x y := by
          apply sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
          simp [f',hx,hy]
        _ = _ := by
          have inner (x : Plane) : ∑ y ∈ A, f' x y = ∑ y ∈ P, f' x y :=
            sum_subset hA (fun y _ hy => by simp [f',hy])
          simp_rw [inner]
          exact sum_subset hA (fun x _ hx => by simp [f',hx])
end
end ErdosPinnedDistances
