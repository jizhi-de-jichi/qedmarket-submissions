import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Tactic

/-! A dense bipartite reflection graph contains a large piece with small doubling.
This is the extraction step used for the popular midpoints in Appendix B. -/

namespace ErdosPinnedDistances
open Finset
open scoped Pointwise
noncomputable section
open Classical

private def commonTargets {α β : Type*} (B : Finset β) (r : α → β → Prop) (x z : α) :=
  B.filter (fun y => r x y ∧ r z y)

/-- Given a bipartite graph of density at least 1/k, find a large neighborhood S and
a subset W retaining half of it. Every pair in W has many two-step paths through S
whose two links each have many common targets. -/
private theorem rich_bridge_set {α β : Type*} {A : Finset α} {B : Finset β}
    (ha : A.Nonempty) (hb : B.Nonempty) (r : α → β → Prop) {k : ℝ} (hk : 1 ≤ k)
    (dense : (A.card : ℝ)*B.card ≤ k * ∑ y ∈ B, ((A.filter (fun x => r x y)).card : ℝ)) :
    ∃ S ⊆ A, ∃ W ⊆ S,
      (A.card : ℝ) ≤ 2*k*S.card ∧ (S.card : ℝ) ≤ 2*W.card ∧
      ∀ x ∈ W, ∀ y ∈ W,
        (S.card : ℝ) ≤ 2*((S.filter (fun z =>
          (B.card : ℝ) ≤ 64*k^2*(commonTargets B r x z).card ∧
          (B.card : ℝ) ≤ 64*k^2*(commonTargets B r y z).card)).card : ℝ) := by
  let K := 64*k^2
  let bad := fun x z => K*(commonTargets B r x z).card < B.card
  let D := (A ×ˢ A).filter (fun q => bad q.1 q.2)
  let has := fun (q : α × α) y => r q.1 y ∧ r q.2 y
  let N := fun y => A.filter (fun x => r x y)
  let d := fun y => (D.filter (fun q => has q y)).card
  have hK : 0 < K := by dsimp [K]; positivity
  have hAp : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hD : (D.card : ℝ) ≤ (A.card : ℝ)^2 := by
    have h := card_le_card (filter_subset (fun q : α × α => bad q.1 q.2) (A ×ˢ A))
    rw [card_product,← sq] at h
    exact_mod_cast h
  have counts : (∑ y ∈ B, (d y : ℝ)) = ∑ q ∈ D, ((commonTargets B r q.1 q.2).card : ℝ) := by
    exact_mod_cast (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := D) (t := B) has).symm
  have sparse : K * ∑ y ∈ B, (d y : ℝ) ≤ B.card*(A.card : ℝ)^2 := by
    rw [counts,mul_sum]
    calc
      _ ≤ ∑ _q ∈ D, (B.card : ℝ) := sum_le_sum fun q hq => ((mem_filter.mp hq).2 : bad q.1 q.2).le
      _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg B.card)
  have total : (∑ y ∈ B, ((A.card : ℝ)^2 + K*d y)) ≤
      ∑ y ∈ B, 2*k*A.card*(N y).card := by
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    simp only [sum_const,nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left dense (le_of_lt hAp)
    dsimp [N]
    nlinarith only [sparse,h]
  obtain ⟨v,_,hv⟩ := exists_le_of_sum_le hb total
  let S := N v
  have hS : S ⊆ A := filter_subset ..
  have hSv : (A.card : ℝ) ≤ 2*k*S.card := by
    change _ ≤ 2*k*(N v).card
    nlinarith only [hv,hAp,mul_nonneg hK.le (Nat.cast_nonneg (d v))]
  have hSv' : 0 < (S.card : ℝ) := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*k by linarith) h]
  have hbad : 16*(d v : ℝ) ≤ (S.card : ℝ)^2 := by
    change (A.card : ℝ)^2 + 64*k^2*d v ≤ 2*k*A.card*S.card at hv
    have h1 := mul_le_mul_of_nonneg_right hSv (show 0 ≤ 2*k*S.card by positivity)
    have hk' : 0 < k^2 := by positivity
    by_contra! hn
    nlinarith only [hv,h1,mul_lt_mul_of_pos_left hn hk',sq_nonneg (A.card : ℝ)]
  let degree := fun x => (S.filter (bad x)).card
  have size_bad : ∑ x ∈ S, degree x = d v := by
    have heq : (S ×ˢ S).filter (fun q => bad q.1 q.2) = D.filter (fun q => has q v) := by
      ext q
      simp only [S,N,D,has,mem_filter,mem_product]
      tauto
    conv_rhs =>
      rw [← show ((S ×ˢ S).filter (fun q => bad q.1 q.2)).card = d v from congrArg card heq,
        card_eq_sum_ones,sum_filter,sum_product]
    apply sum_congr rfl
    intro x _
    rw [show degree x = (S.filter (bad x)).card from rfl,card_eq_sum_ones,sum_filter]
  let W := S.filter (fun x => 4*(degree x : ℝ) ≤ S.card)
  have hW : W ⊆ S := filter_subset ..
  have rem : ((S \ W).card : ℝ) = (S.card : ℝ) - W.card := by
    rw [card_sdiff_of_subset hW,Nat.cast_sub (card_le_card hW)]
  have hWsize : (S.card : ℝ) ≤ 2*W.card := by
    have h1 : ((S \ W).card : ℝ) * S.card ≤ 4*∑ x ∈ S \ W, (degree x : ℝ) := by
      rw [mul_sum, ← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun x hx => le_of_lt (lt_of_not_ge (fun h =>
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)))
    have h2 : (∑ x ∈ S \ W, (degree x : ℝ)) ≤ d v := by
      rw [← size_bad,Nat.cast_sum]
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
    rw [rem] at h1
    by_contra! hn
    nlinarith only [h1,h2,hbad,mul_lt_mul_of_pos_right hn hSv',sq_nonneg (S.card : ℝ)]
  refine ⟨S,hS,W,hW,hSv,hWsize,?_⟩
  intro x hx y hy
  let T := S.filter (fun z => ¬bad x z ∧ ¬bad y z)
  have hT : T ⊆ S := filter_subset ..
  have hcov : S \ T ⊆ S.filter (bad x) ∪ S.filter (bad y) := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    simp only [T,mem_filter,hz,true_and,not_and,not_not] at hn
    by_cases h : bad x z
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,hn h⟩)
  have hc := (card_le_card hcov).trans (card_union_le _ _)
  have hs : (S.card : ℝ) - T.card ≤ degree x + degree y := by
    rw [card_sdiff_of_subset hT] at hc
    rw [← Nat.cast_sub (card_le_card hT)]
    exact_mod_cast (show S.card - T.card ≤ degree x + degree y from hc)
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  change 4*(degree x : ℝ) ≤ S.card at hx'
  change 4*(degree y : ℝ) ≤ S.card at hy'
  have hfinal : (S.card : ℝ) ≤ 2*T.card := by linarith
  simpa [T,bad,K] using hfinal


private def fourDiff (q : (ℝ × ℝ) × ℝ × ℝ) := (q.1.1-q.1.2+q.2.1-q.2.2)/2

private theorem reflected_path_count (B T : Finset ℝ) (x y : ℝ) (d : ℝ) (hd : x-y=d) :
    (∑ z ∈ T, (commonTargets B (fun a b => 2*a-b ∈ B) x z).card *
      (commonTargets B (fun a b => 2*a-b ∈ B) y z).card) ≤
      (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => fourDiff q = d)).card := by
  let choices z := (commonTargets B (fun a b => 2*a-b ∈ B) x z) ×ˢ
    (commonTargets B (fun a b => 2*a-b ∈ B) y z)
  let f : (Σ _ : ℝ, ℝ × ℝ) → (ℝ × ℝ) × ℝ × ℝ := fun ⟨z,a,b⟩ =>
    ((2*x-a,2*z-a),2*z-b,2*y-b)
  have maps : Set.MapsTo f (T.sigma choices) (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => fourDiff q = d)) := by
    rintro ⟨z,a,b⟩ h
    obtain ⟨_,ha,hb⟩ := (show z ∈ T ∧ a ∈ commonTargets B _ x z ∧ b ∈ commonTargets B _ y z by
      simpa only [mem_coe,mem_sigma,choices,mem_product] using h)
    simp only [commonTargets,mem_filter] at ha hb
    obtain ⟨_,hxa,hza⟩ := ha
    obtain ⟨_,hyb,hzb⟩ := hb
    exact mem_filter.mpr ⟨mk_mem_product (mk_mem_product hxa hza) (mk_mem_product hzb hyb),by
      dsimp [fourDiff,f]; linarith⟩
  have hinj : Function.Injective f := by
    rintro ⟨z,a,b⟩ ⟨Z,A,C⟩ h
    simp only [f,Prod.mk.injEq] at h
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h
    have e₁ : a = A := by linarith
    have e₂ : z = Z := by linarith
    have e₃ : b = C := by linarith
    subst A; subst Z; subst C
    rfl
  simpa only [card_sigma,choices,card_product] using card_le_card_of_injOn f maps hinj.injOn

/-- Quantitative small-difference subset from the popular-midpoint condition.
The edge from u to b means that b has reflected partner 2u-b in B. -/
theorem reflected_difference_piece {A B : Finset ℝ} (ha : A.Nonempty) (hb : B.Nonempty)
    {k : ℝ} (hk : 1 ≤ k) (dense : (A.card : ℝ)*B.card ≤
      k * ∑ b ∈ B, ((A.filter (fun x => 2*x-b ∈ B)).card : ℝ)) :
    ∃ W ⊆ A, (A.card : ℝ) ≤ 4*k*W.card ∧
      (A.card : ℝ)*(W-W).card ≤ 4*k*(64*k^2)^2 * (B.card : ℝ)^2 := by
  let r := fun (x b : ℝ) => 2*x-b ∈ B
  let K := 64*k^2
  let F := fun d => (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => fourDiff q = d)).card
  obtain ⟨S,hS,W,hW,hAS,hSW,bridges⟩ := rich_bridge_set ha hb r hk (by
    convert dense using 1
    congr 1
    apply sum_congr rfl
    intro y _
    congr 2
    ext x
    simp [r])
  refine ⟨W,hW.trans hS,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hSW (show 0 ≤ 2*k by linarith)]
  have hK : 0 < K := by dsimp [K]; positivity
  have hks : 0 ≤ k := by linarith
  have rich (d : ℝ) (hd : d ∈ W-W) :
      (S.card : ℝ)*(B.card : ℝ)^2 ≤ 2*K^2*(F d : ℝ) := by
    obtain ⟨x,hx,y,hy,hxy⟩ := mem_sub.mp hd
    let T := S.filter (fun z => (B.card : ℝ) ≤ K*(commonTargets B r x z).card ∧
      (B.card : ℝ) ≤ K*(commonTargets B r y z).card)
    have hT : (S.card : ℝ) ≤ 2*T.card := bridges x hx y hy
    let cnt := fun z => (commonTargets B r x z).card * (commonTargets B r y z).card
    have product (z : ℝ) (hz : z ∈ T) : (B.card : ℝ)^2 ≤ K^2 * (cnt z : ℝ) := by
      obtain ⟨_,hxz,hyz⟩ := mem_filter.mp hz
      have h := mul_le_mul hxz hyz (Nat.cast_nonneg _) (hxz.trans' (Nat.cast_nonneg _))
      dsimp [cnt]
      push_cast
      nlinarith only [h]
    have hsum := sum_le_sum product
    rw [sum_const,nsmul_eq_mul,← mul_sum] at hsum
    have hcount : (∑ z ∈ T, (cnt z : ℝ)) ≤ F d := by
      exact_mod_cast reflected_path_count B T x y d hxy
    nlinarith only [mul_le_mul_of_nonneg_right hT (sq_nonneg (B.card : ℝ)),
      hsum,mul_le_mul_of_nonneg_left hcount (sq_nonneg K)]
  have htotal : ∑ d ∈ W-W, (F d : ℝ) ≤ (B.card : ℝ)^4 := by
    have h := card_le_card (filter_subset (fun q => fourDiff q ∈ W-W) ((B ×ˢ B) ×ˢ (B ×ˢ B)))
    rw [← sum_card_fiberwise_eq_card_filter _ _ fourDiff,card_product,card_product] at h
    norm_cast
    convert h using 1; ring
  have h := sum_le_sum rich
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  have hBp : 0 < (B.card : ℝ)^2 := by exact sq_pos_of_pos (by exact_mod_cast hb.card_pos)
  apply (mul_le_mul_iff_left₀ hBp).mp
  change _ ≤ (4*k*K^2*(B.card : ℝ)^2)*_
  have hmid := h.trans (mul_le_mul_of_nonneg_left htotal (show 0 ≤ 2*K^2 by positivity))
  have hleft := mul_le_mul_of_nonneg_right hAS
    (show 0 ≤ ((W-W).card : ℝ)*(B.card : ℝ)^2 by positivity)
  nlinarith only [hleft,mul_le_mul_of_nonneg_left hmid (show 0 ≤ 2*k by positivity)]


/-- A dense reflected-partner relation between comparably sized coordinate sets supplies
the small-doubling piece needed for the projections onto common coordinates. -/
theorem reflected_small_doubling_piece {A B : Finset ℝ} (ha : A.Nonempty) (hb : B.Nonempty)
    {k l : ℝ} (hk : 1 ≤ k) (hsize : (B.card : ℝ) ≤ l*A.card)
    (dense : (A.card : ℝ)*B.card ≤ k * ∑ b ∈ B, ((A.filter (fun x => 2*x-b ∈ B)).card : ℝ)) :
    ∃ W ⊆ A, (A.card : ℝ) ≤ 4*k*W.card ∧
      ((W+W).card : ℝ) ≤ (16*k^2*(64*k^2)^2*l^2)^2 * W.card := by
  obtain ⟨W,hWA,hlarge,hdiff⟩ := reflected_difference_piece ha hb hk dense
  refine ⟨W,hWA,hlarge,?_⟩
  have ha' : (0 : ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hw' : (0 : ℝ) < W.card := by
    by_contra! h
    have hz : (W.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hz,mul_zero] at hlarge
    linarith
  let c := 4*k*(64*k^2)^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : ((W-W).card : ℝ) ≤ 16*k^2*(64*k^2)^2*l^2*W.card := by
    apply (mul_le_mul_iff_right₀ ha').mp
    calc
      _ ≤ c*(B.card : ℝ)^2 := hdiff
      _ ≤ c*(l*A.card)^2 := by gcongr
      _ = A.card * ((c*l^2)*A.card) := by ring
      _ ≤ A.card * ((c*l^2)*(4*k*W.card)) := by gcongr
      _ = _ := by dsimp [c]; ring
  have hr : ((W+W).card : ℝ)*W.card ≤ ((W-W).card : ℝ)^2 := by
    rw [sq]
    exact_mod_cast ruzsa_triangle_inequality_add_sub_sub W W W
  apply (mul_le_mul_iff_left₀ hw').mp
  calc
    _ ≤ ((W-W).card : ℝ)^2 := hr
    _ ≤ (16*k^2*(64*k^2)^2*l^2*W.card)^2 := by gcongr
    _ = _ := by ring

end
end ErdosPinnedDistances
