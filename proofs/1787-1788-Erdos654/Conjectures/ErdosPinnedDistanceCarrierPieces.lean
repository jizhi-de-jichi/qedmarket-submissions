import Conjectures.ErdosPinnedDistanceCarrierDoubling

/-! Selecting one small-doubling piece on each source line. -/

namespace ErdosPinnedDistances
open Finset
open scoped Pointwise
noncomputable section
open Classical

private theorem maximal_piece_score {α : Type*} (A : Finset α)
    (good : Finset α → Prop) (empty : good ∅) (score : Finset α → ℝ)
    (hscore : ∀ R, 0 ≤ score R)
    (addScore : ∀ R ⊆ A, ∀ W ⊆ R, score R = score (R \ W) + score W)
    {d e : ℝ} (hd : 0 < d)
    (extract : ∀ R ⊆ A, e < score R → ∃ W ⊆ R, good W ∧ d ≤ W.card) :
    ∃ W ⊆ A, good W ∧ d*score A ≤ d*e + A.card*score W := by
  let pieces := A.powerset.filter good
  have hne : pieces.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty⟩⟩
  obtain ⟨W,hW,hmax⟩ := exists_max_image pieces score hne
  refine ⟨W,mem_powerset.mp (mem_filter.mp hW).1,(mem_filter.mp hW).2,?_⟩
  have bound (n : ℕ) (R : Finset α) (hR : R ⊆ A) (hn : R.card = n) :
      d*score R ≤ d*e + R.card*score W := by
    induction n using Nat.strong_induction_on generalizing R with
    | h n ih =>
      by_cases hs : score R ≤ e
      · linarith [mul_le_mul_of_nonneg_left hs hd.le,mul_nonneg (Nat.cast_nonneg R.card) (hscore W)]
      obtain ⟨U,hU,hg,hu⟩ := extract R hR (lt_of_not_ge hs)
      have huc : 0 < U.card := by exact_mod_cast (hd.trans_le hu)
      have hcount := card_sdiff_add_card_eq_card hU
      have hprev := ih (R \ U).card (by omega) (R \ U) (sdiff_subset.trans hR) rfl
      have hM : score U ≤ score W := hmax U (mem_filter.mpr ⟨mem_powerset.mpr (hU.trans hR),hg⟩)
      have hcd : ((R \ U).card : ℝ) + U.card = R.card := by exact_mod_cast hcount
      rw [addScore R hR U hU]
      nlinarith only [hprev,mul_le_mul_of_nonneg_left hM hd.le,
        mul_le_mul_of_nonneg_right hu (hscore W),
        congrArg (fun x : ℝ => x*score W) hcd]
  exact bound A.card A Subset.rfl rfl

theorem carrier_affine_sumset_card (A : Finset ℝ) {a : ℝ} (h : a ≠ 0) (o : ℝ) :
    ((A.image (fun x => o+a*x)) + (A.image (fun x => o+a*x))).card = (A+A).card := by
  have he : A.image (fun x => o+a*x) + A.image (fun x => o+a*x) =
      (A+A).image (fun u => 2*o+a*u) := by
    ext z
    constructor
    · intro hz
      obtain ⟨p,hp,q,hq,rfl⟩ := mem_add.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
      exact mem_image.mpr ⟨x+y,add_mem_add hx hy,by ring⟩
    · intro hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hp
      refine mem_add.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,?_⟩
      ring
  rw [he,card_image_of_injective]
  exact fun _ _ eq => (mul_right_inj' h).mp (add_left_cancel eq)

private theorem affine_inj {a : ℝ} (ha : a ≠ 0) (o : ℝ) :
    Function.Injective (fun x => o+a*x) :=
  fun _ _ e => (mul_right_inj' ha).mp (add_left_cancel e)

/-- Extract a source-coordinate piece when the images of its points in one target
form a dense reflected-partner graph. -/
theorem affine_reflected_piece (R B : Finset ℝ) (hR : R.Nonempty) (hB : B.Nonempty)
    {a : ℝ} (ha : a ≠ 0) (o : ℝ) {k l : ℝ} (hk : 1 ≤ k) (hs : (B.card : ℝ) ≤ l*R.card)
    (dense : (R.card : ℝ)*B.card ≤ k * ∑ b ∈ B,
      (((R.image (fun x => o+a*x)).filter (fun u => 2*u-b ∈ B)).card : ℝ)) :
    ∃ W ⊆ R, (R.card : ℝ) ≤ 4*k*W.card ∧ ((W+W).card : ℝ) ≤
      (16*k^2*(64*k^2)^2*l^2)^2*W.card := by
  let f := fun x => o+a*x
  have hinj := affine_inj ha o
  have H := card_image_of_injective R hinj
  obtain ⟨U,hU,hc,hu⟩ := reflected_small_doubling_piece (hR.image f) hB hk
    (by rwa [show (R.image f).card = R.card from H]) (by rwa [show (R.image f).card = R.card from H])
  let W := R.filter (fun x => f x ∈ U)
  have im : W.image f = U := by
    ext u
    constructor
    · rintro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hv).2
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp (hU h)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hv,h⟩)
  have Wc : U.card = W.card := im ▸ card_image_of_injective W hinj
  refine ⟨W,filter_subset ..,?_,?_⟩
  · rwa [← Wc,← H]
  · rwa [← carrier_affine_sumset_card W ha o, ← Wc, show W.image (fun x => o+a*x) = U from im]


private theorem midpoint_density (U B : Finset ℝ) (k : ℝ)
    (rich : ∀ u ∈ U, (B.card : ℝ) ≤ k*((B.filter (fun b => 2*u-b ∈ B)).card : ℝ)) :
    (U.card : ℝ)*B.card ≤ k*∑ b ∈ B, ((U.filter (fun u => 2*u-b ∈ B)).card : ℝ) := by
  have count : (∑ u ∈ U, (B.filter (fun b => 2*u-b ∈ B)).card) =
      ∑ b ∈ B, (U.filter (fun u => 2*u-b ∈ B)).card := by
    convert sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := U) (t := B) (fun u b => 2*u-b ∈ B) using 1
    all_goals apply sum_congr rfl; intro _ _; congr 1
  have h := sum_le_sum rich
  rw [sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum,count,Nat.cast_sum] at h
  exact h

set_option maxHeartbeats 700000 in
/-- One small-doubling source piece captures a definite proportion of the popular
coordinates whenever their mean per target exceeds t. A perpendicular target may
be given the empty E. Here E j contains the source abscissae of the popular projections. -/
theorem select_reflected_source_piece {ι : Type*} (A : Finset ℝ) (J : Finset ι)
    (E B : ι → Finset ℝ) (a o : ι → ℝ) {t k l : ℝ} (ht : 0 < t) (hk : 1 ≤ k)
    (hl : 0 ≤ l) (ha : ∀ j ∈ J, (E j).Nonempty → a j ≠ 0)
    (hb : ∀ j ∈ J, (B j).Nonempty) (hs : ∀ j ∈ J, ((B j).card : ℝ) ≤ l*t)
    (hpop : ∀ j ∈ J, ∀ x ∈ E j, ((B j).card : ℝ) ≤ k *
      (((B j).filter (fun b => 2*(o j+a j*x)-b ∈ B j)).card : ℝ)) :
    ∃ W ⊆ A, ((W+W).card : ℝ) ≤ (16*k^2*(64*k^2)^2*l^2)^2*W.card ∧
      t*(∑ j ∈ J, ((A ∩ E j).card : ℝ)) ≤ t*(J.card*t) +
        4*k*A.card*(∑ j ∈ J, ((W ∩ E j).card : ℝ)) := by
  let C := (16*k^2*(64*k^2)^2*l^2)^2
  let score := fun (R : Finset ℝ) => ∑ j ∈ J, ((R ∩ E j).card : ℝ)
  let good := fun (W : Finset ℝ) => ((W+W).card : ℝ) ≤ C*W.card
  have hpos : 0 < 4*k := by linarith
  have add (R : Finset ℝ) (_ : R ⊆ A) (W : Finset ℝ) (hW : W ⊆ R) :
      score R = score (R \ W) + score W := by
    simp only [score,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have he : (R ∩ E j) \ (W ∩ E j) = (R \ W) ∩ E j := by ext; simp; tauto
    have hs' : W ∩ E j ⊆ R ∩ E j := inter_subset_inter_right hW
    have h := card_sdiff_add_card_eq_card hs'
    rw [he] at h
    exact_mod_cast h.symm
  have extract (R : Finset ℝ) (_ : R ⊆ A) (he : J.card*t < score R) :
      ∃ W ⊆ R, good W ∧ t/(4*k) ≤ W.card := by
    have hx : ∃ j ∈ J, t < ((R ∩ E j).card : ℝ) := by
      by_contra! hn
      exact he.not_ge (by simpa [score] using sum_le_sum hn)
    obtain ⟨j,hj,hbig⟩ := hx
    let D := R ∩ E j
    have hD : D.Nonempty := card_pos.mp (by exact_mod_cast ht.trans hbig)
    have ha' := ha j hj (hD.mono inter_subset_right)
    have hl' : ((B j).card : ℝ) ≤ l*D.card := (hs j hj).trans (mul_le_mul_of_nonneg_left hbig.le hl)
    let f := fun x => o j+a j*x
    have edge (u) (hu : u ∈ D.image f) : ((B j).card : ℝ) ≤
        k*(((B j).filter (fun b => 2*u-b ∈ B j)).card : ℝ) := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact hpop j hj x (mem_inter.mp hx).2
    have hden := midpoint_density (D.image f) (B j) k edge
    rw [card_image_of_injective D (affine_inj ha' (o j))] at hden
    obtain ⟨W,hW,hsize,hd⟩ := affine_reflected_piece D (B j) hD (hb j hj) ha' (o j) hk hl' hden
    exact ⟨W,hW.trans inter_subset_left,hd,(div_le_iff₀ hpos).mpr (by dsimp [D] at hsize; linarith only [hbig,hsize])⟩
  have hempty : good ∅ := by change (((∅ : Finset ℝ)+∅).card : ℝ) ≤ C*(∅ : Finset ℝ).card; simp
  obtain ⟨W,hW,hg,hscore⟩ := maximal_piece_score A good hempty score
    (fun _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) add (div_pos ht hpos) extract
  refine ⟨W,hW,hg,?_⟩
  change t*score A ≤ t*(J.card*t) + 4*k*A.card*score W
  have hc := mul_le_mul_of_nonneg_left hscore hpos.le
  field_simp [hpos.ne'] at hc
  nlinarith only [hc]

end
end ErdosPinnedDistances
