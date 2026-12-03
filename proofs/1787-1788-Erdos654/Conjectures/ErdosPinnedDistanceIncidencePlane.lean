import Conjectures.ErdosPinnedDistanceIncidenceMoment

/-! Frame coordinates for mixed incidences on an arbitrary line of the Euclidean plane. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

/-- Coordinates in the direction `v` and its quarter turn, both scaled by `‖v‖`. -/
def lineFrame (o v z : Plane) : ℝ × ℝ :=
  ((z 0-o 0)*v 0 + (z 1-o 1)*v 1, (z 1-o 1)*v 0 - (z 0-o 0)*v 1)

/-- Sites on the line through `o` in the direction `v`. -/
def carrierSites (P : Finset Plane) (o v : Plane) := P.filter (fun z => (lineFrame o v z).2 = 0)

private theorem dir_pos {v : Plane} (hv : v ≠ 0) : 0 < v 0^2+v 1^2 := by
  by_contra! hn
  have ha : v 0 = 0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  have hb : v 1 = 0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  exact hv (PiLp.ext (by intro i; fin_cases i <;> assumption))

private theorem frame_inj (o : Plane) {v : Plane} (hv : v ≠ 0) : Function.Injective (lineFrame o v) := by
  intro z w he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp [lineFrame] at hx hy
  have h₀ : (z 0-w 0)*(v 0^2+v 1^2) = 0 := by linear_combination v 0*hx-v 1*hy
  have h₁ : (z 1-w 1)*(v 0^2+v 1^2) = 0 := by linear_combination v 1*hx+v 0*hy
  apply PiLp.ext; intro i; fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right (dir_pos hv).ne')
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right (dir_pos hv).ne')

private theorem frame_dist (o v x y : Plane) :
    ((lineFrame o v x).1 - (lineFrame o v y).1)^2 + ((lineFrame o v x).2 - (lineFrame o v y).2)^2 =
      (v 0^2+v 1^2)*dist x y^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp only [Real.dist_eq,sq_abs,lineFrame]; ring

private theorem frame_axis_incidence {o v x y z : Plane}
    (hx : (lineFrame o v x).2 = 0) (hy : (lineFrame o v y).2 = 0)
    (hz : (lineFrame o v z).2 ≠ 0) (hd : dist x y = dist x z) :
    (lineFrame o v y).1 ≠ (lineFrame o v z).1 ∧
    (lineFrame o v x).1 = mixedPin (lineFrame o v z).1 ((lineFrame o v z).2^2) (lineFrame o v y).1 := by
  apply (horizontal_incidence_iff _ _ _ _ hz).mp
  have h := (frame_dist o v x y).trans ((congrArg (fun d : ℝ => (v 0^2+v 1^2)*d^2) hd).trans
    (frame_dist o v x z).symm)
  simpa [hx,hy] using h

private def frameParameter (o v z : Plane) := ((lineFrame o v z).1,(lineFrame o v z).2^2)

/-- Frame coordinates count every off-axis function at most twice. -/
private theorem frame_count {o v : Plane} (hv : v ≠ 0) (P : Finset Plane) :
    let A := carrierSites P o v
    let X := A.image (fun z => (lineFrame o v z).1)
    let F := (P \ A).image (frameParameter o v)
    mixedLineIncidences P A ≤ 2*∑ t ∈ X, ((activePins X F t).card : ℝ) := by
  classical
  intro A X F
  let B := P \ A
  let x (z) := (lineFrame o v z).1
  let f := frameParameter o v
  have hA {z} (hz : z ∈ A) : (lineFrame o v z).2 = 0 := (mem_filter.mp hz).2
  have hB {z} (hz : z ∈ B) : (lineFrame o v z).2 ≠ 0 := fun h =>
    (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)
  have hinj : Set.InjOn x (A : Set Plane) := fun z hz w hw he =>
    frame_inj o hv (Prod.ext he ((hA hz).trans (hA hw).symm))
  have pin (y z) (hy : y ∈ A) (hz : z ∈ B) :
      (A.filter (fun a => dist a y = dist a z)).card ≤
      (if f z ∈ activePins X F (x y) then 1 else 0) := by
    let W := A.filter (fun a => dist a y = dist a z)
    by_cases hW : W.Nonempty
    · obtain ⟨a,ha⟩ := hW
      obtain ⟨ha',he⟩ := mem_filter.mp ha
      obtain ⟨hneq,hpin⟩ := frame_axis_incidence (hA ha') (hA hy) (hB hz) he
      have hf : f z ∈ activePins X F (x y) :=
        mem_filter.mpr ⟨mem_image_of_mem _ hz,hneq,hpin ▸ mem_image_of_mem x ha'⟩
      simp only [hf,ite_true]; apply card_le_one.mpr
      intro r hr s hs
      obtain ⟨hr',he₁⟩ := mem_filter.mp hr
      obtain ⟨hs',he₂⟩ := mem_filter.mp hs
      exact hinj hr' hs' (((frame_axis_incidence (hA hr') (hA hy) (hB hz) he₁).2).trans
        (frame_axis_incidence (hA hs') (hA hy) (hB hz) he₂).2.symm)
    · have he : W.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hW)
      change W.card ≤ _
      rw [he]; exact Nat.zero_le _
  have two (t : ℝ) : (B.filter fun z => f z ∈ activePins X F t).card ≤ 2*(activePins X F t).card := by
    let tag (z : Plane) := (decide ((lineFrame o v z).2 < 0),f z)
    calc
      _ ≤ ((univ : Finset Bool) ×ˢ activePins X F t).card := by
        apply card_le_card_of_injOn tag
        · intro z hz; exact mem_product.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
        · intro z _ w _ he
          have he₀ : (lineFrame o v z).1 = (lineFrame o v w).1 := congrArg (fun k : Bool × (ℝ × ℝ) => k.2.1) he
          have he₁ : (lineFrame o v z).2^2 = (lineFrame o v w).2^2 := congrArg (fun k : Bool × (ℝ × ℝ) => k.2.2) he
          have he₂ : decide ((lineFrame o v z).2<0) = decide ((lineFrame o v w).2<0) := congrArg Prod.fst he
          apply frame_inj o hv (Prod.ext he₀ ?_)
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp he₁ with h | h
          · exact h
          · by_cases hs : (lineFrame o v z).2 < 0
            · have hw : (lineFrame o v w).2 < 0 := by simpa [hs] using he₂.symm
              linarith
            · have hw : ¬ (lineFrame o v w).2 < 0 := by simpa [hs] using he₂.symm
              linarith
      _ = _ := by simp
  have H : (∑ a ∈ A, ∑ y ∈ A.erase a, (B.filter (fun z => dist a y = dist a z)).card) ≤
      2*∑ t ∈ X, (activePins X F t).card := by
    calc
      _ ≤ ∑ a ∈ A, ∑ y ∈ A, (B.filter (fun z => dist a y = dist a z)).card :=
        sum_le_sum fun a _ => sum_le_sum_of_subset (erase_subset a A)
      _ = ∑ y ∈ A, ∑ z ∈ B, (A.filter (fun a => dist a y = dist a z)).card := by
        simp only [card_filter]; rw [sum_comm]; apply sum_congr rfl; intro y _; rw [sum_comm]
      _ ≤ ∑ y ∈ A, ∑ z ∈ B, (if f z ∈ activePins X F (x y) then 1 else 0) :=
        sum_le_sum fun y hy => sum_le_sum fun z hz => pin y z hy hz
      _ ≤ ∑ y ∈ A, 2*(activePins X F (x y)).card := by
        apply sum_le_sum fun y _ => ?_; rw [← card_filter]; exact two _
      _ = _ := by rw [← mul_sum]; congr 1; exact (sum_image (f := fun t => (activePins X F t).card) hinj).symm
  dsimp [mixedLineIncidences]
  exact_mod_cast H

/-- Uniform mixed-incidence power saving for every planar carrier and every natural
width `b` with `b^19 ≤ |P|`. -/
theorem mixedLine_power_saving (P : Finset Plane) (o : Plane) {v : Plane} (hv : v ≠ 0)
    {b : ℕ} (hb : 0 < b) (hn : b^19 ≤ P.card) :
    (b : ℝ)*(mixedLineIncidences P (carrierSites P o v))^2 ≤ 1060*(P.card : ℝ)^4 := by
  let A := carrierSites P o v
  let X := A.image (fun z => (lineFrame o v z).1)
  let F := (P \ A).image (frameParameter o v)
  have hX : X.card ≤ P.card := card_image_le.trans (card_le_card (filter_subset ..))
  have hF : F.card ≤ P.card := card_image_le.trans (card_le_card sdiff_subset)
  have hpos (f) (hf : f ∈ F) : 0 < f.2 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
    apply sq_pos_of_ne_zero
    exact fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)
  let S : ℝ := ∑ t ∈ X, ((activePins X F t).card : ℝ)
  have hh := mixedPin_power_saving X F hpos hX hF hb hn
  have HS : (b : ℝ)*S^2 ≤ 265*(P.card : ℝ)^4 := by
    change _ * (∑ t ∈ X, ((activePins X F t).card : ℝ))^2 ≤ _
    exact_mod_cast hh
  have hM : 0 ≤ mixedLineIncidences P A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h₂ : mixedLineIncidences P A ≤ 2*S := frame_count hv P
  have hbR : 0 ≤ (b : ℝ) := by positivity
  calc
    _ ≤ (b : ℝ)*(2*S)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM h₂ 2) hbR
    _ = 4*((b : ℝ)*S^2) := by ring
    _ ≤ 4*(265*(P.card : ℝ)^4) := by gcongr
    _ = _ := by ring

private theorem frame_on_smul (o v : Plane) (r : ℝ) :
    lineFrame o v (r • v +ᵥ o) = (r*(v 0^2+v 1^2),0) := by
  apply Prod.ext <;> simp [lineFrame,vadd_eq_add,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> ring

theorem carrierSites_collinear (P : Finset Plane) (o : Plane) {v : Plane} (hv : v ≠ 0) :
    Collinear ℝ (carrierSites P o v : Set Plane) := by
  apply (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mpr
  refine ⟨o,v,?_⟩; intro z hz
  let r := (lineFrame o v z).1/(v 0^2+v 1^2)
  refine ⟨r,frame_inj o hv ?_⟩
  rw [frame_on_smul]
  exact Prod.ext (by dsimp [r]; field_simp [(dir_pos hv).ne']) (mem_filter.mp hz).2

private theorem exists_carrier_of_collinear {P T : Finset Plane} (hTP : T ⊆ P)
    (hT : Collinear ℝ (T : Set Plane)) : ∃ o v, v ≠ 0 ∧ T ⊆ carrierSites P o v := by
  obtain ⟨o,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mp hT
  by_cases hv : v = 0
  · let e : Plane := WithLp.toLp 2 (fun _ => 1)
    have he : e ≠ 0 := by intro h; have := congrArg (fun a : Plane => a 0) h; norm_num [e] at this
    refine ⟨o,e,he,?_⟩; intro z hz
    obtain ⟨r,hr⟩ := h z hz
    have hzo : z = o := by simpa [hv] using hr
    exact mem_filter.mpr ⟨hTP hz,by simp [hzo,lineFrame]⟩
  · refine ⟨o,v,hv,?_⟩; intro z hz
    obtain ⟨r,hr⟩ := h z hz
    exact mem_filter.mpr ⟨hTP hz,by rw [hr,frame_on_smul]⟩

/-- Every collinear subset can be charged to the global slack, up to a nonnegative
mixed-incidence error satisfying the uniform power saving. -/
theorem collinear_slack_power_saving {P T : Finset Plane} (hP : NoFourCocircular P)
    (hTP : T ⊆ P) (hT : Collinear ℝ (T : Set Plane)) {b : ℕ} (hb : 0 < b) (hn : b^19 ≤ P.card) :
    ∃ E : ℝ, 0 ≤ E ∧ (b : ℝ)*E^2 ≤ 1060*(P.card : ℝ)^4 ∧
      pairMass T ≤ 2*(3*totalCount P - pairMass P) + E := by
  obtain ⟨o,v,hv,hs⟩ := exists_carrier_of_collinear hTP hT
  let A := carrierSites P o v
  refine ⟨mixedLineIncidences P A,sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _,mixedLine_power_saving P o hv hb hn,?_⟩
  have h₁ := carrier_slack_lower_bound hP (show A ⊆ P from filter_subset ..) (carrierSites_collinear P o hv)
  have hTA : (T.card : ℝ) ≤ A.card := by exact_mod_cast card_le_card hs
  have hmass : pairMass T ≤ pairMass A := by
    unfold pairMass
    rcases T.card.eq_zero_or_pos with ht | ht
    · rw [ht]; norm_num; rcases A.card.eq_zero_or_pos with ha | ha
      · simp [ha]
      · have : (1 : ℝ) ≤ A.card := by exact_mod_cast ha
        positivity
    · have : (1 : ℝ) ≤ T.card := by exact_mod_cast ht
      gcongr
  linarith

/-- Uniform form of the conclusion of Appendix A. On any near-extremal sequence with
no four cocircular sites, every collinear subset has vanishing relative size. -/
theorem collinear_sparsity_of_near_extremal {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ P : Finset Plane, N ≤ P.card → NoFourCocircular P →
      totalCount P ≤ (1/3+δ)*(P.card : ℝ)^2 →
      ∀ T ⊆ P, Collinear ℝ (T : Set Plane) → (T.card : ℝ) < ε*P.card := by
  let e := ε^2/4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨b,hb⟩ := exists_nat_gt (1060/e^2)
  have hb' : 0 < b := by exact_mod_cast (show (0:ℝ) < b from lt_trans (by positivity) hb)
  have hbe : 1060 < (b:ℝ)*e^2 := (div_lt_iff₀ (sq_pos_of_pos he)).mp hb
  obtain ⟨m,hm⟩ := exists_nat_gt (12/ε^2)
  refine ⟨ε^2/24,by positivity,max (b^19) m,?_⟩
  intro P hN hP hD T hTP hT
  let n : ℝ := P.card
  let t : ℝ := T.card
  have hnB := le_trans (le_max_left ..) hN
  have hnM := le_trans (le_max_right ..) hN
  have hmR : (m:ℝ) ≤ n := by dsimp [n]; exact_mod_cast hnM
  have hnε : 12 < n*ε^2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp (hm.trans_le hmR)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (lt_of_lt_of_le (pow_pos hb' _) hnB)
  obtain ⟨E,hE,hpow,hslack⟩ := collinear_slack_power_saving hP hTP hT hb' hnB
  have hbound : E ≤ e*n^2 := by
    by_contra! h
    have h₁ : 1060*n^4 < (b:ℝ)*e^2*n^4 := mul_lt_mul_of_pos_right hbe (pow_pos hn _)
    have h₂ : (b:ℝ)*(e*n^2)^2 < (b:ℝ)*E^2 := by gcongr
    change (b : ℝ)*E^2 ≤ 1060*n^4 at hpow
    nlinarith only [h₁,h₂,hpow]
  change totalCount P ≤ (1/3+ε^2/24)*n^2 at hD
  change t*(t-1) ≤ 2*(3*totalCount P - n*(n-1)) + E at hslack
  have ht : t ≤ n := by dsimp [t,n]; exact_mod_cast card_le_card hTP
  have htn : t^2 < (ε*n)^2 := by
    have hh := mul_lt_mul_of_pos_right hnε hn
    dsimp [e] at hbound
    nlinarith only [hh,hD,hslack,hbound,ht]
  change t < ε*n
  nlinarith only [htn,mul_pos hε hn,sq_nonneg (ε*n-t)]

end
end ErdosPinnedDistances
