import Conjectures.ErdosPinnedDistanceCarrierPieces
import Conjectures.ErdosPinnedDistanceCarrierProjections
import Conjectures.ErdosPinnedDistanceCarrierRays

/-! Finite assembly of the common-projection and adjacent-ray bounds. -/

namespace ErdosPinnedDistances
open Finset
open scoped Pointwise
noncomputable section
open Classical

/-- Once two sources have been selected, their many targets are bounded by their
sumsets. Source coordinates are centered at the intersection of their lines. The
exclusivity condition is the one-active-carrier-per-orientation condition for a pin. -/
theorem shared_targets_bound {ι : Type*} (J : Finset ι) (U V : Finset ℝ)
    (E H : ι → Finset ℝ) (a b o : ι → ℝ) (t : ℕ)
    (hE : ∀ j ∈ J, E j ⊆ U) (hH : ∀ j ∈ J, H j ⊆ V) (hb : ∀ j ∈ J, b j ≠ 0)
    (hits : ∀ j ∈ J, 2*t+1 ≤ (((E j).image (fun x => o j+a j*x)) ∩
      ((H j).image (fun x => o j+b j*x))).card)
    (exclusive : ∀ j ∈ J, ∀ k ∈ J, a j/b j = a k/b k → ∀ x ∈ E j, x ∈ E k → j=k) :
    J.card*(2*t+1)*t^2 ≤ U.card*(2*t^2+2*(U+U).card*(V+V).card) := by
  let dir := fun j => a j/b j
  let D := J.image dir
  have packed := projected_slopes_bound J U V a b o t hb (fun j hj =>
    (hits j hj).trans (card_le_card (inter_subset_inter (image_subset_image (hE j hj))
      (image_subset_image (hH j hj)))))
  change D.card*t^2 ≤ _ at packed
  have rich (j) (hj : j ∈ J) : 2*t+1 ≤ (E j).card := (hits j hj).trans
    ((card_le_card inter_subset_left).trans card_image_le)
  let f : (Σ _ : ι, ℝ) → ℝ × ℝ := fun q => (dir q.1,q.2)
  have map : Set.MapsTo f (J.sigma E) ((D ×ˢ U : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    intro q hq
    obtain ⟨hj,hx⟩ := mem_sigma.mp hq
    change (dir q.1, q.2) ∈ D ×ˢ U
    exact mem_product.mpr ⟨mem_image_of_mem _ hj,hE q.1 hj hx⟩
  have inj : Set.InjOn f (J.sigma E) := by
    rintro ⟨j,x⟩ hx ⟨k,y⟩ hy eq
    obtain ⟨hj,hx⟩ := mem_sigma.mp hx
    obtain ⟨hk,hy⟩ := mem_sigma.mp hy
    obtain ⟨hd,rfl⟩ := Prod.mk.inj eq
    obtain rfl := exclusive j hj k hk hd x hx hy
    rfl
  have count := card_le_card_of_injOn f map inj
  rw [card_product,card_sigma] at count
  have low : J.card*(2*t+1) ≤ ∑ j ∈ J, (E j).card := by simpa using sum_le_sum rich
  calc
    _ ≤ D.card*U.card*t^2 := Nat.mul_le_mul_right _ (low.trans count)
    _ = U.card*(D.card*t^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ packed


private def translateSites (A : Finset ℝ) (v : ℝ) := A.image (fun x => -v+1*x)

private theorem translate_project (E : Finset ℝ) (v a o : ℝ) :
    (translateSites E v).image (fun x => (o+a*v)+a*x) = E.image (fun x => o+a*x) := by
  rw [translateSites,image_image]
  apply image_congr
  intro x _
  dsimp
  ring

set_option maxHeartbeats 800000 in
/-- Explicit target-family bound after selecting one small-doubling set per source.
For a permitted source pair, the two scalars supplied by crossing are coordinates
of their common point on their respective source lines. -/
theorem selected_carrier_targets_bound {ι κ : Type*} {I : Finset ι} {J : Finset κ}
    (hi : I.Nonempty) (hj : J.Nonempty) (W : ι → Finset ℝ) (E : ι → κ → Finset ℝ)
    (S : κ → Finset ℝ) (a o : ι → κ → ℝ) (F : Finset (ι × ι)) {T k : ℝ}
    (hT : 0 < T) (hk : 1 ≤ k) (hS : ∀ j ∈ J, ((S j).card : ℝ) ≤ T)
    (sub : ∀ i ∈ I, ∀ j ∈ J, E i j ⊆ W i)
    (popular : ∀ i ∈ I, ∀ j ∈ J, ∀ x ∈ E i j, o i j+a i j*x ∈ S j)
    (nonperp : ∀ i ∈ I, ∀ j ∈ J, (E i j).Nonempty → a i j ≠ 0)
    (dense : T*I.card*J.card ≤ k*∑ i ∈ I, ∑ j ∈ J, ((E i j).card : ℝ))
    (few : 4*k^2*F.card ≤ (I.card : ℝ)^2)
    (crossing : ∀ u ∈ I ×ˢ I, u ∉ F → ∃ v w : ℝ, ∀ j ∈ J,
      o u.1 j+a u.1 j*v = o u.2 j+a u.2 j*w)
    (exclusive : ∀ u ∈ I ×ˢ I, u ∉ F → ∀ j ∈ J, ∀ h ∈ J,
      a u.2 j ≠ 0 → a u.2 h ≠ 0 → a u.1 j/a u.2 j = a u.1 h/a u.2 h → ∀ x ∈ E u.1 j, x ∈ E u.1 h → j=h)
    {A D : ℝ} {t : ℕ} (hW : ∀ i ∈ I, ((W i).card : ℝ) ≤ A)
    (hD : ∀ i ∈ I, ((W i+W i).card : ℝ) ≤ D)
    (ht : 4*k^2*(2*t+1) ≤ T) :
    (J.card : ℝ)*(2*t+1)*(t : ℝ)^2 ≤ 4*k^2*A*(2*(t : ℝ)^2+2*(D : ℝ)^2) := by
  let X := fun i j => (E i j).image (fun x => o i j+a i j*x)
  have hx (i) (h : i ∈ I) (j) (h' : j ∈ J) : (X i j).card = (E i j).card := by
    rcases (E i j).eq_empty_or_nonempty with he | he
    · simp [X,he]
    · exact card_image_of_injective _ (fun _ _ eq => (mul_right_inj' (nonperp i h j h' he)).mp (add_left_cancel eq))
  have hd : T*I.card*J.card ≤ k*∑ i ∈ I, ∑ j ∈ J, ((X i j).card : ℝ) := by
    convert dense using 1
    congr 1
    exact sum_congr rfl fun i h => sum_congr rfl fun j hj' => congrArg Nat.cast (hx i h j hj')
  have hX (i) (h : i ∈ I) (j) (h' : j ∈ J) : X i j ⊆ S j := by
    rintro b hb
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hb
    exact popular i h j h' x hx'
  obtain ⟨u,hu,hF,hmany⟩ := exists_common_projection_targets hi hj S X hX hT hk hS hd F few
  let G := J.filter (fun j => T ≤ 4*k^2*((X u.1 j ∩ X u.2 j).card : ℝ))
  have hG : (J.card : ℝ) ≤ 4*k^2*G.card := hmany
  have hh (j) (h : j ∈ G) : 2*t+1 ≤ (X u.1 j ∩ X u.2 j).card := by
    have hpos : 0 < 4*k^2 := by positivity
    exact_mod_cast (mul_le_mul_iff_right₀ hpos).mp (ht.trans (mem_filter.mp h).2)
  obtain ⟨v,w,hvw⟩ := crossing u hu hF
  obtain ⟨hu₁,hu₂⟩ := mem_product.mp hu
  let O := fun j => o u.1 j + a u.1 j*v
  let U := translateSites (W u.1) v
  let V := translateSites (W u.2) w
  let E₁ := fun j => translateSites (E u.1 j) v
  let E₂ := fun j => translateSites (E u.2 j) w
  have h₁ (j) (h : j ∈ G) : E₁ j ⊆ U := image_subset_image (sub _ hu₁ _ (mem_filter.mp h).1)
  have h₂ (j) (h : j ∈ G) : E₂ j ⊆ V := image_subset_image (sub _ hu₂ _ (mem_filter.mp h).1)
  have hden (j) (h : j ∈ G) : a u.2 j ≠ 0 := by
    apply nonperp _ hu₂ _ (mem_filter.mp h).1
    have hp : (X u.1 j ∩ X u.2 j).Nonempty := card_pos.mp (by have := hh j h; omega)
    exact image_nonempty.mp (hp.mono inter_subset_right : (X u.2 j).Nonempty)
  have hf (j) (h : j ∈ G) :
      2*t+1 ≤ ((E₁ j).image (fun x => O j+a u.1 j*x) ∩
                (E₂ j).image (fun y => O j+a u.2 j*y)).card := by
    change 2*t+1 ≤ ((translateSites _ v).image (fun x => (o u.1 j+a u.1 j*v)+a u.1 j*x) ∩ _).card
    rw [translate_project]
    change 2*t+1 ≤ (X u.1 j ∩ (translateSites _ w).image (fun y => (o u.1 j+a u.1 j*v)+a u.2 j*y)).card
    rw [hvw j (mem_filter.mp h).1,translate_project]
    exact hh j h
  have hex (j) (hj' : j ∈ G) (h) (h' : h ∈ G) (e : a u.1 j/a u.2 j = a u.1 h/a u.2 h)
      (x) (hxj : x ∈ E₁ j) (hxh : x ∈ E₁ h) : j = h := by
    obtain ⟨z,hz,ez⟩ := mem_image.mp hxj
    obtain ⟨y,hy,ey⟩ := mem_image.mp hxh
    have eq : z = y := by linarith only [ez,ey]
    subst y
    exact exclusive u hu hF j (mem_filter.mp hj').1 h (mem_filter.mp h').1 (hden j hj') (hden h h') e z hz hy
  have count := shared_targets_bound G U V E₁ E₂ (a u.1) (a u.2) O t h₁ h₂ hden hf hex
  have hUU : (U+U).card = (W u.1+W u.1).card := carrier_affine_sumset_card (W u.1) one_ne_zero (-v)
  have hVV : (V+V).card = (W u.2+W u.2).card := carrier_affine_sumset_card (W u.2) one_ne_zero (-w)
  rw [hUU,hVV] at count
  have hU : (U.card : ℝ) ≤ A := (Nat.cast_le.mpr (card_image_le : U.card ≤ (W u.1).card)).trans (hW _ hu₁)
  have cnt : (G.card : ℝ)*(2*t+1)*(t : ℝ)^2 ≤ U.card*(2*(t : ℝ)^2+2*(W u.1+W u.1).card*(W u.2+W u.2).card) := by exact_mod_cast count
  have hn' : (G.card : ℝ)*(2*t+1)*(t : ℝ)^2 ≤ A*(2*(t : ℝ)^2+2*D^2) := by
    apply cnt.trans
    have h₁ := hD _ hu₁
    have h₂ := hD _ hu₂
    have prod := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h₁)
    rw [sq D,mul_assoc 2]
    exact mul_le_mul hU (add_le_add_right (mul_le_mul_of_nonneg_left prod zero_le_two) _)
      (by positivity) ((Nat.cast_nonneg _).trans hU)
  have hq := mul_le_mul_of_nonneg_right hG (show (0:ℝ) ≤ (2*t+1)*(t : ℝ)^2 by positivity)
  nlinarith only [hq,mul_le_mul_of_nonneg_left hn' (show 0 ≤ 4*k^2 by positivity)]

end
end ErdosPinnedDistances
