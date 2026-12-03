import Conjectures.ErdosPinnedDistanceIncidenceMultiplicity
import Mathlib.Analysis.MeanInequalities

/-! The local weighted point-line estimate in the arbitrary-collinearity proof. The
unweighted Szemerédi–Trotter estimate is an explicit hypothesis on the line family. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

/-- Number of sites of `Y` incident to one line. -/
def lineOccupancy (Y : Finset Plane) (L : AffineSubspace ℝ Plane) := (Y.filter fun y => y ∈ L).card

/-- The unweighted incidence estimate on all subfamilies needed for a weighted bound. -/
def PointLineBound (C : ℝ) (Y : Finset Plane) (L : Finset (AffineSubspace ℝ Plane)) : Prop :=
  ∀ V ⊆ L, ∑ l ∈ V, (lineOccupancy Y l : ℝ) ≤ C*((Y.card : ℝ)^(2/3:ℝ)*(V.card : ℝ)^(2/3:ℝ) + Y.card + V.card)

private theorem holder_two_thirds {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    ∑ x ∈ S, (f x)^(2/3:ℝ) ≤ (∑ x ∈ S, f x)^(2/3:ℝ)*(S.card:ℝ)^(1/3:ℝ) := by
  have h₁ : (3/2:ℝ).HolderConjugate 3 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S (f := fun x => (f x)^(2/3:ℝ)) (g := fun _ => (1:ℝ)) h₁
    (fun x hx => Real.rpow_nonneg (hf x hx) _) (fun _ _ => zero_le_one)
  have hpower (x) (hx : x ∈ S) : ((f x)^(2/3:ℝ))^(3/2:ℝ) = f x := by
    rw [← Real.rpow_mul (hf x hx)]; norm_num
  simpa [one_div,show (3/2:ℝ)⁻¹=2/3 by norm_num,sum_congr rfl hpower] using h

/-- A family with maximum weight `t` and total weight `W` has at most
`C(p^(2/3) W^(2/3) t^(1/3) + p t + W)` weighted incidences. -/
theorem weighted_line_incidence_bound (Y : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
    {C : ℝ} (hC : 0 ≤ C) (hST : PointLineBound C Y L) (w : AffineSubspace ℝ Plane → ℕ)
    {t : ℕ} (ht : ∀ l ∈ L, w l ≤ t) :
    ∑ l ∈ L, (w l:ℝ)*(lineOccupancy Y l:ℝ) ≤ C*((Y.card:ℝ)^(2/3:ℝ)*
      (∑ l ∈ L, (w l:ℝ))^(2/3:ℝ)*(t:ℝ)^(1/3:ℝ) + (Y.card:ℝ)*t + ∑ l ∈ L, (w l:ℝ)) := by
  let V (k : ℕ) := L.filter (fun l => k < w l)
  have layer (g : AffineSubspace ℝ Plane → ℝ) :
      ∑ k ∈ range t, ∑ l ∈ V k, g l = ∑ l ∈ L, (w l:ℝ)*g l := by
    simp only [V,sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro l hl
    rw [← sum_filter]
    have eq : (range t).filter (· < w l) = range (w l) := by
      ext i; simp only [mem_filter,mem_range]; exact and_iff_right_of_imp (fun hw => hw.trans_le (ht l hl))
    simp [eq]
  have mass : ∑ k ∈ range t, ((V k).card:ℝ) = ∑ l ∈ L, (w l:ℝ) := by simpa using layer (fun _ => 1)
  have hH := holder_two_thirds (range t) (fun k => ((V k).card:ℝ)) (fun _ _ => by positivity)
  rw [mass,card_range] at hH
  have hPos : 0 ≤ (Y.card:ℝ)^(2/3:ℝ) := by positivity
  calc
    _ = ∑ k ∈ range t, ∑ l ∈ V k, (lineOccupancy Y l:ℝ) := (layer _).symm
    _ ≤ ∑ k ∈ range t, C*((Y.card:ℝ)^(2/3:ℝ)*((V k).card:ℝ)^(2/3:ℝ) + Y.card + (V k).card) :=
      sum_le_sum fun k _ => hST _ (filter_subset _ _)
    _ = C*((Y.card:ℝ)^(2/3:ℝ)*(∑ k ∈ range t, ((V k).card:ℝ)^(2/3:ℝ)) + (Y.card:ℝ)*t + ∑ l ∈ L, (w l:ℝ)) := by
      rw [← mul_sum]; simp only [sum_add_distrib,← mul_sum,mass,sum_const,card_range,nsmul_eq_mul]; ring
    _ ≤ _ := by rw [mul_assoc _ _ ((t:ℝ)^(1/3:ℝ))]; gcongr

end
end ErdosPinnedDistances
