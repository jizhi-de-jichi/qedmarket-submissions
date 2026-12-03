import Conjectures.ErdosPinnedDistances

/-! Finite-support obstruction from the general-position proof. The proof uses the Gram
identity for three vectors in the plane to avoid choosing a cyclic order on a convex hull. -/

namespace ErdosPinnedDistances
open Finset
noncomputable section
open Classical

private def dot (A B : Plane) : ℝ := A 0 * B 0 + A 1 * B 1

private theorem squared_distance (a b : Plane) : dist a b ^ 2 = dot (a-b) (a-b) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, dot, PiLp.sub_apply]
  ring

private theorem squared_distance_about (p a b : Plane) :
    dist a b ^ 2 = dot (a-p) (a-p) + dot (b-p) (b-p) - 2 * dot (a-p) (b-p) := by
  rw [squared_distance]
  simp only [dot, PiLp.sub_apply]
  ring

/-- Cramer's rule for three two-dimensional vectors, without dividing by the Gram determinant. -/
private theorem planar_gram (A B C Z : Plane) :
    (dot A A * dot C C - (dot A C)^2) * dot B Z =
      (dot C C * dot A B - dot A C * dot C B) * dot A Z +
      (dot A A * dot C B - dot A C * dot A B) * dot C Z := by
  unfold dot
  ring

/-- Among three diameter neighbors of a pin, choose two with the largest mutual distance.
The third neighbor has the original pin as its unique diameter neighbor. -/
theorem middle_diameter_neighbor {p a b c z : Plane} {R : ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : dist a p = R) (hb : dist b p = R) (hc : dist c p = R)
    (hacR : dist a c ≤ R) (habc : dist a b ≤ dist a c) (hcba : dist c b ≤ dist a c)
    (haz : dist a z ≤ R) (hcz : dist c z ≤ R) (hbz : dist b z = R) : z = p := by
  let A := a-p
  let B := b-p
  let C := c-p
  let Z := z-p
  let r := R^2
  have hR : 0 < R := lt_of_lt_of_le (dist_pos.mpr hac) hacR
  have hr : 0 < r := sq_pos_of_pos hR
  have hA : dot A A = r := (squared_distance a p).symm.trans (congrArg (· ^ 2) ha)
  have hB : dot B B = r := (squared_distance b p).symm.trans (congrArg (· ^ 2) hb)
  have hC : dot C C = r := (squared_distance c p).symm.trans (congrArg (· ^ 2) hc)
  have across : dist a c ^ 2 = r + r - 2 * dot A C := by
    rw [squared_distance_about p]; change dot A A + dot C C - _ = _; rw [hA,hC]
  have left : dist a b ^ 2 = r + r - 2 * dot A B := by
    rw [squared_distance_about p]; change dot A A + dot B B - _ = _; rw [hA,hB]
  have right : dist c b ^ 2 = r + r - 2 * dot C B := by
    rw [squared_distance_about p]; change dot C C + dot B B - _ = _; rw [hC,hB]
  have hAC : 0 < dot A C := by
    have hs : dist a c ^ 2 ≤ r := pow_le_pow_left₀ dist_nonneg hacR 2
    linarith
  have hAB : dot A B < r := by linarith [sq_pos_of_pos (dist_pos.mpr hab)]
  have hCB : dot C B < r := by linarith [sq_pos_of_pos (dist_pos.mpr hbc.symm)]
  have h₁ : dot A C ≤ dot A B := by linarith [pow_le_pow_left₀ dist_nonneg habc 2]
  have h₂ : dot A C ≤ dot C B := by linarith [pow_le_pow_left₀ dist_nonneg hcba 2]
  let L := r * dot A B - dot A C * dot C B
  let M := r * dot C B - dot A C * dot A B
  let D := r*r - (dot A C)^2
  have hL : 0 < L := by
    dsimp [L]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h₁), mul_pos hAC (sub_pos.mpr hCB)]
  have hM : 0 < M := by
    dsimp [M]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h₂), mul_pos hAC (sub_pos.mpr hAB)]
  have gram (Y : Plane) : D * dot B Y = L * dot A Y + M * dot C Y := by
    simpa only [hA,hC,D,L,M] using planar_gram A B C Y
  have hD : D < L + M := by
    apply lt_of_mul_lt_mul_right (a := r) _ hr.le
    have he := gram B
    rw [hB] at he
    nlinarith [mul_pos hL (sub_pos.mpr hAB), mul_pos hM (sub_pos.mpr hCB)]
  have balls (v : Plane) (hv : dot (v-p) (v-p) = r) (hz : dist v z ≤ R) :
      dot Z Z ≤ 2 * dot (v-p) Z := by
    have hsq := squared_distance_about p v z
    rw [hv] at hsq
    have hle : dist v z ^ 2 ≤ r := pow_le_pow_left₀ dist_nonneg hz 2
    change _ = r + dot Z Z - 2 * dot (v-p) Z at hsq
    linarith
  have eqB : dot Z Z = 2 * dot B Z := by
    have hsq := squared_distance_about p b z
    change _ = dot B B + dot Z Z - 2 * dot B Z at hsq
    rw [hB,hbz] at hsq
    change r = _ at hsq
    linarith
  by_contra hzp
  have hZ : 0 < dot Z Z := (squared_distance z p) ▸ sq_pos_of_pos (dist_pos.mpr hzp)
  have impossible := mul_pos (sub_pos.mpr hD) hZ
  have g := gram Z
  have e := congrArg (D * ·) eqB
  nlinarith [mul_nonneg hL.le (sub_nonneg.mpr (balls a hA haz)),
    mul_nonneg hM.le (sub_nonneg.mpr (balls c hC hcz))]

private theorem exists_diameter_pair {P : Finset Plane} (hP : 1 < P.card) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ dist a b := by
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hP
  obtain ⟨⟨a,b⟩,hab,hmax⟩ := (P ×ˢ P).exists_max_image (fun z => dist z.1 z.2)
    ⟨(p,q), mem_product.mpr ⟨hp,hq⟩⟩
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have H (x : Plane) (hx : x ∈ P) (y : Plane) (hy : y ∈ P) : dist x y ≤ dist a b := hmax (x,y) (mem_product.mpr ⟨hx,hy⟩)
  exact ⟨a,ha,b,hb,dist_pos.mp (lt_of_lt_of_le (dist_pos.mpr hpq) (H p hp q hq)),H⟩

/-- Every nontrivial finite planar set has a diameter endpoint with at most two diameter
neighbors. This excludes precisely the finite support in the written limiting argument. -/
theorem finite_diameter_obstruction {P : Finset Plane} (hP : 1 < P.card) :
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ (∀ x ∈ P, ∀ y ∈ P, dist x y ≤ dist p q) ∧
      (P.filter (fun z => dist z p = dist p q)).card ≤ 2 := by
  obtain ⟨p,hp,q,hq,hpq,H⟩ := exists_diameter_pair hP
  let R := dist p q
  let N := P.filter (fun z => dist z p = R)
  by_cases hN : N.card ≤ 2
  · exact ⟨p,hp,q,hq,hpq,H,hN⟩
  obtain ⟨a,ha,c,hc,hac,hmax⟩ := exists_diameter_pair (P := N) (by omega)
  have hpos : 0 < R := dist_pos.mpr hpq
  have haP := (mem_filter.mp ha).1
  have hcP := (mem_filter.mp hc).1
  have hx : ∃ b ∈ N, b ≠ a ∧ b ≠ c := by
    by_contra! hn
    have hsub : N ⊆ {a,c} := by
      intro z hz
      by_cases hza : z = a
      · simp [hza]
      · simp [hn z hz hza]
    exact hN ((card_le_card hsub).trans card_le_two)
  obtain ⟨b,hb,hba,hbc⟩ := hx
  have hbP := (mem_filter.mp hb).1
  have hbR : dist b p = R := (mem_filter.mp hb).2
  refine ⟨b,hbP,p,hp,dist_pos.mp (hbR ▸ hpos), ?_, ?_⟩
  · rw [hbR]; exact H
  · rw [hbR]
    have hsub : (P.filter (fun z => dist z b = R)) ⊆ {p} := by
      intro z hz
      obtain ⟨hzP,hzR⟩ := mem_filter.mp hz
      apply mem_singleton.mpr
      exact middle_diameter_neighbor hba.symm hbc hac (mem_filter.mp ha).2 hbR
        (mem_filter.mp hc).2 (H a haP c hcP) (hmax a ha b hb) (hmax c hc b hb)
        (H a haP z hzP) (H c hcP z hzP) ((dist_comm b z).trans hzR)
    exact (card_le_card hsub).trans (by simp)

/-- A finite nontrivial support cannot supply three distinct bases for every off-diagonal
pin–base pair. The limiting argument needs this only on the finite-support branch. -/
theorem finite_support_no_triple_completion {P : Finset Plane} (hP : 1 < P.card) :
    ¬ (∀ x ∈ P, ∀ a ∈ P, x ≠ a →
      ∃ b ∈ P, ∃ c ∈ P, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        dist x a = dist x b ∧ dist x a = dist x c) := by
  intro hall
  obtain ⟨p,hp,a,ha,hpa,_,hcard⟩ := finite_diameter_obstruction hP
  obtain ⟨b,hb,c,hc,hab,hac,hbc,hb',hc'⟩ := hall p hp a ha hpa
  apply (not_lt_of_ge hcard)
  exact two_lt_card_iff.mpr ⟨a,b,c,mem_filter.mpr ⟨ha,dist_comm ..⟩,
    mem_filter.mpr ⟨hb,(dist_comm ..).trans hb'.symm⟩,
    mem_filter.mpr ⟨hc,(dist_comm ..).trans hc'.symm⟩,hab,hac,hbc⟩

end
end ErdosPinnedDistances
