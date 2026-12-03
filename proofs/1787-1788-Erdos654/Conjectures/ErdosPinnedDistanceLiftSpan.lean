import Conjectures.ErdosPinnedDistanceSupport

/-! A nontrivial limiting law cannot have its paraboloid lift contained in an affine plane.
This removes the singular covariance case before whitening. -/

namespace ErdosPinnedDistances
open MeasureTheory Set
noncomputable section
open Classical

theorem distance_sq_coordinates (x y : Plane) :
    dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]; simp [Real.dist_eq]

private theorem two_centers_of_linear_fiber {u v t : ℝ} {x a b c : Plane}
    (ha : u*a 0 + v*a 1 = t) (hb : u*b 0 + v*b 1 = t) (hc : u*c 0 + v*c 1 = t)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdr : dist x a = dist x b) (hdr' : dist x a = dist x c) : u = 0 ∧ v = 0 := by
  let y : Plane := WithLp.toLp 2 ![x 0+u,x 1+v]
  have hy₀ : y 0 = x 0+u := rfl
  have hy₁ : y 1 = x 1+v := rfl
  have hdist (z : Plane) (hz : u*z 0 + v*z 1 = t) :
      dist z y ^ 2 = dist z x ^ 2 - 2*t + 2*(u*x 0+v*x 1) + u^2+v^2 := by
    rw [distance_sq_coordinates,distance_sq_coordinates,hy₀,hy₁,← hz]; ring
  have he (z : Plane) (hz : u*z 0 + v*z 1 = t) (h : dist x a = dist x z) :
      dist z y = dist a y := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hdist z hz,hdist a ha,dist_comm z x,dist_comm a x,h]
  have heq := three_bases_force_center (o := x) (x := y) hab hac hbc
    (dist_comm a x) ((dist_comm b x).trans hdr.symm) ((dist_comm c x).trans hdr'.symm)
    rfl (he b hb hdr) (he c hc hdr')
  have e₀ := congrArg (fun p : Plane => p 0) heq
  have e₁ := congrArg (fun p : Plane => p 1) heq
  change x 0+u = x 0 at e₀
  change x 1+v = x 1 at e₁
  exact ⟨by linarith,by linarith⟩

theorem LimitLaw.lift_affinely_spans {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure Plane} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Z : Fin 4 → Ω → Plane}
    (H : LimitLaw μ ν Z) (hK : ν.support.Nontrivial) {u v w t : ℝ}
    (h : ∀ p ∈ ν.support, u*p 0 + v*p 1 + w*(p 0^2+p 1^2) = t) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  by_cases hw : w = 0
  · subst w
    have linear (p : Plane) (hp : p ∈ ν.support) : u*p 0 + v*p 1 = t := by simpa using h p hp
    suffices u = 0 ∧ v = 0 from ⟨this.1,this.2,rfl⟩
    by_contra hn
    have aeD : ∀ᵐ ω ∂μ, (Z 0 ω,Z 1 ω) ∈ diagonal Plane := by
      filter_upwards [H.in_support 1,H.in_support 2,H.in_support 3,H.distinct_bases,H.radii]
        with ω ha hb hc hd hr
      by_contra hne
      obtain ⟨hab,hac,hbc⟩ := hd hne
      exact hn (two_centers_of_linear_fiber (linear _ ha) (linear _ hb) (linear _ hc)
        hab hac hbc hr.1 hr.2)
    obtain ⟨x,hx,y,hy,hxy⟩ := hK
    exact hxy (H.closed_pair isClosed_diagonal aeD hx hy)
  · exfalso
    by_cases hf : ν.support.Finite
    · exact H.finite_support_impossible hf hK
    let o : Plane := WithLp.toLp 2 ![-u/(2*w),-v/(2*w)]
    let s := t/w + (u/(2*w))^2 + (v/(2*w))^2
    apply H.infinite_circle_support_impossible hf o (Real.sqrt s)
    intro z hz
    right
    have hh := h z hz
    have he : dist z o ^ 2 = s := by
      rw [distance_sq_coordinates]
      change (z 0-(-u/(2*w)))^2+(z 1-(-v/(2*w)))^2 = _
      dsimp [s]; field_simp; linear_combination 4*w*hh
    exact he ▸ (Real.sqrt_sq dist_nonneg).symm

end
end ErdosPinnedDistances
