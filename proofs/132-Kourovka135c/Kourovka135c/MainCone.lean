/-
Copyright (c) 2026 Yohann Bearzi. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
-/
module

public import Kourovka135c.Bumps

/-!
# The main cone theorem
-/

@[expose] public section

open scoped commutatorElement
open Filter Topology Set

namespace K135c

/-- an element of `G` is a product of commutators of elements supported in a common interval -/
theorem mem_comm {h : E} (hh : h ∈ G) : ∃ M0 : ℝ, ∀ M, M0 ≤ M → h ∈ ⁅Γ (-M) M, Γ (-M) M⁆ := by
  let K : Subgroup E :=
    { carrier := {h | ∃ M0 : ℝ, ∀ M, M0 ≤ M → h ∈ ⁅Γ (-M) M, Γ (-M) M⁆}
      mul_mem' := by
        rintro a b ⟨M, hM⟩ ⟨M', hM'⟩
        exact ⟨max M M', fun N hN => Subgroup.mul_mem _ (hM N ((le_max_left _ _).trans hN))
          (hM' N ((le_max_right _ _).trans hN))⟩
      one_mem' := ⟨0, fun N _ => Subgroup.one_mem _⟩
      inv_mem' := by
        rintro a ⟨M, hM⟩
        exact ⟨M, fun N hN => Subgroup.inv_mem _ (hM N hN)⟩ }
  have hK : ⁅G0, G0⁆ ≤ K := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    obtain ⟨M, -, -, hM⟩ := exists_bound ha 0
    obtain ⟨M', -, -, hM'⟩ := exists_bound hb 0
    refine ⟨max M M', fun N hN => Subgroup.commutator_mem_commutator ?_ ?_⟩
    · have : M ≤ N := (le_max_left _ _).trans hN
      exact ⟨hM.1, hM.2.mono (by linarith) this⟩
    · have : M' ≤ N := (le_max_right _ _).trans hN
      exact ⟨hM'.1, hM'.2.mono (by linarith) this⟩
  exact hK hh

/-- from a left-positive and a right-positive element make one that is both -/
theorem combine {f h : E} (hf : f ∈ G0) (hh : h ∈ G0) (hfL : posL f) (hhR : posR h) :
    ∃ g ∈ G0, posL (g * f * g⁻¹ * h) ∧ posR (g * f * g⁻¹ * h) := by
  obtain ⟨M1, -, -, hM1⟩ := exists_bound hf 0
  obtain ⟨M, hM1M, hM0, hM⟩ := exists_bound hh M1
  have hfM : Supp f (-M) M := hM1.2.mono (by linarith) hM1M
  obtain ⟨g, hg, e⟩ := push (a := -M - 2) (c := M) (d := -M - 1) (b := M + 1) (by linarith)
    (by linarith) (by linarith) (by linarith)
  refine ⟨g, Γ_le _ _ hg, ?_⟩
  obtain ⟨f', hf'⟩ : ∃ f', f' = g * f * g⁻¹ := ⟨_, rfl⟩
  have hs : Supp f' (g (-M)) (-M - 1) := by
    have := hfM.conj g
    rw [e] at this
    rwa [hf']
  have hL : posL f' := by rw [hf']; exact hfL.conj g
  rw [← hf']
  constructor
  · obtain ⟨a, ha, ha'⟩ := hL
    have ha1 : a < -M - 1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨t, h1, h2⟩ := (ha'.and self_mem_nhdsWithin).exists
      have h2 : a < t := h2
      have := hs t (Or.inr (by linarith))
      linarith
    refine ⟨a, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hM.2 x (Or.inl (by linarith)), ha x hx]
    · filter_upwards [ha', evGt ha1] with t h1 h2
      rw [RelIso.mul_apply, hM.2 t (Or.inl (by linarith))]; exact h1
  · obtain ⟨b, hb, hb'⟩ := hhR
    have hb1 : -M < b := by
      by_contra hcon
      push Not at hcon
      obtain ⟨t, h1, h2⟩ := (hb'.and self_mem_nhdsWithin).exists
      have h2 : t < b := h2
      have := hM.2 t (Or.inl (by linarith))
      linarith
    refine ⟨b, fun x hx => ?_, ?_⟩
    · rw [RelIso.mul_apply, hb x hx, hs x (Or.inr (by linarith))]
    · filter_upwards [hb', evLt hb1] with t h1 h2
      rw [RelIso.mul_apply, hs _ (Or.inr (by linarith))]; exact h1

section main
variable {Q : Set E}

theorem pow_mem_Q (hmul : ∀ x ∈ Q, ∀ y ∈ Q, x * y ∈ Q) {x : E} (hx : x ∈ Q) (n : ℕ) :
    x ^ (n + 1) ∈ Q := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ]; exact hmul _ ih _ hx

theorem pow_mem_Q' (hmul : ∀ x ∈ Q, ∀ y ∈ Q, x * y ∈ Q) {x : E} (hx : x ∈ Q) {n : ℕ} (hn : 0 < n) :
    x ^ n ∈ Q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact pow_mem_Q hmul hx m

/-- `(YU)ⁿ = Yⁿ V` with `V ∈ Q` -/
theorem pow_split (hmul : ∀ x ∈ Q, ∀ y ∈ Q, x * y ∈ Q)
    (hconj : ∀ g ∈ G0, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q) {Y U : E} (hY : Y ∈ G0) (hU : U ∈ Q) (n : ℕ) :
    ∃ V ∈ Q, (Y * U) ^ (n + 1) = Y ^ (n + 1) * V := by
  induction n with
  | zero => exact ⟨U, hU, by simp⟩
  | succ n ih =>
    obtain ⟨V, hV, e⟩ := ih
    refine ⟨Y⁻¹ * V * Y⁻¹⁻¹ * U, hmul _ (hconj _ (G0.inv_mem hY) _ hV) _ hU, ?_⟩
    rw [pow_succ, e, pow_succ Y (n + 1)]
    simp [mul_assoc]

/-- a positive bump and a negative bump cannot both lie in `Q` -/
theorem no_two_bumps (hG : ∀ q ∈ Q, q ∈ G) (h1 : (1 : E) ∉ Q)
    (hmul : ∀ x ∈ Q, ∀ y ∈ Q, x * y ∈ Q) (hconj : ∀ g ∈ G0, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q)
    {y u : E} (hy : y ∈ Q) (hu : u ∈ Q) {a b a' b' : ℝ} (hyb : IsBump y a b)
    (hub : IsBump u⁻¹ a' b') : False := by
  have hQ0 : ∀ q ∈ Q, q ∈ G0 := fun q hq => G_le (hG q hq)
  have hy0 := hQ0 y hy
  have hu0 := hQ0 u hu
  obtain ⟨k, hk0, hk⟩ := hyb.exists_slopeR hy0
  obtain ⟨l, hl0, hl⟩ := hyb.exists_slopeL hy0
  obtain ⟨k', hk0', hk'⟩ := hub.exists_slopeR (G0.inv_mem hu0)
  obtain ⟨l', hl0', hl'⟩ := hub.exists_slopeL (G0.inv_mem hu0)
  have hus : Supp u a' b' := by
    have := hub.2.1.inv
    rwa [inv_inv] at this
  have hkU : slopeR u a' (-(k' : ℤ)) := by
    have := hk'.inv
    rwa [inv_inv, hub.2.1.left] at this
  have hlU : slopeL u b' (l' : ℤ) := by
    have := hl'.inv
    rwa [inv_inv, hub.2.1.right, neg_neg] at this
  obtain ⟨g1, hg1, e1, e1'⟩ := interp2 (a := a) (b := b) (a' := 0) (b' := 2) hyb.1 (by norm_num)
  obtain ⟨g2, hg2, e2, e2'⟩ := interp2 (a := a) (b := b) (a' := 1) (b' := 3) hyb.1 (by norm_num)
  obtain ⟨h1', hh1, f1, f1'⟩ := interp2 (a := a') (b := b') (a' := 0) (b' := 2) hub.1 (by norm_num)
  obtain ⟨h2', hh2, f2, f2'⟩ := interp2 (a := a') (b := b') (a' := 1) (b' := 3) hub.1 (by norm_num)
  -- conjugates
  obtain ⟨y1, hy1⟩ : ∃ y1, y1 = g1 * y * g1⁻¹ := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y2, y2 = g2 * y * g2⁻¹ := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = h1' * u * h1'⁻¹ := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u2, u2 = h2' * u * h2'⁻¹ := ⟨_, rfl⟩
  have by1 : IsBump y1 0 2 := by have := hyb.conj g1; rwa [e1, e1', ← hy1] at this
  have by2 : IsBump y2 1 3 := by have := hyb.conj g2; rwa [e2, e2', ← hy2] at this
  have su1 : Supp u1 0 2 := by have := hus.conj h1'; rwa [f1, f1', ← hu1] at this
  have su2 : Supp u2 1 3 := by have := hus.conj h2'; rwa [f2, f2', ← hu2] at this
  have ky1 : slopeR y1 0 (k : ℤ) := by
    have := slopeR_conj hk hyb.2.1.left hg1; rwa [e1, ← hy1] at this
  have ly2 : slopeL y2 3 (-(l : ℤ)) := by
    have := slopeL_conj hl hyb.2.1.right hg2; rwa [e2', ← hy2] at this
  have ku1 : slopeR u1 0 (-(k' : ℤ)) := by
    have := slopeR_conj hkU hus.left hh1; rwa [f1, ← hu1] at this
  have lu2 : slopeL u2 3 (l' : ℤ) := by
    have := slopeL_conj hlU hus.right hh2; rwa [f2', ← hu2] at this
  have y1Q : y1 ∈ Q := by rw [hy1]; exact hconj _ hg1 _ hy
  have y2Q : y2 ∈ Q := by rw [hy2]; exact hconj _ hg2 _ hy
  have u1Q : u1 ∈ Q := by rw [hu1]; exact hconj _ hh1 _ hu
  have u2Q : u2 ∈ Q := by rw [hu2]; exact hconj _ hh2 _ hu
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y1 ^ k' * y2 ^ l' := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = u1 ^ k * u2 ^ l := ⟨_, rfl⟩
  have YQ : Y ∈ Q := by
    rw [hY]; exact hmul _ (pow_mem_Q' hmul y1Q hk0') _ (pow_mem_Q' hmul y2Q hl0')
  have UQ : U ∈ Q := by
    rw [hU]; exact hmul _ (pow_mem_Q' hmul u1Q hk0) _ (pow_mem_Q' hmul u2Q hl0)
  have bY : IsBump Y 0 3 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0'.ne'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0'.ne'
    rw [hY]
    exact (by1.pow m).mul (by2.pow n) (by norm_num) (by norm_num) (by norm_num)
  have sU : Supp U 0 3 := by
    rw [hU]
    exact ((su1.pow k).mono le_rfl (by norm_num)).mul ((su2.pow l).mono (by norm_num) le_rfl)
  -- H = Y U is the identity near the ends
  obtain ⟨H, hH⟩ : ∃ H, H = Y * U := ⟨_, rfl⟩
  have HQ : H ∈ Q := by rw [hH]; exact hmul _ YQ _ UQ
  have sH : Supp H 0 3 := by rw [hH]; exact bY.2.1.mul sU
  have rY : slopeR Y 0 ((k' : ℤ) * k) := by
    have s0 : slopeR (y2 ^ l') 0 0 := slopeR_of_supp (by2.2.1.pow l') (by norm_num)
    have f0 : (y2 ^ l') 0 = 0 := (by2.2.1.pow l') 0 (Or.inl (by norm_num))
    have s1 := slopeR_pow ky1 by1.2.1.left k'
    have := s0.mul (f := y1 ^ k') (by rw [f0]; exact s1)
    rw [add_zero] at this
    rwa [hY]
  have rU : slopeR U 0 ((k : ℤ) * -(k' : ℤ)) := by
    have s0 : slopeR (u2 ^ l) 0 0 := slopeR_of_supp (su2.pow l) (by norm_num)
    have f0 : (u2 ^ l) 0 = 0 := (su2.pow l) 0 (Or.inl (by norm_num))
    have s1 := slopeR_pow ku1 su1.left k
    have := s0.mul (f := u1 ^ k) (by rw [f0]; exact s1)
    rw [add_zero] at this
    rwa [hU]
  have rH : slopeR H 0 0 := by
    have := rU.mul (f := Y) (by rw [sU.left]; exact rY)
    have e : (k' : ℤ) * k + (k : ℤ) * -(k' : ℤ) = 0 := by ring
    rw [e] at this
    rwa [hH]
  have lY : slopeL Y 3 ((l' : ℤ) * -(l : ℤ)) := by
    have s0 := slopeL_pow ly2 by2.2.1.right l'
    have f0 : (y2 ^ l') 3 = 3 := (by2.2.1.pow l').right
    have s1 : slopeL (y1 ^ k') 3 0 := slopeL_of_supp (by1.2.1.pow k') (by norm_num)
    have := s0.mul (f := y1 ^ k') (by rw [f0]; exact s1)
    rw [zero_add] at this
    rwa [hY]
  have lU : slopeL U 3 ((l : ℤ) * (l' : ℤ)) := by
    have s0 := slopeL_pow lu2 su2.right l
    have f0 : (u2 ^ l) 3 = 3 := (su2.pow l).right
    have s1 : slopeL (u1 ^ k) 3 0 := slopeL_of_supp (su1.pow k) (by norm_num)
    have := s0.mul (f := u1 ^ k) (by rw [f0]; exact s1)
    rw [zero_add] at this
    rwa [hU]
  have lH : slopeL H 3 0 := by
    have := lU.mul (f := Y) (by rw [sU.right]; exact lY)
    have e : (l' : ℤ) * -(l : ℤ) + (l : ℤ) * (l' : ℤ) = 0 := by ring
    rw [e] at this
    rwa [hH]
  have nr : ∀ᶠ t in 𝓝[>] (0 : ℝ), H t = t := by
    filter_upwards [rH] with t ht
    rw [ht, sH.left]; simp
  have nl : ∀ᶠ t in 𝓝[<] (3 : ℝ), H t = t := by
    filter_upwards [lH] with t ht
    rw [ht, sH.right]; simp
  obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp nr
  obtain ⟨s, hs, hs'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp nl
  have hr : (0 : ℝ) < r := hr
  have hs : s < 3 := hs
  set c0 := min (r / 2) 1 with hc0
  set d0 := max ((s + 3) / 2) 2 with hd0
  have c0pos : 0 < c0 := lt_min (by linarith) one_pos
  have d0lt : d0 < 3 := max_lt (by linarith) (by norm_num)
  have c0d0 : c0 < d0 := by
    have h1 : c0 ≤ 1 := min_le_right _ _
    have h2 : 2 ≤ d0 := le_max_right _ _
    linarith
  have sH' : Supp H c0 d0 := by
    intro x hx
    rcases hx with hx | hx
    · rcases le_or_gt x 0 with h | h
      · exact sH x (Or.inl h)
      · have : x ≤ r / 2 := hx.trans (min_le_left _ _)
        exact hr' ⟨h, by linarith⟩
    · rcases le_or_gt 3 x with h | h
      · exact sH x (Or.inr h)
      · have : (s + 3) / 2 ≤ x := (le_max_left _ _).trans hx
        exact hs' ⟨by linarith, h⟩
  -- compress the supports of a commutator expression
  obtain ⟨M0, hM0⟩ := mem_comm (hG H HQ)
  set M := max M0 4 with hM
  have hM4 : 4 ≤ M := le_max_right _ _
  have hHM := hM0 M (le_max_left _ _)
  obtain ⟨σr, hσr, er⟩ := push (a := d0) (c := M) (d := (d0 + 3) / 2) (b := M + 1) (by linarith)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨σl, hσl, el⟩ := push (a := -M - 1) (c := -M) (d := c0 / 2) (b := c0) (by linarith)
    (by linarith) (by linarith) (by linarith)
  set c := c0 / 2 with hc
  set d := (d0 + 3) / 2 with hd
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = σl * σr := ⟨_, rfl⟩
  have σPL : PL σ := by rw [hσ]; exact hσl.1.mul hσr.1
  have σc : σ (-M) = c := by
    rw [hσ, RelIso.mul_apply, hσr.2 _ (Or.inl (by linarith)), el]
  have σd : σ M = d := by
    rw [hσ, RelIso.mul_apply, er, hσl.2 _ (Or.inr (by linarith))]
  have σH : σ * H * σ⁻¹ = H := by
    have := conj_congr (q := H) (g := 1) (g' := σ) c0d0.le sH' (fun x hx1 hx2 => by
      rw [hσ, RelIso.mul_apply, hσr.2 x (Or.inl hx2), hσl.2 x (Or.inr hx1)]; rfl)
    simpa using this
  have Hcd : H ∈ ⁅Γ c d, Γ c d⁆ := by
    have hmap : (Γ (-M) M).map (MulAut.conj σ).toMonoidHom ≤ Γ c d := by
      rintro _ ⟨f, hf, rfl⟩
      have hf : f ∈ Γ (-M) M := hf
      refine ⟨(σPL.mul hf.1).mul σPL.inv, ?_⟩
      have := hf.2.conj σ
      rw [σc, σd] at this
      exact this
    have h1 : (MulAut.conj σ).toMonoidHom H ∈
        (⁅Γ (-M) M, Γ (-M) M⁆).map (MulAut.conj σ).toMonoidHom := Subgroup.mem_map_of_mem _ hHM
    rw [Subgroup.map_commutator] at h1
    have h2 := Subgroup.commutator_mono hmap hmap h1
    have h3 : (MulAut.conj σ).toMonoidHom H = H := by
      simpa [MulAut.conj_apply] using σH
    rwa [h3] at h2
  -- displace
  obtain ⟨N, hN, hTc⟩ := bY.displace (c := c) (d := d) (by linarith) (by linarith)
  obtain ⟨T, hT⟩ : ∃ T, T = Y ^ N := ⟨_, rfl⟩
  have TQ : T ∈ Q := by rw [hT]; exact pow_mem_Q' hmul YQ hN
  have hTc : d < T c := by rwa [hT]
  have Tle : ∀ t, t ≤ T t := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [hT]
    exact (bY.pow m).le
  have Tple : ∀ j : ℕ, ∀ t, t ≤ (T ^ j) t := by
    intro j
    induction j with
    | zero => intro t; exact le_rfl
    | succ j ih =>
      intro t
      rw [pow_succ', RelIso.mul_apply]
      exact (ih t).trans (Tle _)
  have hΓ : ∀ x ∈ Γ c d, ∀ y ∈ Γ c d, ∀ j : ℕ, 1 ≤ j → Commute x (lv T y j) := by
    intro x hx z hz j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have h2 : Supp (lv T z (i + 1)) ((T ^ (i + 1)) c) ((T ^ (i + 1)) d) := hz.2.conj _
    refine commute_of_supp hx.2 h2 ?_
    rw [pow_succ, RelIso.mul_apply]
    exact hTc.le.trans (Tple i _)
  have hHn : (H⁻¹) ^ (N * 2) ∈ ⁅Γ c d, Γ c d⁆ := Subgroup.pow_mem _ (Subgroup.inv_mem _ Hcd) _
  obtain ⟨p, hp, q, hq, epq⟩ := key hΓ G0 (Γ_le c d) (hQ0 T TQ) hHn
  have inQ : (H⁻¹) ^ (N * 2) * T ^ 2 ∈ Q := by
    rw [epq]
    exact hmul _ (hconj _ hp _ TQ) _ (hconj _ hq _ TQ)
  have hT2 : T ^ 2 = Y ^ (N * 2) := by rw [hT, ← pow_mul]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show N * 2 ≠ 0 by omega)
  obtain ⟨V, hV, eV⟩ := pow_split hmul hconj (hQ0 Y YQ) UQ m
  have e2 : (H⁻¹) ^ (N * 2) * T ^ 2 = V⁻¹ := by
    rw [hT2, hm, inv_pow, hH]
    have : (Y * U) ^ (m.succ) = Y ^ (m.succ) * V := eV
    rw [this]
    simp [mul_assoc]
  rw [e2] at inQ
  have := hmul _ hV _ inQ
  rw [mul_inv_cancel] at this
  exact h1 this

/-- main theorem: every strict positive cone lies in one of the four sign cones -/
theorem main_cone (hG : ∀ q ∈ Q, q ∈ G) (h1 : (1 : E) ∉ Q)
    (hmul : ∀ x ∈ Q, ∀ y ∈ Q, x * y ∈ Q) (hconjG : ∀ g ∈ G, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q) :
    (∀ q ∈ Q, posL q) ∨ (∀ q ∈ Q, posL q⁻¹) ∨ (∀ q ∈ Q, posR q) ∨ (∀ q ∈ Q, posR q⁻¹) := by
  have hQ0 : ∀ q ∈ Q, q ∈ G0 := fun q hq => G_le (hG q hq)
  have hne : ∀ q ∈ Q, q ≠ 1 := fun q hq h => h1 (h ▸ hq)
  have hconj : ∀ g ∈ G0, ∀ x ∈ Q, g * x * g⁻¹ ∈ Q := by
    intro g hg x hx
    obtain ⟨M, -, hM0, hM⟩ := exists_bound (hQ0 x hx) 0
    obtain ⟨g', hg', e⟩ := lift hg M
    have := conj_congr (q := x) (g := g) (g' := g') (by linarith) hM.2 e
    rw [← this]
    exact hconjG g' hg' x hx
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨q1, hq1, n1⟩, ⟨q2, hq2, n2⟩, ⟨q3, hq3, n3⟩, ⟨q4, hq4, n4⟩⟩ := hcon
  have p1 : posL q1⁻¹ := (posL_or (hQ0 _ hq1) (hne _ hq1)).resolve_left n1
  have p2 : posL q2 := (posL_or (hQ0 _ hq2) (hne _ hq2)).resolve_right n2
  have p3 : posR q3⁻¹ := (posR_or (hQ0 _ hq3) (hne _ hq3)).resolve_left n3
  have p4 : posR q4 := (posR_or (hQ0 _ hq4) (hne _ hq4)).resolve_right n4
  -- a positive bump in Q
  obtain ⟨g, hg, xL, xR⟩ := combine (hQ0 _ hq2) (hQ0 _ hq4) p2 p4
  have hx : g * q2 * g⁻¹ * q4 ∈ Q := hmul _ (hconj _ hg _ hq2) _ hq4
  obtain ⟨g', hg', a, b, hb⟩ := bump_of_pos xL xR
  have hy := hmul _ hx _ (hconj _ hg' _ hx)
  -- a negative bump in Q
  obtain ⟨h, hh, zL, zR⟩ := combine (G0.inv_mem (hQ0 _ hq1)) (G0.inv_mem (hQ0 _ hq3)) p1 p3
  obtain ⟨h', hh', a', b', hb'⟩ := bump_of_pos zL zR
  obtain ⟨z, hz⟩ : ∃ z, z = h * q1⁻¹ * h⁻¹ * q3⁻¹ := ⟨_, rfl⟩
  rw [← hz] at hb'
  have hzQ : z⁻¹ ∈ Q := by
    have : z⁻¹ = q3 * (h * q1 * h⁻¹) := by rw [hz]; simp [mul_assoc]
    rw [this]
    exact hmul _ hq3 _ (hconj _ hh _ hq1)
  have hu : (z * (h' * z * h'⁻¹))⁻¹ ∈ Q := by
    have : (z * (h' * z * h'⁻¹))⁻¹ = (h' * z⁻¹ * h'⁻¹) * z⁻¹ := by simp [mul_assoc]
    rw [this]
    exact hmul _ (hconj _ hh' _ hzQ) _ hzQ
  exact no_two_bumps hG h1 hmul hconj hy hu hb (by rw [inv_inv]; exact hb')

end main
end K135c
