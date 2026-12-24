module

public import RMGap
public import Affine

@[expose] public section

/-!
# Period Divisibility (Lemma 3), First Gap (Lemma 4), Type A (Theorem 6), and Type B (Lemma 8, Theorem 9)

This module formalizes Sections 5, 6, and 7 of Blinkova (2026):
- `period_divisibility` (Lemma 3)
- `first_gap` (Lemma 4)
- `typeA_spectrum` (Theorem 6)
- `typeB_spectrum` (Lemma 8 and Theorem 9)
-/

namespace GapsVerification
open scoped BigOperators

section Lemma3_PeriodDivisibility

lemma twiceVolume_eq_odd_plus_excess {n : ℕ} (g : Cube n → ℤ) :
    twiceVolume g = ((oddSupport g).card : ℤ) + 2 * ∑ x : Cube n, excess (g x) := by
  unfold twiceVolume
  have hpoint : ∀ x : Cube n, |g x| = (if x ∈ oddSupport g then (1 : ℤ) else 0) + 2 * excess (g x) := by
    intro x
    simp only [mem_oddSupport]
    rw [abs_eq_max_neg]; simp only [max_def]
    unfold excess ab
    split_ifs <;> omega
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]

lemma oddPeriod_of_oddSupport_period {n : ℕ} {g : Cube n → ℤ} {u : Cube n}
    (h : ∀ x : Cube n, x ∈ oddSupport g ↔ flip u x ∈ oddSupport g) :
    OddPeriod u g := by
  intro x
  have hx := h x
  rw [mem_oddSupport, mem_oddSupport] at hx
  have h1 : g x % 2 = 0 ∨ g x % 2 = 1 := by omega
  have h2 : g (flip u x) % 2 = 0 ∨ g (flip u x) % 2 = 1 := by omega
  change g x % 2 = g (flip u x) % 2
  omega

lemma split_exact_norm_le {n : ℕ} {g : Cube n → ℤ} {u : Cube n} (hp : OddPeriod u g) :
    twiceVolume (plus u g) + twiceVolume (minus u g) ≤
    twiceVolume g + 2 * ∑ x : Cube n, excess (g x) := by
  have hex := split_exact_norm hp
  have hmin_nonneg : 0 ≤ ∑ x : Cube n, min (excess (g x)) (excess (g (flip u x))) := by
    apply Finset.sum_nonneg
    intro x _
    unfold excess ab
    split_ifs <;> omega
  omega

lemma period_split_one_zero {n k : ℕ} {g : Cube n → ℤ} {u : Cube n}
    (hg : IsTrade k g) (hp : OddPeriod u g)
    (hlt : twiceVolume g + 2 * (∑ x : Cube n, excess (g x)) < 2 * (2 : ℤ) ^ k) :
    (∀ x, plus u g x = 0) ∨ (∀ x, minus u g x = 0) := by
  by_contra hboth
  push_neg at hboth
  rcases hboth with ⟨hplus, hminus⟩
  have htr := split_is_trade hg hp
  have h1 := trade_minimum htr.1 hplus
  have h2 := trade_minimum htr.2 hminus
  have hle := split_exact_norm_le hp
  omega

lemma excess_flip_eq_of_split_zero {n : ℕ} {g : Cube n → ℤ} {u : Cube n}
    (hp : OddPeriod u g)
    (h : (∀ x, plus u g x = 0) ∨ (∀ x, minus u g x = 0)) :
    ∀ x : Cube n, excess (g (flip u x)) = excess (g x) := by
  intro x
  have hmod := hp x
  rcases h with hplus | hminus
  · have hpx := hplus x
    unfold plus at hpx
    have heq : g (flip u x) = - g x := by omega
    unfold excess ab
    rw [heq]
    split_ifs <;> omega
  · have hmx := hminus x
    unfold minus at hmx
    have heq : g (flip u x) = g x := by omega
    rw [heq]

theorem period_divisibility {n : ℕ} {g : Cube n → ℤ}
    (H : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hH : ∀ u : Cube n, toZMod u ∈ H →
      OddPeriod u g ∧ ((∀ x, plus u g x = 0) ∨ (∀ x, minus u g x = 0))) :
    (2 : ℤ) ^ (Module.finrank (ZMod 2) H) ∣ ∑ x : Cube n, excess (g x) := by
  classical
  let qmap : Cube n → (Fin n → ZMod 2) ⧸ H :=
    fun x => Submodule.Quotient.mk (toZMod x)
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Cube n)) qmap (fun x => excess (g x))]
  apply Finset.dvd_sum
  intro q _
  let fib := Finset.univ.filter (fun x : Cube n => qmap x = q)
  by_cases hne : fib.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hq₀ : qmap x₀ = q := (Finset.mem_filter.mp hx₀).2
    have hconst : ∀ x ∈ fib, excess (g x) = excess (g x₀) := by
      intro x hx
      have hqx : qmap x = q := (Finset.mem_filter.mp hx).2
      have hdiff : toZMod x - toZMod x₀ ∈ H := by
        rw [← Submodule.Quotient.eq (p := H)]
        exact hqx.trans hq₀.symm
      let u := ofZMod (toZMod x - toZMod x₀)
      have huH : toZMod u ∈ H := by
        change toZMod (ofZMod (toZMod x - toZMod x₀)) ∈ H
        rw [show toZMod (ofZMod (toZMod x - toZMod x₀)) = toZMod x - toZMod x₀ from (cubeZModEquiv n).right_inv _]
        exact hdiff
      have hx_eq : x = flip u x₀ := by
        apply toZMod_inj
        rw [toZMod_flip]
        change toZMod x = toZMod x₀ + toZMod (ofZMod (toZMod x - toZMod x₀))
        rw [show toZMod (ofZMod (toZMod x - toZMod x₀)) = toZMod x - toZMod x₀ from (cubeZModEquiv n).right_inv _]
        abel
      rw [hx_eq]
      exact excess_flip_eq_of_split_zero (hH u huH).1 (hH u huH).2 x₀
    have hfib_plane : IsAffinePlane n (Module.finrank (ZMod 2) H) fib := by
      refine ⟨x₀, H, rfl, fun x => ?_⟩
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, qmap]
      rw [← hq₀, Submodule.Quotient.eq (p := H)]
    have hcard : fib.card = 2 ^ Module.finrank (ZMod 2) H := affine_plane_card hfib_plane
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]
    exact ⟨excess (g x₀), by push_cast; ring⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change _ ∣ ∑ i ∈ fib, excess (g i)
    rw [hne, Finset.sum_empty]
    exact dvd_zero _

end Lemma3_PeriodDivisibility

section Lemma4_FirstGap

theorem first_gap {n k : ℕ} {g : Cube n → ℤ}
    (hk : 0 < k) (hg : IsTrade k g) (hn : ∃ x, g x ≠ 0) :
    twiceVolume g = (2 : ℤ) ^ k ∨ 3 * (2 : ℤ) ^ k ≤ 2 * twiceVolume g := by
  by_contra hcon
  push_neg at hcon
  rcases hcon with ⟨hne_min, hlt_32⟩
  have hmin := trade_minimum hg hn
  have hgt_min : (2 : ℤ) ^ k < twiceVolume g := lt_of_le_of_ne hmin (Ne.symm hne_min)
  have hlt_2M : twiceVolume g < 2 * (2 : ℤ) ^ k := by
    have hpos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    linarith
  have hkn : k ≤ n := trade_dim_le hg hn
  have hW_ne : (oddSupport g).Nonempty := by
    obtain ⟨x, hx⟩ := odd_support_nonempty hg hn hlt_2M
    exact ⟨x, mem_oddSupport.mpr hx⟩
  have hW_rm : InRM (n - k) n (oddSupport g) := oddSupport_in_RM hg hkn
  have hE_nonneg : 0 ≤ ∑ x : Cube n, excess (g x) := by
    apply Finset.sum_nonneg
    intro x _
    unfold excess ab; split_ifs <;> omega
  have hW_le_vol : ((oddSupport g).card : ℤ) ≤ twiceVolume g := by
    rw [twiceVolume_eq_odd_plus_excess]
    linarith
  have hsmall : 2*(oddSupport g).card < 3*2^k := by
    have h : 2*((oddSupport g).card : ℤ) < 3*(2:ℤ)^k := by omega
    exact_mod_cast h
  have hW_card := rm_first_gap hkn hW_ne hW_rm hsmall
  have hMin := rm_minimum_plane hkn hW_ne hW_rm hW_card
  have hvol_eq := twiceVolume_eq_odd_plus_excess g
  rw [hW_card] at hvol_eq
  push_cast at hvol_eq
  let E := ∑ x : Cube n, excess (g x)
  have hE_pos : 0 < E := by omega
  have hlt_split : twiceVolume g + 2 * E < 2 * (2 : ℤ) ^ k := by omega
  rcases hMin with ⟨x₀, U, hdimU, hmemW⟩
  change Module.finrank (ZMod 2) U = k at hdimU
  have hH : ∀ u : Cube n, toZMod u ∈ U →
      OddPeriod u g ∧ ((∀ x, plus u g x = 0) ∨ (∀ x, minus u g x = 0)) := by
    intro u hu
    have hper : ∀ x : Cube n, x ∈ oddSupport g ↔ flip u x ∈ oddSupport g :=
      (affine_plane_period_iff hmemW u).mpr hu
    have hop := oddPeriod_of_oddSupport_period hper
    exact ⟨hop, period_split_one_zero hg hop hlt_split⟩
  have hdvd := period_divisibility U hH
  rw [hdimU] at hdvd
  have hle_E := Int.le_of_dvd hE_pos hdvd
  omega

end Lemma4_FirstGap

section Theorem6_TypeA

lemma oddSupport_add_of_minimal {n : ℕ} {a b : Cube n → ℤ}
    (ha : ∀ x, a x = 0 ∨ a x = 1 ∨ a x = -1)
    (hb : ∀ x, b x = 0 ∨ b x = 1 ∨ b x = -1) :
    oddSupport (fun x => a x + b x) = symmDiff (support a) (support b) := by
  ext x
  simp only [mem_oddSupport, Finset.mem_symmDiff, mem_support]
  rcases ha x with h1 | h1 | h1 <;> rcases hb x with h2 | h2 | h2 <;>
    simp [h1, h2]

theorem typeA_excess_structure {n k μ : ℕ} {g : Cube n → ℤ}
    (hk : 0 < k) (hg : IsTrade k g) (hlt : twiceVolume g < 2 * (2 : ℤ) ^ k)
    {A B : Finset (Cube n)} (hμ2 : 2 ≤ μ) (hμk : μ ≤ k)
    (hA : IsAffinePlane n k A) (hB : IsAffinePlane n k B)
    (hAB_ne : (A ∩ B).Nonempty) (hAB_card : (A ∩ B).card = 2 ^ (k - μ))
    (hW_eq : oddSupport g = symmDiff A B) :
    (∑ x : Cube n, excess (g x) = 0 ∧ ∀ x, g x = 0 ∨ g x = 1 ∨ g x = -1) ∨
    (2 * (∑ x : Cube n, excess (g x)) = (2 : ℤ) ^ (k - μ) ∧
      ∃ C D : Finset (Cube n),
        IsAffinePlane n k C ∧ IsAffinePlane n k D ∧
        (C ∩ D).Nonempty ∧ (C ∩ D).card = 2 ^ (k - μ) ∧
        oddSupport g = symmDiff C D ∧
        (∀ x, x ∉ symmDiff C D → x ∉ C ∩ D → g x = 0) ∧
        (support g ∩ (C ∩ D)).card = (C ∩ D).card / 2) := by
  let E : ℤ := ∑ x : Cube n, excess (g x)
  let D : ℤ := (2 : ℤ) ^ (k - μ)
  have hD_pos : 0 < D := by positivity
  have hcardA := affine_plane_card hA
  have hcardB := affine_plane_card hB
  have hW_card : (oddSupport g).card = 2 ^ (k + 1) - 2 ^ (k + 1 - μ) := by
    rw [hW_eq]
    have hs := symmDiff_card_eq A B
    rw [hcardA, hcardB, hAB_card] at hs
    have hpow1 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
    have hpow2 : 2 * 2 ^ (k - μ) = 2 ^ (k + 1 - μ) := by
      have : k + 1 - μ = (k - μ) + 1 := by omega
      rw [this, pow_succ]; ring
    omega
  have hW_int : ((oddSupport g).card : ℤ) = 2 * (2 : ℤ) ^ k - 2 * D := by
    have hpow2 : (2 : ℤ) ^ (k + 1 - μ) = 2 * D := by
      have : k + 1 - μ = (k - μ) + 1 := by omega
      rw [this, pow_succ]; simp [D]; ring
    have hle : 2 ^ (k + 1 - μ) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    zify [hle] at hW_card
    rw [hW_card, hpow2, pow_succ]; ring
  have hvol_eq : twiceVolume g = 2 * ((2 : ℤ) ^ k - D) + 2 * E := by
    rw [twiceVolume_eq_odd_plus_excess, hW_int]; ring
  have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun x _ => by unfold excess ab; split_ifs <;> omega
  by_cases hE0 : E = 0
  · left
    refine ⟨hE0, fun x => ?_⟩
    have hx_le : excess (g x) ≤ 0 := by
      have h1 : excess (g x) ≤ ∑ y : Cube n, excess (g y) :=
        Finset.single_le_sum (f := fun y => excess (g y)) (fun y _ => by unfold excess ab; split_ifs <;> omega) (Finset.mem_univ x)
      change excess (g x) ≤ E at h1
      omega
    unfold excess ab at hx_le
    split_ifs at hx_le <;> omega
  · right
    have hE_pos : 0 < E := lt_of_le_of_ne hE_nonneg (Ne.symm hE0)
    have hED : E < D := by omega
    obtain ⟨H, hdimH, hH_per⟩ := typeA_period_group hA hB hAB_ne hAB_card hμ2 hμk
    rw [← hW_eq] at hH_per
    have hex_both : ∃ u : Cube n, toZMod u ∈ H ∧ (∃ x, plus u g x ≠ 0) ∧ (∃ x, minus u g x ≠ 0) := by
      by_contra hnone
      push_neg at hnone
      have hdvd := period_divisibility H fun u hu =>
        ⟨oddPeriod_of_oddSupport_period ((hH_per u).mpr hu), by
          by_cases h : ∃ x, plus u g x ≠ 0
          · exact Or.inr (hnone u hu h)
          · push Not at h; exact Or.inl h⟩
      rw [hdimH] at hdvd
      have hle := Int.le_of_dvd hE_pos hdvd
      omega
    obtain ⟨u, huH, hplus_ne, hminus_ne⟩ := hex_both
    have hop := oddPeriod_of_oddSupport_period ((hH_per u).mpr huH)
    have htr := split_is_trade hg hop
    have hle_sum := split_exact_norm_le hop
    have hM : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := by positivity
    have hM2 : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      nth_rw 1 [this, pow_succ]; ring
    have hDM : 2 * D ≤ (2 : ℤ) ^ (k - 1) := by
      have h1 : 2 ^ (k - μ + 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1z : (2 : ℤ) ^ (k - μ + 1) ≤ (2 : ℤ) ^ (k - 1) := by exact_mod_cast h1
      rw [pow_succ] at h1z
      linarith
    have ha_gap := first_gap hk htr.1 hplus_ne
    have hb_gap := first_gap hk htr.2 hminus_ne
    have hboth : twiceVolume (plus u g) = (2 : ℤ) ^ k ∧ twiceVolume (minus u g) = (2 : ℤ) ^ k := by
      set M' : ℤ := (2 : ℤ) ^ (k - 1)
      have ha2 : twiceVolume (plus u g) = 2 * M' ∨ 3 * M' ≤ twiceVolume (plus u g) := by
        omega
      have hb2 : twiceVolume (minus u g) = 2 * M' ∨ 3 * M' ≤ twiceVolume (minus u g) := by
        omega
      have hs' : twiceVolume (plus u g) + twiceVolume (minus u g) ≤ 4 * M' - 2 * D + 4 * E := by
        have : twiceVolume g + 2 * E = 4 * M' - 2 * D + 4 * E := by rw [hvol_eq, hM2]; ring
        linarith
      have h1 : twiceVolume (plus u g) = 2 * M' := by omega
      have h2 : twiceVolume (minus u g) = 2 * M' := by omega
      rw [hM2]; exact ⟨h1, h2⟩
    obtain ⟨_, _, _, _, ha_val, _, _⟩ := minimal_trade_exists_basis htr.1 hplus_ne hboth.1
    obtain ⟨_, _, _, _, hb_val, _, _⟩ := minimal_trade_exists_basis htr.2 hminus_ne hboth.2
    have ha_plane := minimal_trade_support_plane htr.1 hplus_ne hboth.1
    have hb_plane := minimal_trade_support_plane htr.2 hminus_ne hboth.2
    have hg_sum : ∀ x, g x = plus u g x + minus u g x := fun x => (split_reconstruction _ _ (hop x)).1.symm
    have hW_cd : oddSupport g = symmDiff (support (plus u g)) (support (minus u g)) := by
      have heq : oddSupport g = oddSupport (fun x => plus u g x + minus u g x) := by
        congr 1; funext x; exact hg_sum x
      rw [heq]
      exact oddSupport_add_of_minimal ha_val hb_val
    let C := support (plus u g) ∩ support (minus u g)
    have hC_card : (C.card : ℤ) = D := by
      have hs := symmDiff_card_eq (support (plus u g)) (support (minus u g))
      rw [← hW_cd, affine_plane_card ha_plane, affine_plane_card hb_plane] at hs
      have hsz : ((oddSupport g).card : ℤ) + 2 * (C.card : ℤ) = (2 : ℤ) ^ k + (2 : ℤ) ^ k := by exact_mod_cast hs
      rw [hW_int] at hsz
      omega
    have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
    have hcanc_cases := minimal_trade_inter_cancellations htr.1 hplus_ne hboth.1 htr.2 hminus_ne hboth.2 hC_ne
    let canc := (C.filter (fun x => plus u g x = - minus u g x)).card
    have hg_point : ∀ x : Cube n, |g x| =
        (if x ∈ oddSupport g then (1 : ℤ) else 0) +
        (if x ∈ C ∧ plus u g x = minus u g x then (2 : ℤ) else 0) := by
      intro x
      simp only [mem_oddSupport, hg_sum x]
      simp only [C, Finset.mem_inter, mem_support]
      rcases ha_val x with h1 | h1 | h1 <;> rcases hb_val x with h2 | h2 | h2 <;>
        norm_num [h1, h2]
    have hagree : (C.filter (fun x => plus u g x = minus u g x)).card + canc = C.card := by
      have hdisj : Disjoint (C.filter (fun x => plus u g x = minus u g x))
          (C.filter (fun x => plus u g x = - minus u g x)) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        have hxm : minus u g x ≠ 0 := (mem_support.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hx₁).1).2)
        omega
      have hunion : C.filter (fun x => plus u g x = minus u g x) ∪
          C.filter (fun x => plus u g x = - minus u g x) = C := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hxC
          have hx1 : plus u g x = 1 ∨ plus u g x = -1 := by
            have hne := mem_support.mp (Finset.mem_inter.mp hxC).1
            rcases ha_val x with h | h | h
            · exact absurd h hne
            · exact Or.inl h
            · exact Or.inr h
          have hx2 : minus u g x = 1 ∨ minus u g x = -1 := by
            have hne := mem_support.mp (Finset.mem_inter.mp hxC).2
            rcases hb_val x with h | h | h
            · exact absurd h hne
            · exact Or.inl h
            · exact Or.inr h
          rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;> simp [hxC, h1, h2]
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hvol_canc : twiceVolume g = 2 * ((2 : ℤ) ^ k - (canc : ℤ)) := by
      unfold twiceVolume
      simp_rw [hg_point, Finset.sum_add_distrib]
      have h1 : (∑ x : Cube n, if x ∈ oddSupport g then (1 : ℤ) else 0) = ((oddSupport g).card : ℤ) := by
        rw [← Finset.sum_filter]; simp
      have h2 : (∑ x : Cube n, if x ∈ C ∧ plus u g x = minus u g x then (2 : ℤ) else 0) =
          2 * ((C.filter (fun x => plus u g x = minus u g x)).card : ℤ) := by
        rw [← Finset.sum_filter]
        have hset : Finset.univ.filter (fun x => x ∈ C ∧ plus u g x = minus u g x) =
            C.filter (fun x => plus u g x = minus u g x) := by ext; simp
        rw [hset, Finset.sum_const, nsmul_eq_mul, mul_comm]

      rw [h1, h2, hW_int]
      have hagree_z : ((C.filter (fun x => plus u g x = minus u g x)).card : ℤ) + (canc : ℤ) = (C.card : ℤ) := by
        exact_mod_cast hagree
      rw [hC_card] at hagree_z
      omega
    have hE_canc : E = D - (canc : ℤ) := by omega
    have htc := typeA_cancellations ((2 : ℤ) ^ (k - 1)) D E (canc : ℤ) (twiceVolume g / 2)
      hM hD_pos hE_pos (by omega) (by omega) hE_canc (by
        rcases hcanc_cases with h | h | h
        · left; exact_mod_cast h
        · right; left; have : (2 * canc : ℤ) = (C.card : ℤ) := by exact_mod_cast h
          omega
        · right; right; have : (canc : ℤ) = (C.card : ℤ) := by exact_mod_cast h
          omega)
    refine ⟨htc.1, support (plus u g), support (minus u g), ha_plane, hb_plane, hC_ne, ?_, hW_cd, ?_, ?_⟩
    · unfold D at hC_card; exact_mod_cast hC_card
    · intro x hnot1 hnot2
      simp only [Finset.mem_symmDiff, Finset.mem_inter, mem_support] at hnot1 hnot2
      have hpa : plus u g x = 0 := by by_contra h; exact hnot1 (Or.inl ⟨h, fun hm => hnot2 ⟨h, hm⟩⟩)
      have hmb : minus u g x = 0 := by by_contra h; exact hnot1 (Or.inr ⟨h, fun hp => hnot2 ⟨hp, h⟩⟩)
      rw [hg_sum x, hpa, hmb]; norm_num
    · have hset_eq : support g ∩ C = C.filter (fun x => plus u g x = minus u g x) := by
        ext x
        simp only [Finset.mem_inter, mem_support, Finset.mem_filter, C]
        constructor
        · rintro ⟨hgx, hpx, hmx⟩
          refine ⟨⟨hpx, hmx⟩, ?_⟩
          rw [hg_sum x] at hgx
          rcases ha_val x with h1 | h1 | h1 <;> rcases hb_val x with h2 | h2 | h2 <;>
            simp_all
        · rintro ⟨⟨hpx, hmx⟩, heq⟩
          refine ⟨?_, hpx, hmx⟩
          rw [hg_sum x, heq]
          omega
      rw [hset_eq]
      have h2canc : 2 * canc = C.card := by
        have : (2 * canc : ℤ) = D := by omega
        omega
      change _ = C.card / 2
      omega

theorem typeA_spectrum {n k μ : ℕ} {g : Cube n → ℤ}
    (hk : 0 < k) (hg : IsTrade k g) (hlt : twiceVolume g < 2 * (2 : ℤ) ^ k)
    {A B : Finset (Cube n)} (hμ2 : 2 ≤ μ) (hμk : μ ≤ k)
    (hA : IsAffinePlane n k A) (hB : IsAffinePlane n k B)
    (hAB_ne : (A ∩ B).Nonempty) (hAB_card : (A ∩ B).card = 2 ^ (k - μ))
    (hW_eq : oddSupport g = symmDiff A B) :
    ∃ j : ℕ, j < k ∧ twiceVolume g = 2 * ((2 : ℤ) ^ k - (2 : ℤ) ^ j) := by
  have hs := symmDiff_card_eq A B
  rw [← hW_eq, affine_plane_card hA, affine_plane_card hB, hAB_card] at hs
  have hsz : ((oddSupport g).card : ℤ) + 2 * (2 : ℤ) ^ (k - μ) = (2 : ℤ) ^ k + (2 : ℤ) ^ k := by
    exact_mod_cast hs
  have hv := twiceVolume_eq_odd_plus_excess g
  rcases typeA_excess_structure hk hg hlt hμ2 hμk hA hB hAB_ne hAB_card hW_eq with ⟨hz, _⟩ | ⟨hd, _⟩
  · exact ⟨k - μ, by omega, by omega⟩
  · have hp : 0 < k - μ := by
      by_contra hn
      rw [show k - μ = 0 by omega, pow_zero] at hd
      omega
    have he : (2 : ℤ) ^ (k - μ) = (2 : ℤ) ^ (k - μ - 1) * 2 := by
      nth_rw 1 [show k - μ = k - μ - 1 + 1 by omega, pow_succ]
    exact ⟨k - μ - 1, by omega, by omega⟩

end Theorem6_TypeA

section Lemma8_Theorem9_TypeB

theorem typeB_spectrum {n k ν : ℕ} {g : Cube n → ℤ}
    (hk : 4 ≤ k) (hkn : k + 2 ≤ n) (hg : IsTrade k g) (hlt : twiceVolume g < 2 * (2 : ℤ) ^ k)
    {P : Finset (Cube n)} {I : Finset (Fin n)} {H : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hν3 : 3 ≤ ν) (h2ν : 2 * ν ≤ k + 2)
    (hP : IsAffinePlane n (k + 2) P) (hWP : oddSupport g ⊆ P)
    (hW_card : (oddSupport g).card = 2 ^ (k + 1) - 2 ^ (k + 1 - ν))
    (hI_card : I.card = k + 2)
    (hI_inj : Set.InjOn (fun x : Cube n => fun idx : Fin I.card =>
      x ((I.orderIsoOfFin rfl).toEquiv idx).1) (P : Set (Cube n)))
    (hH_dim : Module.finrank (ZMod 2) H = k + 2 - 2 * ν)
    (hH_per : ∀ u : Cube n, (∀ x : Cube n, x ∈ oddSupport g ↔ flip u x ∈ oddSupport g) ↔ toZMod u ∈ H) :
    ν = 3 ∧ twiceVolume g = 2 * ((2 : ℤ) ^ k - (2 : ℤ) ^ (k - 4)) := by
  classical
  let g' : Cube I.card → ℤ := proj I g
  have hg' : IsTrade k g' := proj_is_trade I hg
  have hvol'_le : twiceVolume g' ≤ twiceVolume g := proj_twiceVolume_le I g
  let e := (I.orderIsoOfFin rfl).toEquiv
  let restrict : Cube n → Cube I.card := fun x idx => x (e idx).1
  have hodd'_card : (oddSupport g').card = (oddSupport g).card := by
    have himg : oddSupport g' = (oddSupport g).image restrict := by
      ext y
      rw [mem_oddSupport, Finset.mem_image]
      have hfib_sum : g' y = ∑ x ∈ Finset.univ.filter (fun x : Cube n => restrict x = y), g x := by
        unfold g' proj; refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrict, funext_iff]; rfl
      by_cases hex : ∃ x ∈ oddSupport g, restrict x = y
      · obtain ⟨x₀, hx₀, hrx₀⟩ := hex
        have huniq_odd : ∀ x ∈ Finset.univ.filter (fun x : Cube n => restrict x = y),
            x ≠ x₀ → g x % 2 = 0 := by
          intro x hx hne
          by_contra hodd
          have hxW : x ∈ oddSupport g := mem_oddSupport.mpr hodd
          apply hne
          exact hI_inj (hWP hxW) (hWP hx₀) ((Finset.mem_filter.mp hx).2.trans hrx₀.symm)
        have hmod : g' y % 2 = g x₀ % 2 := by
          rw [hfib_sum, Finset.sum_int_mod]
          have hterm : ∀ x ∈ Finset.univ.filter (fun x : Cube n => restrict x = y),
              g x % 2 = if x = x₀ then g x₀ % 2 else 0 := by
            intro x hx
            split_ifs with heq
            · subst heq; rfl
            · exact huniq_odd x hx heq
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          have hx₀_mem : x₀ ∈ Finset.univ.filter (fun x : Cube n => restrict x = y) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx₀⟩
          rw [if_pos hx₀_mem]
          omega
        have hx₀_odd := mem_oddSupport.mp hx₀
        constructor
        · intro _; exact ⟨x₀, hx₀, hrx₀⟩
        · intro _; omega
      · push_neg at hex
        have hall_even : ∀ x ∈ Finset.univ.filter (fun x : Cube n => restrict x = y), g x % 2 = 0 := by
          intro x hx
          by_contra hodd
          exact hex x (mem_oddSupport.mpr hodd) (Finset.mem_filter.mp hx).2
        have hmod0 : g' y % 2 = 0 := by
          rw [hfib_sum, Finset.sum_int_mod]
          have : (∑ x ∈ Finset.univ.filter (fun x : Cube n => restrict x = y), g x % 2) = 0 :=
            Finset.sum_eq_zero fun x hx => hall_even x hx
          rw [this]; norm_num
        constructor
        · intro h; exact absurd hmod0 h
        · rintro ⟨x, hx, hrx⟩; exact absurd hrx (hex x hx)
    rw [himg, Finset.card_image_of_injOn]
    intro x₁ hx₁ x₂ hx₂ heq
    exact hI_inj (hWP hx₁) (hWP hx₂) heq
  let P_fn : Cube I.card → ℤ := fun y => chi Finset.univ y * g' y
  have hP_deg2 : WalshDegLe 2 P_fn := by
    intro K hK
    have hcompl : (Finset.univ \ K).card < k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin]
      omega
    have hsum := trade_chi_sum_eq_zero hg' hcompl
    have heq : (∑ y : Cube I.card, P_fn y * chi K y) = ∑ y : Cube I.card, g' y * chi (Finset.univ \ K) y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have hmul : chi Finset.univ y * chi K y = chi (Finset.univ \ K) y := by
        rw [chi_mul_chi]
        congr 1; ext i; simp [Finset.mem_symmDiff]
      calc P_fn y * chi K y = g' y * (chi Finset.univ y * chi K y) := by unfold P_fn; ring
        _ = g' y * chi (Finset.univ \ K) y := by rw [hmul]
    rw [heq, hsum]
  have hdvd_sq := deg_le_two_sum_sq_dvd (by omega : 3 ≤ I.card) hP_deg2
  let E' : ℤ := ∑ y : Cube I.card, excess (g' y)
  have hE'_nonneg : 0 ≤ E' := Finset.sum_nonneg fun y _ => by unfold excess ab; split_ifs <;> omega
  have hE'_pos : 0 < E' := by
    by_contra hle0
    have hE'0 : E' = 0 := by omega
    have hall_le1 : ∀ y : Cube I.card, |g' y| ≤ 1 := by
      intro y
      have hy_le : excess (g' y) ≤ E' :=
        Finset.single_le_sum (s := Finset.univ) (f := fun z => excess (g' z))
          (fun z _ => by unfold excess ab; split_ifs <;> omega) (Finset.mem_univ y)
      unfold excess ab at hy_le
      rw [abs_le]; split_ifs at hy_le <;> constructor <;> omega
    have hsq_eq : ∑ y : Cube I.card, P_fn y * P_fn y = ((oddSupport g').card : ℤ) := by
      have hpt : ∀ y : Cube I.card, P_fn y * P_fn y = if y ∈ oddSupport g' then (1 : ℤ) else 0 := by
        intro y
        have hchi := chi_sq (Finset.univ : Finset (Fin I.card)) y
        have hgy : g' y = 0 ∨ g' y = 1 ∨ g' y = -1 := by
          have := abs_le.mp (hall_le1 y)
          omega
        calc
          P_fn y * P_fn y = (chi Finset.univ y * chi Finset.univ y) * (g' y * g' y) := by
            dsimp [P_fn]; ring
          _ = g' y * g' y := by rw [hchi, one_mul]
          _ = if y ∈ oddSupport g' then (1 : ℤ) else 0 := by
            simp only [mem_oddSupport]
            rcases hgy with h | h | h <;> simp [h]
      simp_rw [hpt, ← Finset.sum_filter]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsq_eq, hodd'_card, hW_card, hI_card] at hdvd_sq
    have hk_sub : k + 2 - 3 = k - 1 := by omega
    rw [hk_sub] at hdvd_sq
    have hpow1 : (2 : ℤ) ^ (k - 1) ∣ (2 : ℤ) ^ (k + 1) := by
      refine ⟨4, ?_⟩
      have : k + 1 = (k - 1) + 2 := by omega
      rw [this, pow_add]; norm_num
    have hsub_dvd : (2 : ℤ) ^ (k - 1) ∣ (2 : ℤ) ^ (k + 1 - ν) := by
      have hle : 2 ^ (k + 1 - ν) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hz : ((2 ^ (k + 1) - 2 ^ (k + 1 - ν) : ℕ) : ℤ) = (2 : ℤ) ^ (k + 1) - (2 : ℤ) ^ (k + 1 - ν) := by
        zify [hle]
      rw [hz] at hdvd_sq
      exact (dvd_sub_right hpow1).mp hdvd_sq
    have hle_exp := Int.le_of_dvd (by positivity) hsub_dvd
    have hlt_exp : (2 : ℤ) ^ (k + 1 - ν) < (2 : ℤ) ^ (k - 1) := by
      have : (2 : ℕ) ^ (k + 1 - ν) < 2 ^ (k - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    omega
  have hE_le : E' ≤ ∑ x : Cube n, excess (g x) := by
    have h1 := twiceVolume_eq_odd_plus_excess g
    have h2 := twiceVolume_eq_odd_plus_excess g'
    rw [hodd'_card] at h2
    omega
  have hE_lt_Delta : (∑ x : Cube n, excess (g x)) < (2 : ℤ) ^ (k - ν) := by
    have h1 := twiceVolume_eq_odd_plus_excess g
    have hle_pow : 2 ^ (k + 1 - ν) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hW_int : ((oddSupport g).card : ℤ) = (2 : ℤ) ^ (k + 1) - (2 : ℤ) ^ (k + 1 - ν) := by
      rw [hW_card]; zify [hle_pow]
    have hpow1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
    have hpow2 : (2 : ℤ) ^ (k + 1 - ν) = 2 * (2 : ℤ) ^ (k - ν) := by
      have : k + 1 - ν = (k - ν) + 1 := by omega
      rw [this, pow_succ]; ring
    omega
  have hν_eq3 : ν = 3 := by
    by_contra hne3
    have hν4 : 4 ≤ ν := by omega
    have hk6 : 6 ≤ k := by omega
    let Q : Cube I.card → ℤ := fun y => P_fn y * (P_fn y - 1) * (P_fn y + 1)
    have hQ_deg : WalshDegLe 6 Q := walsh_deg_cubic_le hP_deg2
    have hQ_ne : ∃ y : Cube I.card, Q y ≠ 0 := by
      by_contra hnone
      push_neg at hnone
      have hall_le1 : ∀ y : Cube I.card, |g' y| ≤ 1 := by
        intro y
        have hQy := hnone y
        have hP_cases : P_fn y = 0 ∨ P_fn y = 1 ∨ P_fn y = -1 := by
          rcases mul_eq_zero.mp hQy with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega))
        have hchi_pm : chi Finset.univ y = 1 ∨ chi Finset.univ y = -1 := int_sq_eq_one (chi_sq (Finset.univ : Finset (Fin I.card)) y)
        rw [abs_le]
        rcases hchi_pm with hc | hc <;> rcases hP_cases with hp | hp | hp <;>
          simp [P_fn, hc] at hp <;> omega
      have hE'0 : E' = 0 := by
        apply Finset.sum_eq_zero
        intro y _
        have := abs_le.mp (hall_le1 y)
        unfold excess ab; split_ifs <;> omega
      omega
    have hQ_card := walsh_deg_support_card_ge hQ_deg hQ_ne (by rw [hI_card]; omega)
    rw [show I.card - 6 = k + 2 - 6 by omega] at hQ_card
    have hsupp_le : ((support Q).card : ℤ) ≤ E' := by
      have hpt : ∀ y ∈ support Q, (1 : ℤ) ≤ excess (g' y) := by
        intro y hy
        rw [mem_support] at hy
        have hge2 : 2 ≤ |g' y| := by
          by_contra hlt2
          have hbounds := abs_lt.mp (lt_of_not_ge hlt2)
          have hcases : g' y = 0 ∨ g' y = 1 ∨ g' y = -1 := by omega
          have hchi_pm : chi Finset.univ y = 1 ∨ chi Finset.univ y = -1 := int_sq_eq_one (chi_sq (Finset.univ : Finset (Fin I.card)) y)
          rcases hchi_pm with hc | hc <;> rcases hcases with hg0 | hg0 | hg0 <;>
            apply hy <;> simp [Q, P_fn, hc, hg0]
        rw [abs_eq_max_neg, max_def] at hge2
        unfold excess ab; split_ifs at * <;> omega
      calc ((support Q).card : ℤ)
          = ∑ _y ∈ support Q, (1 : ℤ) := by simp
        _ ≤ ∑ y ∈ support Q, excess (g' y) := Finset.sum_le_sum hpt
        _ ≤ ∑ y : Cube I.card, excess (g' y) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun y _ _ => by unfold excess ab; split_ifs <;> omega)
    have hpow_ge : (2 : ℤ) ^ (k - ν) ≤ (2 : ℤ) ^ (k + 2 - 6) := by
      have : 2 ^ (k - ν) ≤ 2 ^ (k + 2 - 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hQ_card_z : (2 : ℤ) ^ (k + 2 - 6) ≤ (support Q).card := by exact_mod_cast hQ_card
    omega
  subst hν_eq3
  refine ⟨rfl, ?_⟩
  let E := ∑ x : Cube n, excess (g x)
  let D : ℤ := (2 : ℤ) ^ (k - 3)
  have hE_pos : 0 < E := lt_of_lt_of_le hE'_pos hE_le
  have hED : E < D := hE_lt_Delta
  have hle_pow : 2 ^ (k + 1 - 3) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hW_int : ((oddSupport g).card : ℤ) = 2 * (2 : ℤ) ^ k - 2 * D := by
    have hz : ((oddSupport g).card : ℤ) = (2 : ℤ) ^ (k + 1) - (2 : ℤ) ^ (k + 1 - 3) := by
      rw [hW_card]; zify [hle_pow]
    have hpow1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
    have hpow2 : (2 : ℤ) ^ (k + 1 - 3) = 2 * D := by
      have : k + 1 - 3 = (k - 3) + 1 := by omega
      rw [this, pow_succ]; simp [D]; ring
    omega
  have hvol_eq : twiceVolume g = 2 * ((2 : ℤ) ^ k - D) + 2 * E := by
    rw [twiceVolume_eq_odd_plus_excess, hW_int]; ring
  have hall_zero : ∀ u : Cube n, toZMod u ∈ H → (∀ x, plus u g x = 0) ∨ (∀ x, minus u g x = 0) := by
    intro u huH
    by_contra hboth
    push_neg at hboth
    rcases hboth with ⟨hplus_ne, hminus_ne⟩
    have hop := oddPeriod_of_oddSupport_period ((hH_per u).mpr huH)
    have htr := split_is_trade hg hop
    have hle_sum := split_exact_norm_le hop
    have hM2 : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      nth_rw 1 [this, pow_succ]; ring
    have hDM : 2 * D ≤ (2 : ℤ) ^ (k - 1) := by
      have h1 : 2 ^ (k - 3 + 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1z : (2 : ℤ) ^ (k - 3 + 1) ≤ (2 : ℤ) ^ (k - 1) := by exact_mod_cast h1
      rw [pow_succ] at h1z
      linarith
    have ha_gap := first_gap (by omega : 0 < k) htr.1 hplus_ne
    have hb_gap := first_gap (by omega : 0 < k) htr.2 hminus_ne
    have hboth_min : twiceVolume (plus u g) = (2 : ℤ) ^ k ∧ twiceVolume (minus u g) = (2 : ℤ) ^ k := by
      have ha2 : twiceVolume (plus u g) = 2 * (2 : ℤ) ^ (k - 1) ∨ 3 * (2 : ℤ) ^ (k - 1) ≤ twiceVolume (plus u g) := by
        omega
      have hb2 : twiceVolume (minus u g) = 2 * (2 : ℤ) ^ (k - 1) ∨ 3 * (2 : ℤ) ^ (k - 1) ≤ twiceVolume (minus u g) := by
        omega
      set M' : ℤ := (2 : ℤ) ^ (k - 1)
      have hs' : twiceVolume (plus u g) + twiceVolume (minus u g) ≤ 4 * M' - 2 * D + 4 * E := by
        have : twiceVolume g + 2 * E = 4 * M' - 2 * D + 4 * E := by rw [hvol_eq, hM2]; ring
        linarith
      have h1 : twiceVolume (plus u g) = 2 * M' := by omega
      have h2 : twiceVolume (minus u g) = 2 * M' := by omega
      rw [hM2]; exact ⟨h1, h2⟩
    obtain ⟨_, _, _, _, ha_val, _, _⟩ := minimal_trade_exists_basis htr.1 hplus_ne hboth_min.1
    obtain ⟨_, _, _, _, hb_val, _, _⟩ := minimal_trade_exists_basis htr.2 hminus_ne hboth_min.2
    have ha_plane := minimal_trade_support_plane htr.1 hplus_ne hboth_min.1
    have hb_plane := minimal_trade_support_plane htr.2 hminus_ne hboth_min.2
    have hg_sum : ∀ x, g x = plus u g x + minus u g x := fun x => (split_reconstruction _ _ (hop x)).1.symm
    have hW_cd : oddSupport g = symmDiff (support (plus u g)) (support (minus u g)) := by
      have heq : oddSupport g = oddSupport (fun x => plus u g x + minus u g x) := by
        congr 1; funext x; exact hg_sum x
      rw [heq]; exact oddSupport_add_of_minimal ha_val hb_val
    let C := support (plus u g) ∩ support (minus u g)
    have hC_card_int : (C.card : ℤ) = D := by
      have hs := symmDiff_card_eq (support (plus u g)) (support (minus u g))
      rw [← hW_cd, affine_plane_card ha_plane, affine_plane_card hb_plane] at hs
      have hsz : ((oddSupport g).card : ℤ) + 2 * (C.card : ℤ) = (2 : ℤ) ^ k + (2 : ℤ) ^ k := by exact_mod_cast hs
      rw [hW_int] at hsz; omega
    have hC_card : C.card = 2 ^ (k - 3) := by unfold D at hC_card_int; exact_mod_cast hC_card_int
    have hC_ne : C.Nonempty := Finset.card_pos.mp (by rw [hC_card]; positivity)
    obtain ⟨H', hdimH', hH'_per⟩ := typeA_period_group ha_plane hb_plane hC_ne hC_card (by norm_num) (by omega)
    rw [← hW_cd] at hH'_per
    have hHH' : H = H' := by
      ext v
      let w := ofZMod v
      have hw : toZMod w = v := (cubeZModEquiv n).right_inv v
      rw [← hw, ← hH_per w, hH'_per w]
    rw [hHH', hdimH'] at hH_dim
    omega
  have hdvd_E := period_divisibility H fun u hu =>
    ⟨oddPeriod_of_oddSupport_period ((hH_per u).mpr hu), hall_zero u hu⟩
  rw [hH_dim] at hdvd_E
  have hsub_eq : k + 2 - 2 * 3 = k - 4 := by omega
  rw [hsub_eq] at hdvd_E
  have hD_twice : D = 2 * (2 : ℤ) ^ (k - 4) := by
    have : k - 3 = (k - 4) + 1 := by omega
    simp only [D]; rw [this, pow_succ]; ring
  obtain ⟨m, hm⟩ := hdvd_E
  have hm_eq1 : m = 1 := by
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (k - 4) := by positivity
    nlinarith
  have hE_eq : E = (2 : ℤ) ^ (k - 4) := by unfold E; rw [hm, hm_eq1, mul_one]
  rw [hvol_eq, hD_twice, hE_eq]
  ring

end Lemma8_Theorem9_TypeB

#print axioms twiceVolume_eq_odd_plus_excess
#print axioms oddPeriod_of_oddSupport_period
#print axioms split_exact_norm_le
#print axioms period_split_one_zero
#print axioms excess_flip_eq_of_split_zero
#print axioms period_divisibility
#print axioms first_gap
#print axioms oddSupport_add_of_minimal
#print axioms typeA_spectrum
#print axioms typeA_excess_structure
#print axioms typeB_spectrum
end GapsVerification
