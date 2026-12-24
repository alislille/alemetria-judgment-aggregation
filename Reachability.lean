module

public import CubeCore

@[expose] public section

namespace GapsVerification
open scoped BigOperators

section Reachability

def parityCubeTrade {m : ℕ} (k : ℕ) (S : Finset (Fin m)) (s : ℤ) (x : Cube m) : ℤ :=
  if ∀ i : Fin m, i ∉ S → x i = false then s * chi S x else 0

lemma parityCubeTrade_is_trade {m k : ℕ} (S : Finset (Fin m)) (hS : S.card = k) (s : ℤ) :
    IsTrade k (parityCubeTrade k S s) := by
  classical
  intro T a hT
  by_cases hzero : ∃ i : Fin m, i ∉ S ∧ i ∈ T ∧ a i = true
  · obtain ⟨i, hiS, hiT, hai⟩ := hzero
    apply Finset.sum_eq_zero
    intro x hx
    have hxi : x i = true := ((Finset.mem_filter.mp hx).2 i hiT).trans hai
    have hnot : ¬ (∀ j : Fin m, j ∉ S → x j = false) := by
      intro h; have := h i hiS; rw [hxi] at this; contradiction
    simp [parityCubeTrade, hnot]
  · have hsub_ne : (S \ T).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have := Finset.card_le_card hempty
      omega
    obtain ⟨i, hi⟩ := hsub_ne
    rw [Finset.mem_sdiff] at hi
    let u : Cube m := fun j => decide (j = i)
    have hfib_flip : ∀ x : Cube m,
        (∀ j ∈ T, x j = a j) ↔ (∀ j ∈ T, flip u x j = a j) := by
      intro x
      constructor <;> intro hx j hj
      · have hne : j ≠ i := fun h => hi.2 (h ▸ hj)
        simpa [flip, u, hne] using hx j hj
      · have hne : j ≠ i := fun h => hi.2 (h ▸ hj)
        simpa [flip, u, hne] using hx j hj
    have hsupp_flip : ∀ x : Cube m,
        (∀ j : Fin m, j ∉ S → x j = false) ↔ (∀ j : Fin m, j ∉ S → flip u x j = false) := by
      intro x
      constructor <;> intro hx j hj
      · have hne : j ≠ i := fun h => hj (h ▸ hi.1)
        simpa [flip, u, hne] using hx j hj
      · have hne : j ≠ i := fun h => hj (h ▸ hi.1)
        simpa [flip, u, hne] using hx j hj
    have hsum_flip : (∑ x ∈ Finset.univ.filter (fun x : Cube m => ∀ j ∈ T, x j = a j), parityCubeTrade k S s x) =
        ∑ x ∈ Finset.univ.filter (fun x : Cube m => ∀ j ∈ T, x j = a j), parityCubeTrade k S s (flip u x) := by
      refine Finset.sum_bij (fun x _ => flip u x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, (hfib_flip x).mp hx.2⟩
      · intro x₁ _ x₂ _ heq
        have := congrArg (flip u) heq
        simpa [flip_flip] using this
      · intro y hy
        rw [Finset.mem_filter] at hy
        exact ⟨flip u y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfib_flip y).mp hy.2⟩, flip_flip u y⟩
      · intro x _; simp only [flip_flip]
    have hsum_neg : (∑ x ∈ Finset.univ.filter (fun x : Cube m => ∀ j ∈ T, x j = a j), parityCubeTrade k S s (flip u x)) =
        - ∑ x ∈ Finset.univ.filter (fun x : Cube m => ∀ j ∈ T, x j = a j), parityCubeTrade k S s x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold parityCubeTrade
      by_cases hxS : ∀ j : Fin m, j ∉ S → x j = false
      · have hfxS : ∀ j : Fin m, j ∉ S → flip u x j = false := (hsupp_flip x).mp hxS
        rw [if_pos hfxS, if_pos hxS, chi_flip_single i S x, if_pos hi.1]
        ring
      · have hfxS : ¬ (∀ j : Fin m, j ∉ S → flip u x j = false) := fun h => hxS ((hsupp_flip x).mpr h)
        rw [if_neg hfxS, if_neg hxS, neg_zero]
    omega

lemma is_trade_add {m k : ℕ} {f₁ f₂ : Cube m → ℤ} (h₁ : IsTrade k f₁) (h₂ : IsTrade k f₂) :
    IsTrade k (fun x => f₁ x + f₂ x) := by
  intro S a hs
  rw [Finset.sum_add_distrib, h₁ S a hs, h₂ S a hs, add_zero]

theorem gaps_reachability (k j : ℕ) (hk : 0 < k) (hj : j < k) :
    ∃ (n : ℕ) (g : Cube n → ℤ),
      IsTrade k g ∧ (∃ x, g x ≠ 0) ∧ (∀ x, g x = 0 ∨ g x = 1 ∨ g x = -1) ∧
      twiceVolume g = 2 * ((2 : ℤ) ^ k - (2 : ℤ) ^ j) := by
  classical
  let n := 2 * k - j
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < k)
  let S₂ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k - j ≤ i.1)
  have hS₁ : S₁.card = k := by
    have hbij : S₁.card = (Finset.range k).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ heq; exact Fin.ext heq
      · intro m hm
        rw [Finset.mem_range] at hm
        have hmn : m < n := by omega
        exact ⟨⟨m, hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hS₂ : S₂.card = k := by
    have hbij : S₂.card = (Finset.range k).card := by
      refine Finset.card_bij (fun i _ => i.1 - (k - j)) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range]
        have := (Finset.mem_filter.mp hi).2
        have := i.2
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        ext; omega
      · intro m hm
        rw [Finset.mem_range] at hm
        have hmn : m + (k - j) < n := by omega
        refine ⟨⟨m + (k - j), hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change k - j ≤ m + (k - j)
          omega
        · change m + (k - j) - (k - j) = m
          omega
    rw [hbij, Finset.card_range]
  let g : Cube n → ℤ := fun x => parityCubeTrade k S₁ 1 x + parityCubeTrade k S₂ (-1) x
  have hg_tr : IsTrade k g := is_trade_add (parityCubeTrade_is_trade S₁ hS₁ 1) (parityCubeTrade_is_trade S₂ hS₂ (-1))
  let A₁ : Finset (Cube n) := Finset.univ.filter (fun x : Cube n => ∀ i : Fin n, i ∉ S₁ → x i = false)
  let A₂ : Finset (Cube n) := Finset.univ.filter (fun x : Cube n => ∀ i : Fin n, i ∉ S₂ → x i = false)
  have hA₁_card : A₁.card = 2 ^ k := by
    let e := (S₁.orderIsoOfFin hS₁).toEquiv
    have hbij : A₁.card = Fintype.card (Cube k) := by
      refine Finset.card_bij (fun x _ => fun idx => x (e idx).1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ heq
        funext i
        by_cases hi : i ∈ S₁
        · have := congrFun heq (e.symm ⟨i, hi⟩)
          simpa [e.apply_symm_apply] using this
        · exact ((Finset.mem_filter.mp hx₁).2 i hi).trans ((Finset.mem_filter.mp hx₂).2 i hi).symm
      · intro y _
        let x : Cube n := fun i => if hi : i ∈ S₁ then y (e.symm ⟨i, hi⟩) else false
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [x, hi]⟩, ?_⟩
        funext idx; simp [x, (e idx).2, e.symm_apply_apply]
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hA₂_card : A₂.card = 2 ^ k := by
    let e := (S₂.orderIsoOfFin hS₂).toEquiv
    have hbij : A₂.card = Fintype.card (Cube k) := by
      refine Finset.card_bij (fun x _ => fun idx => x (e idx).1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ heq
        funext i
        by_cases hi : i ∈ S₂
        · have := congrFun heq (e.symm ⟨i, hi⟩)
          simpa [e.apply_symm_apply] using this
        · exact ((Finset.mem_filter.mp hx₁).2 i hi).trans ((Finset.mem_filter.mp hx₂).2 i hi).symm
      · intro y _
        let x : Cube n := fun i => if hi : i ∈ S₂ then y (e.symm ⟨i, hi⟩) else false
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [x, hi]⟩, ?_⟩
        funext idx; simp [x, (e idx).2, e.symm_apply_apply]
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hS₁₂_card : (S₁ ∩ S₂).card = j := by
    have hbij : (S₁ ∩ S₂).card = (Finset.range j).card := by
      refine Finset.card_bij (fun i _ => i.1 - (k - j)) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi
        rw [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi₁ hi₂
        ext; omega
      · intro m hm
        rw [Finset.mem_range] at hm
        have hmn : m + (k - j) < n := by omega
        refine ⟨⟨m + (k - j), hmn⟩, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩, by simp⟩
    rw [hbij, Finset.card_range]
  have hA₁₂_card : (A₁ ∩ A₂).card = 2 ^ j := by
    let e := ((S₁ ∩ S₂).orderIsoOfFin hS₁₂_card).toEquiv
    have hbij : (A₁ ∩ A₂).card = Fintype.card (Cube j) := by
      refine Finset.card_bij (fun x _ => fun idx => x (e idx).1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hx₁ hx₂
        funext i
        by_cases hi : i ∈ S₁ ∩ S₂
        · have := congrFun heq (e.symm ⟨i, hi⟩)
          simpa [e.apply_symm_apply] using this
        · have hnot : i ∉ S₁ ∨ i ∉ S₂ := by rw [Finset.mem_inter] at hi; tauto
          rcases hnot with h1 | h2
          · exact (hx₁.1.2 i h1).trans (hx₂.1.2 i h1).symm
          · exact (hx₁.2.2 i h2).trans (hx₂.2.2 i h2).symm
      · intro y _
        let x : Cube n := fun i => if hi : i ∈ S₁ ∩ S₂ then y (e.symm ⟨i, hi⟩) else false
        refine ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
            have : i ∉ S₁ ∩ S₂ := fun h => hi (Finset.mem_inter.mp h).1
            simp only [x, dif_neg this]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
            have : i ∉ S₁ ∩ S₂ := fun h => hi (Finset.mem_inter.mp h).2
            simp only [x, dif_neg this]⟩⟩, ?_⟩
        funext idx; simp only [x, dif_pos (e idx).2, e.symm_apply_apply]
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hg_vals : ∀ x : Cube n, g x = 0 ∨ g x = 1 ∨ g x = -1 := by
    intro x
    by_cases hx1 : x ∈ A₁ <;> by_cases hx2 : x ∈ A₂
    · have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      have hchi_eq : chi S₁ x = chi S₂ x := by
        have hS1_eq : chi S₁ x = chi (S₁ ∩ S₂) x := by
          unfold chi
          rw [← Finset.prod_filter_mul_prod_filter_not S₁ (fun i => i ∈ S₂)]
          have hprod1 : ∏ i ∈ S₁.filter (fun i => i ∈ S₂), bitSign (x i) = ∏ i ∈ S₁ ∩ S₂, bitSign (x i) := by
            rfl
          have hprod2 : ∏ i ∈ S₁.filter (fun i => ¬ i ∈ S₂), bitSign (x i) = 1 := by
            apply Finset.prod_eq_one
            intro i hi
            rw [h2 i (Finset.mem_filter.mp hi).2]; decide
          rw [hprod1, hprod2, mul_one]
        have hS2_eq : chi S₂ x = chi (S₁ ∩ S₂) x := by
          unfold chi
          rw [← Finset.prod_filter_mul_prod_filter_not S₂ (fun i => i ∈ S₁)]
          have hprod1 : ∏ i ∈ S₂.filter (fun i => i ∈ S₁), bitSign (x i) = ∏ i ∈ S₁ ∩ S₂, bitSign (x i) := by
            congr 1; ext i; simp [Finset.mem_inter, and_comm]
          have hprod2 : ∏ i ∈ S₂.filter (fun i => ¬ i ∈ S₁), bitSign (x i) = 1 := by
            apply Finset.prod_eq_one
            intro i hi
            rw [h1 i (Finset.mem_filter.mp hi).2]; decide
          rw [hprod1, hprod2, mul_one]
        exact hS1_eq.trans hS2_eq.symm
      left
      simp only [g, parityCubeTrade, if_pos h1, if_pos h2, hchi_eq]
      ring
    · have h1 := (Finset.mem_filter.mp hx1).2
      have h2 : ¬ (∀ i : Fin n, i ∉ S₂ → x i = false) := by simpa [A₂] using hx2
      have hchi : chi S₁ x = 1 ∨ chi S₁ x = -1 := int_sq_eq_one (chi_sq S₁ x)
      simp only [g, parityCubeTrade, if_pos h1, if_neg h2, add_zero, one_mul]
      rcases hchi with h | h <;> simp [h]
    · have h1 : ¬ (∀ i : Fin n, i ∉ S₁ → x i = false) := by simpa [A₁] using hx1
      have h2 := (Finset.mem_filter.mp hx2).2
      have hchi : chi S₂ x = 1 ∨ chi S₂ x = -1 := int_sq_eq_one (chi_sq S₂ x)
      simp only [g, parityCubeTrade, if_neg h1, if_pos h2, zero_add]
      rcases hchi with h | h <;> simp [h]
    · have h1 : ¬ (∀ i : Fin n, i ∉ S₁ → x i = false) := by simpa [A₁] using hx1
      have h2 : ¬ (∀ i : Fin n, i ∉ S₂ → x i = false) := by simpa [A₂] using hx2
      left; simp [g, parityCubeTrade, h1, h2]
  have hvol : twiceVolume g = 2 * ((2 : ℤ) ^ k - (2 : ℤ) ^ j) := by
    have hpt : ∀ x : Cube n, |g x| = if x ∈ symmDiff A₁ A₂ then (1 : ℤ) else 0 := by
      intro x
      by_cases hx1 : x ∈ A₁ <;> by_cases hx2 : x ∈ A₂
      · have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        have hchi_eq : chi S₁ x = chi S₂ x := by
          have hS1_eq : chi S₁ x = chi (S₁ ∩ S₂) x := by
            unfold chi; rw [← Finset.prod_filter_mul_prod_filter_not S₁ (fun i => i ∈ S₂)]
            have hprod1 : ∏ i ∈ S₁.filter (fun i => i ∈ S₂), bitSign (x i) = ∏ i ∈ S₁ ∩ S₂, bitSign (x i) := by
              rfl
            have hprod2 : ∏ i ∈ S₁.filter (fun i => ¬ i ∈ S₂), bitSign (x i) = 1 :=
              Finset.prod_eq_one fun i hi => by rw [h2 i (Finset.mem_filter.mp hi).2]; decide
            rw [hprod1, hprod2, mul_one]
          have hS2_eq : chi S₂ x = chi (S₁ ∩ S₂) x := by
            unfold chi; rw [← Finset.prod_filter_mul_prod_filter_not S₂ (fun i => i ∈ S₁)]
            have hprod1 : ∏ i ∈ S₂.filter (fun i => i ∈ S₁), bitSign (x i) = ∏ i ∈ S₁ ∩ S₂, bitSign (x i) := by
              congr 1; ext i; simp [Finset.mem_inter, and_comm]
            have hprod2 : ∏ i ∈ S₂.filter (fun i => ¬ i ∈ S₁), bitSign (x i) = 1 :=
              Finset.prod_eq_one fun i hi => by rw [h1 i (Finset.mem_filter.mp hi).2]; decide
            rw [hprod1, hprod2, mul_one]
          exact hS1_eq.trans hS2_eq.symm
        have hg0 : g x = 0 := by simp only [g, parityCubeTrade, if_pos h1, if_pos h2, hchi_eq]; ring
        have hnot : x ∉ symmDiff A₁ A₂ := by simp [Finset.mem_symmDiff, hx1, hx2]
        rw [hg0, abs_zero, if_neg hnot]
      · have h1 := (Finset.mem_filter.mp hx1).2
        have h2 : ¬ (∀ i : Fin n, i ∉ S₂ → x i = false) := by simpa [A₂] using hx2
        have hin : x ∈ symmDiff A₁ A₂ := by simp [Finset.mem_symmDiff, hx1, hx2]
        have hchi : chi S₁ x = 1 ∨ chi S₁ x = -1 := int_sq_eq_one (chi_sq S₁ x)
        simp only [g, parityCubeTrade, if_pos h1, if_neg h2, add_zero, one_mul, if_pos hin]
        rcases hchi with h | h <;> rw [h] <;> decide
      · have h1 : ¬ (∀ i : Fin n, i ∉ S₁ → x i = false) := by simpa [A₁] using hx1
        have h2 := (Finset.mem_filter.mp hx2).2
        have hin : x ∈ symmDiff A₁ A₂ := by simp [Finset.mem_symmDiff, hx1, hx2]
        have hchi : chi S₂ x = 1 ∨ chi S₂ x = -1 := int_sq_eq_one (chi_sq S₂ x)
        simp only [g, parityCubeTrade, if_neg h1, if_pos h2, zero_add, if_pos hin]
        rcases hchi with h | h <;> rw [h] <;> decide
      · have h1 : ¬ (∀ i : Fin n, i ∉ S₁ → x i = false) := by simpa [A₁] using hx1
        have h2 : ¬ (∀ i : Fin n, i ∉ S₂ → x i = false) := by simpa [A₂] using hx2
        have hnot : x ∉ symmDiff A₁ A₂ := by simp [Finset.mem_symmDiff, hx1, hx2]
        simp [g, parityCubeTrade, h1, h2, hnot]
    unfold twiceVolume
    simp_rw [hpt, ← Finset.sum_filter]
    have hfilt_eq : Finset.univ.filter (fun x : Cube n => x ∈ symmDiff A₁ A₂) = symmDiff A₁ A₂ := by
      ext x; simp
    rw [hfilt_eq]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hs := symmDiff_card_eq A₁ A₂
    rw [hA₁_card, hA₂_card, hA₁₂_card] at hs
    have hsz : ((symmDiff A₁ A₂).card : ℤ) + 2 * (2 : ℤ) ^ j = (2 : ℤ) ^ k + (2 : ℤ) ^ k := by
      exact_mod_cast hs
    omega
  have hne : ∃ x, g x ≠ 0 := by
    by_contra hnone; push_neg at hnone
    have h0 : twiceVolume g = 0 := by unfold twiceVolume; simp [hnone]
    have hlt : (2 : ℤ) ^ j < (2 : ℤ) ^ k := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) hj
    omega
  exact ⟨n, g, hg_tr, hne, hg_vals, hvol⟩

def constWeightLift {n : ℕ} (g : Cube n → ℤ) (y : Cube (2 * n)) : ℤ :=
  if ∀ i : Fin n, y ⟨2 * i.1 + 1, by omega⟩ = !(y ⟨2 * i.1, by omega⟩)
  then g (fun i => y ⟨2 * i.1, by omega⟩)
  else 0

theorem constWeightLift_weight {n : ℕ} (g : Cube n → ℤ) (y : Cube (2 * n))
    (hy : constWeightLift g y ≠ 0) :
    (Finset.univ.filter (fun j : Fin (2 * n) => y j = true)).card = n := by
  classical
  have hcond : ∀ i : Fin n, y ⟨2 * i.1 + 1, by omega⟩ = !(y ⟨2 * i.1, by omega⟩) := by
    by_contra hnot; apply hy; simp [constWeightLift, hnot]
  have hsum : (Finset.univ.filter (fun j : Fin (2 * n) => y j = true)).card =
      ∑ i : Fin n, ((if y ⟨2 * i.1, by omega⟩ = true then 1 else 0) +
        (if y ⟨2 * i.1 + 1, by omega⟩ = true then 1 else 0)) := by
    have h1 : (Finset.univ.filter (fun j : Fin (2 * n) => y j = true)).card =
        ∑ j : Fin (2 * n), if y j = true then 1 else 0 := by
      rw [← Finset.sum_filter]; simp
    rw [h1]
    let pairEquiv : Fin n × Bool ≃ Fin (2 * n) :=
      { toFun := fun p => if p.2 then ⟨2 * p.1.1 + 1, by omega⟩ else ⟨2 * p.1.1, by omega⟩
        invFun := fun j => (⟨j.1 / 2, by omega⟩, decide (j.1 % 2 = 1))
        left_inv := fun ⟨i, b⟩ => by
          cases b <;> simp <;> ext <;> simp only [Fin.val_mk] <;> omega
        right_inv := fun j => by
          by_cases h : j.1 % 2 = 1 <;> simp [h] <;> ext <;> simp only [Fin.val_mk] <;> omega }
    rw [← Fintype.sum_equiv pairEquiv (fun p => if y (pairEquiv p) = true then 1 else 0)
      (fun j => if y j = true then 1 else 0) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, add_comm]
    rfl
  rw [hsum]
  have hpt : ∀ i : Fin n, (if y ⟨2 * i.1, by omega⟩ = true then 1 else 0) +
      (if y ⟨2 * i.1 + 1, by omega⟩ = true then 1 else 0) = 1 := by
    intro i
    rw [hcond i]
    cases y ⟨2 * i.1, by omega⟩ <;> simp
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem constWeightLift_twiceVolume {n : ℕ} (g : Cube n → ℤ) :
    twiceVolume (constWeightLift g) = twiceVolume g := by
  classical
  unfold twiceVolume
  let S := Finset.univ.filter (fun y : Cube (2 * n) =>
    ∀ i : Fin n, y ⟨2 * i.1 + 1, by omega⟩ = !(y ⟨2 * i.1, by omega⟩))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun y : Cube (2 * n) => ∀ i : Fin n, y ⟨2 * i.1 + 1, by omega⟩ = !(y ⟨2 * i.1, by omega⟩))]
  have hzero : ∑ y ∈ Finset.univ.filter (fun y : Cube (2 * n) =>
      ¬ ∀ i : Fin n, y ⟨2 * i.1 + 1, by omega⟩ = !(y ⟨2 * i.1, by omega⟩)), |constWeightLift g y| = 0 := by
    apply Finset.sum_eq_zero; intro y hy
    simp [constWeightLift, (Finset.mem_filter.mp hy).2]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun y _ i => y ⟨2 * i.1, by omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro y₁ hy₁ y₂ hy₂ heq
    have h1 := (Finset.mem_filter.mp hy₁).2
    have h2 := (Finset.mem_filter.mp hy₂).2
    funext j
    by_cases hj : j.1 % 2 = 0
    · let i : Fin n := ⟨j.1 / 2, by omega⟩
      have hj_eq : j = ⟨2 * i.1, by omega⟩ := by apply Fin.ext; simp only [i, Fin.val_mk]; omega
      rw [hj_eq]; exact congrFun heq i
    · let i : Fin n := ⟨j.1 / 2, by omega⟩
      have hj_eq : j = ⟨2 * i.1 + 1, by omega⟩ := by apply Fin.ext; simp only [i, Fin.val_mk]; omega
      rw [hj_eq, h1 i, h2 i, congrFun heq i]
  · intro x _
    let y : Cube (2 * n) := fun j => if j.1 % 2 = 0 then x ⟨j.1 / 2, by omega⟩ else !(x ⟨j.1 / 2, by omega⟩)
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
    · have h1 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * i.1) % 2 = 0 := by omega
      simp [y, h1, h2, show (2 * i.1 + 1) / 2 = i.1 by omega, show (2 * i.1) / 2 = i.1 by omega]
    · funext i
      have h2 : (2 * i.1) % 2 = 0 := by omega
      simp [y, h2, show (2 * i.1) / 2 = i.1 by omega]
  · intro y hy
    simp [constWeightLift, (Finset.mem_filter.mp hy).2]

theorem constWeightLift_is_trade {n k : ℕ} {g : Cube n → ℤ} (hg : IsTrade k g) :
    IsTrade k (constWeightLift g) := by
  classical
  intro T a hT
  by_cases hbad : ∃ i : Fin n,
      (⟨2 * i.1, by omega⟩ ∈ T ∧ ⟨2 * i.1 + 1, by omega⟩ ∈ T ∧
        a ⟨2 * i.1 + 1, by omega⟩ ≠ !(a ⟨2 * i.1, by omega⟩))
  · obtain ⟨i, h1, h2, hneq⟩ := hbad
    apply Finset.sum_eq_zero; intro y hy
    have hy1 := (Finset.mem_filter.mp hy).2 ⟨2 * i.1, by omega⟩ h1
    have hy2 := (Finset.mem_filter.mp hy).2 ⟨2 * i.1 + 1, by omega⟩ h2
    have hnot : ¬ (∀ j : Fin n, y ⟨2 * j.1 + 1, by omega⟩ = !(y ⟨2 * j.1, by omega⟩)) := by
      intro h; exact hneq (hy2.symm.trans ((h i).trans (congrArg (fun b => !b) hy1)))
    simp [constWeightLift, hnot]
  · let T' : Finset (Fin n) := Finset.univ.filter (fun i : Fin n =>
      ⟨2 * i.1, by omega⟩ ∈ T ∨ ⟨2 * i.1 + 1, by omega⟩ ∈ T)
    have hT'_card : T'.card ≤ T.card := by
      have hsub : T' ⊆ T.image (fun j : Fin (2 * n) => ⟨j.1 / 2, by omega⟩) := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_image]
        rcases hi.2 with h1 | h2
        · exact ⟨⟨2 * i.1, by omega⟩, h1, by ext; simp⟩
        · exact ⟨⟨2 * i.1 + 1, by omega⟩, h2, by ext; simp; omega⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    let a' : Cube n := fun i =>
      if ⟨2 * i.1, by omega⟩ ∈ T then a ⟨2 * i.1, by omega⟩ else !(a ⟨2 * i.1 + 1, by omega⟩)
    rw [← hg T' a' (by omega)]
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun y : Cube (2 * n) => ∀ j ∈ T, y j = a j))
      (fun y : Cube (2 * n) => ∀ i : Fin n, y ⟨2 * i.1 + 1, by omega⟩ = !(y ⟨2 * i.1, by omega⟩))]
    have hzero : ∑ y ∈ (Finset.univ.filter (fun y : Cube (2 * n) => ∀ j ∈ T, y j = a j)).filter
        (fun y : Cube (2 * n) => ¬ ∀ i : Fin n, y ⟨2 * i.1 + 1, by omega⟩ = !(y ⟨2 * i.1, by omega⟩)),
        constWeightLift g y = 0 := by
      apply Finset.sum_eq_zero; intro y hy
      simp [constWeightLift, (Finset.mem_filter.mp hy).2]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun y _ i => y ⟨2 * i.1, by omega⟩) ?_ ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_filter] at hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
      rw [Finset.mem_filter] at hi
      by_cases h1 : (⟨2 * i.1, by omega⟩ : Fin (2 * n)) ∈ T
      · simp [a', h1, hy.1.2 _ h1]
      · have h2 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * n)) ∈ T := hi.2.resolve_left h1
        have heq := hy.2 i
        have hya := hy.1.2 _ h2
        simp only [a', h1, ↓reduceIte]
        rw [heq] at hya
        simpa using congrArg Bool.not hya
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := (Finset.mem_filter.mp hy₁).2
      have h2 := (Finset.mem_filter.mp hy₂).2
      funext j
      by_cases hj : j.1 % 2 = 0
      · let i : Fin n := ⟨j.1 / 2, by omega⟩
        have hj_eq : j = ⟨2 * i.1, by omega⟩ := by apply Fin.ext; simp only [i, Fin.val_mk]; omega
        rw [hj_eq]; exact congrFun heq i
      · let i : Fin n := ⟨j.1 / 2, by omega⟩
        have hj_eq : j = ⟨2 * i.1 + 1, by omega⟩ := by apply Fin.ext; simp only [i, Fin.val_mk]; omega
        rw [hj_eq, h1 i, h2 i, congrFun heq i]
    · intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      let y : Cube (2 * n) := fun j => if j.1 % 2 = 0 then x ⟨j.1 / 2, by omega⟩ else !(x ⟨j.1 / 2, by omega⟩)
      have hy_lift : ∀ i : Fin n, y ⟨2 * i.1 + 1, by omega⟩ = !(y ⟨2 * i.1, by omega⟩) := by
        intro i
        have h1 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * i.1) % 2 = 0 := by omega
        simp [y, h1, h2, show (2 * i.1 + 1) / 2 = i.1 by omega, show (2 * i.1) / 2 = i.1 by omega]
      have hy_T : ∀ j ∈ T, y j = a j := by
        intro j hj
        let i : Fin n := ⟨j.1 / 2, by omega⟩
        have hiT' : i ∈ T' := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_cases h0 : j.1 % 2 = 0
          · left
            have hj_eq : (⟨2 * i.1, by omega⟩ : Fin (2 * n)) = j := by ext; simp [i]; omega
            rw [hj_eq]; exact hj
          · right
            have hj_eq : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * n)) = j := by ext; simp [i]; omega
            rw [hj_eq]; exact hj
        have hxi := hx' i hiT'
        by_cases h0 : j.1 % 2 = 0
        · have hj_eq : (⟨2 * i.1, by omega⟩ : Fin (2 * n)) = j := by ext; simp [i]; omega
          have h1 : (⟨2 * i.1, by omega⟩ : Fin (2 * n)) ∈ T := by rw [hj_eq]; exact hj
          simp [a', h1] at hxi
          exact (show y j = x i by simp only [y, if_pos h0, i]).trans (hxi.trans (congrArg a hj_eq))
        · have hj_eq : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * n)) = j := by ext; simp [i]; omega
          have h2 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * n)) ∈ T := by rw [hj_eq]; exact hj
          by_cases h1 : (⟨2 * i.1, by omega⟩ : Fin (2 * n)) ∈ T
          · have hcomp : a ⟨2 * i.1 + 1, by omega⟩ = !(a ⟨2 * i.1, by omega⟩) := by
              by_contra hc; exact hbad ⟨i, h1, h2, hc⟩
            simp [a', h1] at hxi
            have hyj : y j = !(x i) := by simp only [y, if_neg h0, i]
            rw [hyj, hxi, ← hcomp, hj_eq]
          · simp [a', h1] at hxi
            have hyj : y j = !(x i) := by simp only [y, if_neg h0, i]
            rw [hyj, hxi, Bool.not_not, hj_eq]
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_T⟩, hy_lift⟩, ?_⟩
      funext i
      have h2 : (2 * i.1) % 2 = 0 := by omega
      simp [y, h2, show (2 * i.1) / 2 = i.1 by omega]
    · intro y hy
      simp [constWeightLift, (Finset.mem_filter.mp hy).2]

theorem gaps_reachability_constant_weight (k j : ℕ) (hk : 0 < k) (hj : j < k) :
    ∃ (n : ℕ) (w : ℕ) (G : Cube n → ℤ),
      IsTrade k G ∧ (∃ x, G x ≠ 0) ∧
      (∀ x, G x = 0 ∨ G x = 1 ∨ G x = -1) ∧
      (∀ x, G x ≠ 0 → (Finset.univ.filter (fun i : Fin n => x i = true)).card = w) ∧
      twiceVolume G = 2 * ((2 : ℤ) ^ k - (2 : ℤ) ^ j) := by
  obtain ⟨m, g, hg_tr, hne, hg_vals, hvol⟩ := gaps_reachability k j hk hj
  refine ⟨2 * m, m, constWeightLift g, constWeightLift_is_trade hg_tr, ?_, ?_, ?_, ?_⟩
  · by_contra hnone; push_neg at hnone
    have h0 : twiceVolume (constWeightLift g) = 0 := by unfold twiceVolume; simp [hnone]
    rw [constWeightLift_twiceVolume, hvol] at h0
    have hlt : (2 : ℤ) ^ j < (2 : ℤ) ^ k := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) hj
    omega
  · intro x; unfold constWeightLift; split_ifs
    · exact hg_vals _
    · left; rfl
  · intro x hx; exact constWeightLift_weight g x hx
  · rw [constWeightLift_twiceVolume, hvol]

end Reachability

#print axioms parityCubeTrade_is_trade
#print axioms is_trade_add
#print axioms gaps_reachability
#print axioms constWeightLift_weight
#print axioms constWeightLift_twiceVolume
#print axioms constWeightLift_is_trade
#print axioms gaps_reachability_constant_weight
end GapsVerification
