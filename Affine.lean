module

public import CubeCore

@[expose] public section

namespace GapsVerification
open scoped BigOperators

section Lemma2_MinimalTrade

lemma minimal_trade_exists_basis {n k : ℕ} {g : Cube n → ℤ}
    (hg : IsTrade k g) (hn : ∃ x, g x ≠ 0) (hvol : twiceVolume g = (2 : ℤ) ^ k) :
    ∃ (S : Finset (Fin n)) (c : ℤ),
      S.card = k ∧ (c = 1 ∨ c = -1) ∧
      (∀ x : Cube n, g x = 0 ∨ g x = 1 ∨ g x = -1) ∧
      (∀ a : Cube n, ∃! x : Cube n, (∀ i ∈ S, x i = a i) ∧ g x ≠ 0) ∧
      (∀ x : Cube n, g x ≠ 0 → g x = c * chi S x) := by
  classical
  let hasNZ (S : Finset (Fin n)) : Prop :=
    ∃ a : Cube n, (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = a i), g x) ≠ 0
  have huniv : hasNZ Finset.univ := by
    obtain ⟨x₀, hx₀⟩ := hn
    refine ⟨x₀, ?_⟩
    have hfilt : Finset.univ.filter (fun x : Cube n => ∀ i ∈ (Finset.univ : Finset (Fin n)), x i = x₀ i) = {x₀} := by
      ext x; simp [funext_iff]
    rw [hfilt, Finset.sum_singleton]
    exact hx₀
  obtain ⟨S, hS, hSmin⟩ := Finset.exists_min_image (Finset.univ.filter hasNZ) Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv⟩⟩
  rw [Finset.mem_filter] at hS
  have hSne := hS.2
  have hkS : k ≤ S.card := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨a, ha⟩ := hSne
    exact ha (hg S a hlt)
  have hflip_neg : ∀ (i : Fin n) (hi : i ∈ S) (a : Cube n),
      (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = flip (fun m => decide (m = i)) a j), g x) =
      - (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = a j), g x) := by
    intro i hi a
    have hzero : (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j ∈ S.erase i, x j = a j), g x) = 0 := by
      by_contra hnz
      have hmem : S.erase i ∈ Finset.univ.filter hasNZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hnz⟩
      have hle := hSmin (S.erase i) hmem
      have hlt := Finset.card_erase_lt_of_mem hi
      omega
    have hsplit :
        Finset.univ.filter (fun x : Cube n => ∀ j ∈ S.erase i, x j = a j) =
        Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = a j) ∪
        Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = flip (fun m => decide (m = i)) a j) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_cases hxi : x i = a i
        · left
          intro j hj
          by_cases hji : j = i
          · subst hji; exact hxi
          · exact hx j (Finset.mem_erase.mpr ⟨hji, hj⟩)
        · right
          intro j hj
          by_cases hji : j = i
          · subst j
            simp only [flip, decide_true, Bool.xor_true]
            exact (by decide : ∀ b d : Bool, b ≠ d → b = !d) _ _ hxi

          · have : flip (fun m => decide (m = i)) a j = a j := by simp [flip, hji]
            rw [this]
            exact hx j (Finset.mem_erase.mpr ⟨hji, hj⟩)
      · rintro (hx | hx) j hj
        · exact hx j (Finset.erase_subset i S hj)
        · have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have : flip (fun m => decide (m = i)) a j = a j := by simp [flip, hji]
          rw [← this]
          exact hx j (Finset.erase_subset i S hj)
    have hdisj : Disjoint
        (Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = a j))
        (Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = flip (fun m => decide (m = i)) a j)) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have h1 := (Finset.mem_filter.mp hx₁).2 i hi
      have h2 := (Finset.mem_filter.mp hx₂).2 i hi
      unfold flip at h2
      cases a i <;> simp_all
    rw [hsplit, Finset.sum_union hdisj] at hzero
    omega
  let c : ℤ := ∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = false), g x
  have hfib_formula : ∀ a : Cube n,
      (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = a j), g x) = c * chi S a := by
    intro a
    have hind : ∀ (m : ℕ) (a : Cube n), (S.filter (fun j => a j = true)).card = m →
        (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = a j), g x) = c * chi S a := by
      intro m
      induction m with
      | zero =>
        intro a hm
        have ha_false : ∀ j ∈ S, a j = false := by
          intro j hj
          by_contra hne
          have htrue : a j = true := by cases a j <;> simp_all
          have hmem : j ∈ S.filter (fun j => a j = true) := Finset.mem_filter.mpr ⟨hj, htrue⟩
          have hpos := Finset.card_pos.mpr ⟨j, hmem⟩
          omega
        have hfilt :
            Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = a j) =
            Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = false) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h j hj => (h j hj).trans (ha_false j hj), fun h j hj => (h j hj).trans (ha_false j hj).symm⟩
        have hchi : chi S a = 1 := by
          unfold chi
          apply Finset.prod_eq_one
          intro j hj
          simp [bitSign, ha_false j hj]
        rw [hfilt, hchi, mul_one]
      | succ m ih =>
        intro a hm
        have hne_filt : (S.filter (fun j => a j = true)).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨i, hi_mem⟩ := hne_filt
        rw [Finset.mem_filter] at hi_mem
        rcases hi_mem with ⟨hiS, hai⟩
        let u : Cube n := fun j => decide (j = i)
        let a' := flip u a
        have hm' : (S.filter (fun j => a' j = true)).card = m := by
          have heq : S.filter (fun j => a' j = true) = (S.filter (fun j => a j = true)).erase i := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_erase, a', u, flip]
            by_cases hji : j = i
            · subst hji; simp [hai]
            · simp [hji]
          rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hiS, hai⟩), hm]
          simp
        have ha_flip : a = flip u a' := (flip_flip u a).symm
        rw [ha_flip, hflip_neg i hiS a', ih a' hm', chi_flip_single i S a', if_pos hiS]
        ring
    exact hind (S.filter (fun j => a j = true)).card a rfl
  have hc_ne : c ≠ 0 := by
    obtain ⟨a, ha⟩ := hSne
    rw [hfib_formula a] at ha
    intro hc0
    apply ha
    simp [hc0]
  have hsum_fib : twiceVolume g =
      ∑ y : Cube S.card, ∑ x ∈ Finset.univ.filter (fun x : Cube n =>
        ∀ idx : Fin S.card, x ((S.orderIsoOfFin rfl).toEquiv idx).1 = y idx), |g x| := by
    let e := (S.orderIsoOfFin rfl).toEquiv
    unfold twiceVolume
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_eq']
      exact ⟨fun _ => ⟨fun idx => x (e idx).1, fun _ => rfl⟩, fun _ => trivial⟩
    · intro y₁ _ y₂ _ hne
      apply Finset.disjoint_left.mpr
      intro x hx₁ hx₂
      apply hne
      funext idx
      exact ((Finset.mem_filter.mp hx₁).2 idx).symm.trans ((Finset.mem_filter.mp hx₂).2 idx)
  have hlow_fib : ∀ y : Cube S.card,
      |c| ≤ ∑ x ∈ Finset.univ.filter (fun x : Cube n =>
        ∀ idx : Fin S.card, x ((S.orderIsoOfFin rfl).toEquiv idx).1 = y idx), |g x| := by
    intro y
    let e := (S.orderIsoOfFin rfl).toEquiv
    let a : Cube n := fun i => if h : i ∈ S then y (e.symm ⟨i, h⟩) else false
    have hfilt :
        Finset.univ.filter (fun x : Cube n => ∀ idx : Fin S.card, x (e idx).1 = y idx) =
        Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = a i) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx i hi
        simpa [a, hi] using hx (e.symm ⟨i, hi⟩)
      · intro hx idx
        have := hx (e idx).1 (e idx).2
        simpa [a, (e idx).2] using this
    rw [hfilt]
    have htri := Finset.abs_sum_le_sum_abs g (Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = a i))
    rw [hfib_formula a, abs_mul] at htri
    have hchi1 : |chi S a| = 1 := by
      have hsq := chi_sq S a
      have : chi S a = 1 ∨ chi S a = -1 := int_sq_eq_one hsq
      rcases this with h | h <;> rw [h] <;> decide
    rw [hchi1, mul_one] at htri
    exact htri
  have hcard_y : (Finset.univ : Finset (Cube S.card)).card = 2 ^ S.card := by
    simp [Fintype.card_fun, Fintype.card_bool]
  have hvol_ge : (2 : ℤ) ^ S.card * |c| ≤ twiceVolume g := by
    rw [hsum_fib]
    calc (2 : ℤ) ^ S.card * |c|
        = ∑ _y : Cube S.card, |c| := by
          rw [Finset.sum_const, hcard_y, nsmul_eq_mul]
          push_cast; ring
      _ ≤ ∑ y : Cube S.card, ∑ x ∈ Finset.univ.filter (fun x : Cube n =>
            ∀ idx : Fin S.card, x ((S.orderIsoOfFin rfl).toEquiv idx).1 = y idx), |g x| :=
          Finset.sum_le_sum fun y _ => hlow_fib y
  have hc_abs_ge : 1 ≤ |c| := by
    have hpos : 0 < |c| := abs_pos.mpr hc_ne
    omega
  have hScard_eq : S.card = k := by
    by_contra hne_card
    have hlt : k < S.card := lt_of_le_of_ne hkS (Ne.symm hne_card)
    have h2 : (2 : ℤ) ^ (k + 1) ≤ (2 : ℤ) ^ S.card := pow_le_pow_right₀ (by norm_num) hlt
    have h3 : (2 : ℤ) ^ (k + 1) ≤ (2 : ℤ) ^ S.card * |c| := by nlinarith
    rw [pow_succ] at h2 h3
    have hp : (0 : ℤ) < 2 ^ k := by positivity
    linarith
  have hc_abs_eq : |c| = 1 := by
    rw [hScard_eq, hvol] at hvol_ge
    have hpos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    nlinarith
  have hc_cases : c = 1 ∨ c = -1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hc_abs_eq with h | h <;> tauto
  have hfib_abs_eq : ∀ y : Cube S.card,
      (∑ x ∈ Finset.univ.filter (fun x : Cube n =>
        ∀ idx : Fin S.card, x ((S.orderIsoOfFin rfl).toEquiv idx).1 = y idx), |g x|) = 1 := by
    intro y
    by_contra hne1
    have hge := hlow_fib y
    rw [hc_abs_eq] at hge
    have hgt : 1 < ∑ x ∈ Finset.univ.filter (fun x : Cube n =>
        ∀ idx : Fin S.card, x ((S.orderIsoOfFin rfl).toEquiv idx).1 = y idx), |g x| := by omega
    have hstrict : (2 : ℤ) ^ S.card < twiceVolume g := by
      rw [hsum_fib]
      calc (2 : ℤ) ^ S.card
          = ∑ _z : Cube S.card, (1 : ℤ) := by
            rw [Finset.sum_const, hcard_y, nsmul_eq_mul]; push_cast; ring
        _ < ∑ z : Cube S.card, ∑ x ∈ Finset.univ.filter (fun x : Cube n =>
              ∀ idx : Fin S.card, x ((S.orderIsoOfFin rfl).toEquiv idx).1 = z idx), |g x| := by
            apply Finset.sum_lt_sum
            · intro z _
              have := hlow_fib z
              rw [hc_abs_eq] at this
              exact this
            · exact ⟨y, Finset.mem_univ y, hgt⟩
    rw [hScard_eq, hvol] at hstrict
    exact lt_irrefl _ hstrict
  have huniq : ∀ a : Cube n, ∃! x : Cube n, (∀ i ∈ S, x i = a i) ∧ g x ≠ 0 := by
    intro a
    let e := (S.orderIsoOfFin rfl).toEquiv
    let y : Cube S.card := fun idx => a (e idx).1
    have hfilt :
        Finset.univ.filter (fun x : Cube n => ∀ idx : Fin S.card, x (e idx).1 = y idx) =
        Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = a i) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx i hi
        simpa [y, e.apply_symm_apply ⟨i, hi⟩] using hx (e.symm ⟨i, hi⟩)
      · intro hx idx
        exact hx (e idx).1 (e idx).2
    have hsum1 := hfib_abs_eq y
    rw [hfilt] at hsum1
    have hpos_ex : ∃ x ∈ Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = a i), g x ≠ 0 := by
      by_contra hnone
      push_neg at hnone
      have hz : (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = a i), |g x|) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [hnone x hx]
      omega
    obtain ⟨x₀, hx₀, hgx₀⟩ := hpos_ex
    have hgx₀_abs : |g x₀| = 1 := by
      have hle := Finset.single_le_sum (s := Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = a i))
        (f := fun x => |g x|) (fun _ _ => abs_nonneg _) hx₀
      have hpos : 0 < |g x₀| := abs_pos.mpr hgx₀
      omega
    refine ⟨x₀, ⟨(Finset.mem_filter.mp hx₀).2, hgx₀⟩, ?_⟩
    rintro x₁ ⟨hx₁, hgx₁⟩
    by_contra hne
    have hpair : |g x₀| + |g x₁| ≤
        ∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = a i), |g x| := by
      have hx₁_mem : x₁ ∈ Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = a i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁⟩
      have hsub : {x₀, x₁} ⊆ Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = a i) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => |g x|) hsub (fun _ _ _ => abs_nonneg _)
      rw [Finset.sum_pair (Ne.symm hne)] at hs
      exact hs
    have hpos1 : 0 < |g x₁| := abs_pos.mpr hgx₁
    omega
  have hval : ∀ x : Cube n, g x = 0 ∨ g x = 1 ∨ g x = -1 := by
    intro x
    by_cases hx : g x = 0
    · exact Or.inl hx
    · right
      let e := (S.orderIsoOfFin rfl).toEquiv
      let y : Cube S.card := fun idx => x (e idx).1
      have hsum1 := hfib_abs_eq y
      have hxmem : x ∈ Finset.univ.filter (fun z : Cube n => ∀ idx : Fin S.card, z (e idx).1 = y idx) := by
        simp [y]
      have hle := Finset.single_le_sum (s := Finset.univ.filter (fun z : Cube n => ∀ idx : Fin S.card, z (e idx).1 = y idx))
        (f := fun z => |g z|) (fun _ _ => abs_nonneg _) hxmem
      have hpos : 0 < |g x| := abs_pos.mpr hx
      have habs1 : |g x| = 1 := le_antisymm (hle.trans hsum1.le) (by omega)
      exact abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs1
  have hform : ∀ x : Cube n, g x ≠ 0 → g x = c * chi S x := by
    intro x hx
    obtain ⟨x₀, ⟨hx₀S, hgx₀⟩, huniq₀⟩ := huniq x
    have hxx₀ : x = x₀ := huniq₀ x ⟨fun _ _ => rfl, hx⟩
    have hsum_single :
        (∑ z ∈ Finset.univ.filter (fun z : Cube n => ∀ i ∈ S, z i = x i), g z) = g x := by
      apply Finset.sum_eq_single x
      · intro z hz hzx
        by_contra hgz
        exact hzx ((huniq₀ z ⟨(Finset.mem_filter.mp hz).2, hgz⟩).trans hxx₀.symm)
      · intro h; exfalso; apply h; simp
    rw [← hsum_single, hfib_formula x]
  exact ⟨S, c, hScard_eq, hc_cases, hval, huniq, hform⟩

lemma minimal_trade_affine_coords {n k : ℕ} {g : Cube n → ℤ}
    (hg : IsTrade k g) (hn : ∃ x, g x ≠ 0) (hvol : twiceVolume g = (2 : ℤ) ^ k) :
    ∃ (S : Finset (Fin n)) (c : ℤ),
      S.card = k ∧ (c = 1 ∨ c = -1) ∧
      (∀ x : Cube n, g x ≠ 0 → g x = c * chi S x) ∧
      (∀ a : Cube n, ∃! x : Cube n, (∀ i ∈ S, x i = a i) ∧ g x ≠ 0) ∧
      (∀ j : Fin n, ∃ (b : Bool) (opt : Option (Fin n)),
        (∀ i, opt = some i → i ∈ S) ∧
        (∀ x : Cube n, g x ≠ 0 → x j = match opt with
          | none => b
          | some i => Bool.xor b (x i))) := by
  classical
  obtain ⟨S, c, hScard, hc, hval, huniq, hform⟩ := minimal_trade_exists_basis hg hn hvol
  refine ⟨S, c, hScard, hc, hform, huniq, ?_⟩
  intro j
  by_cases hjS : j ∈ S
  · refine ⟨false, some j, fun i hi => by injection hi with h; exact h ▸ hjS, ?_⟩
    intro x _
    simp
  · let e := (S.orderIsoOfFin rfl).toEquiv
    let lift (y : Cube S.card) : Cube n :=
      Classical.choose (huniq (fun i => if h : i ∈ S then y (e.symm ⟨i, h⟩) else false)).exists
    have hlift_spec : ∀ y : Cube S.card,
        (∀ i ∈ S, lift y i = if h : i ∈ S then y (e.symm ⟨i, h⟩) else false) ∧ g (lift y) ≠ 0 :=
      fun y => Classical.choose_spec (huniq (fun i => if h : i ∈ S then y (e.symm ⟨i, h⟩) else false)).exists
    let f : Cube S.card → ℤ := fun y => bitSign (lift y j)
    have hf_sq : ∀ y, f y * f y = 1 := fun y => bitSign_sq _
    have hf_ortho : ∀ I : Finset (Fin S.card), 2 ≤ I.card → (∑ y : Cube S.card, f y * chi I y) = 0 := by
      intro I hI
      let I' : Finset (Fin n) := I.image (fun idx => (e idx).1)
      have hI'sub : I' ⊆ S := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨idx, _, rfl⟩
        exact (e idx).2
      have hI'card : I'.card = I.card := Finset.card_image_of_injective I (fun a b h => e.injective (Subtype.ext h))
      let K : Finset (Fin n) := insert j (S \ I')
      have hj_not_sdiff : j ∉ S \ I' := fun h => hjS (Finset.sdiff_subset h)
      have hKcard : K.card < k := by
        have hk2 : 2 ≤ k := hI.trans (by rw [← hI'card, ← hScard]; exact Finset.card_le_card hI'sub)
        rw [Finset.card_insert_of_notMem hj_not_sdiff, Finset.card_sdiff_of_subset hI'sub, hScard, hI'card]
        omega
      have hzero := trade_chi_sum_eq_zero hg hKcard
      have hsum_eq : (∑ x : Cube n, g x * chi K x) = c * ∑ y : Cube S.card, f y * chi I y := by
        have hpart : (∑ x : Cube n, g x * chi K x) = ∑ y : Cube S.card, g (lift y) * chi K (lift y) := by
          rw [← Finset.sum_subset (s₁ := Finset.univ.image lift) (Finset.subset_univ _)]
          · rw [Finset.sum_image]
            intro y₁ _ y₂ _ heq
            funext idx
            have h1 := (hlift_spec y₁).1 (e idx).1 (e idx).2
            have h2 := (hlift_spec y₂).1 (e idx).1 (e idx).2
            rw [heq] at h1
            have h3 := h1.symm.trans h2
            simpa [(e idx).2] using h3
          · intro x _ hx_not_img
            have hgx0 : g x = 0 := by
              by_contra hgx
              apply hx_not_img
              rw [Finset.mem_image]
              let y : Cube S.card := fun idx => x (e idx).1
              refine ⟨y, Finset.mem_univ _, ?_⟩
              have h1 := (hlift_spec y).1
              have h2 := (hlift_spec y).2
              exact (huniq x).unique ⟨fun i hi => by simpa [y, hi] using (h1 i hi), h2⟩ ⟨fun _ _ => rfl, hgx⟩
            simp [hgx0]
        rw [hpart, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hgl : g (lift y) = c * chi S (lift y) := hform (lift y) (hlift_spec y).2
        have hchiK : chi K (lift y) = bitSign (lift y j) * chi (S \ I') (lift y) := by
          unfold chi
          exact Finset.prod_insert hj_not_sdiff
        have hchiS : chi S (lift y) * chi (S \ I') (lift y) = chi I' (lift y) := by
          rw [chi_mul_chi]
          congr 1
          ext i
          simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
          constructor
          · rintro (⟨hiS, hnot⟩ | ⟨⟨hiS, _⟩, hnot⟩)
            · by_contra hiI'; exact hnot ⟨hiS, hiI'⟩
            · exact False.elim (hnot hiS)
          · intro hiI'
            left
            exact ⟨hI'sub hiI', fun h => h.2 hiI'⟩
        have hchiI' : chi I' (lift y) = chi I y := by
          unfold chi
          rw [Finset.prod_image (fun a _ b _ h => e.injective (Subtype.ext h))]
          refine Finset.prod_congr rfl fun idx _ => ?_
          have h1 := (hlift_spec y).1 (e idx).1 (e idx).2
          simp only [(e idx).2, ↓reduceDIte, e.symm_apply_apply] at h1
          rw [h1]
        rw [hgl, hchiK]
        calc c * chi S (lift y) * (bitSign (lift y j) * chi (S \ I') (lift y))
            = c * (bitSign (lift y j) * (chi S (lift y) * chi (S \ I') (lift y))) := by ring
          _ = c * (f y * chi I y) := by rw [hchiS, hchiI']
      rw [hzero] at hsum_eq
      rcases hc with rfl | rfl <;> omega
    let c₀ : ℤ := ∑ y : Cube S.card, f y
    let ci (idx : Fin S.card) : ℤ := ∑ y : Cube S.card, f y * bitSign (y idx)
    have hfourier : ∀ y : Cube S.card,
        (2 : ℤ) ^ S.card * f y = c₀ + ∑ idx : Fin S.card, ci idx * bitSign (y idx) := by
      intro y
      have h1 : (2 : ℤ) ^ S.card * f y = ∑ z : Cube S.card, f z * (∑ I : Finset (Fin S.card), chi I z * chi I y) := by
        have hinner : ∀ z : Cube S.card, (∑ I : Finset (Fin S.card), chi I z * chi I y) =
            if z = y then (2 : ℤ) ^ S.card else 0 := fun z => chi_dual_ortho z y
        simp_rw [hinner]
        simp [mul_comm]
      rw [h1]
      have hswap : (∑ z : Cube S.card, f z * ∑ I : Finset (Fin S.card), chi I z * chi I y) =
          ∑ I : Finset (Fin S.card), (∑ z : Cube S.card, f z * chi I z) * chi I y := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hswap]
      have hle1 : ∀ I : Finset (Fin S.card),
          (∑ z : Cube S.card, f z * chi I z) * chi I y =
          if I.card ≤ 1 then (∑ z : Cube S.card, f z * chi I z) * chi I y else 0 := by
        intro I
        split_ifs with hI
        · rfl
        · have hge2 : 2 ≤ I.card := by omega
          rw [hf_ortho I hge2, zero_mul]


      have hfilt' : (∑ I : Finset (Fin S.card), (∑ z : Cube S.card, f z * chi I z) * chi I y) =
          ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin S.card) => I.card ≤ 1), (∑ z : Cube S.card, f z * chi I z) * chi I y := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun I _ => hle1 I
      rw [hfilt']
      have hsplit1 : Finset.univ.filter (fun I : Finset (Fin S.card) => I.card ≤ 1) =
          insert ∅ (Finset.univ.image (fun idx : Fin S.card => ({idx} : Finset (Fin S.card)))) := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hI
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hI with h0 | h1
          · left; exact Finset.card_eq_zero.mp h0
          · right
            obtain ⟨idx, rfl⟩ := Finset.card_eq_one.mp h1
            exact ⟨idx, rfl⟩
        · rintro (rfl | ⟨idx, rfl⟩) <;> simp
      rw [hsplit1, Finset.sum_insert (by simp)]
      rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
      simp [c₀, ci, chi]
    have hdiv_ci : ∀ idx : Fin S.card, ∃ ai : ℤ, ci idx = (2 : ℤ) ^ S.card * ai := by
      intro idx
      let y₀ : Cube S.card := fun _ => false
      let y₁ : Cube S.card := flip (fun m => decide (m = idx)) y₀
      have hf0 := hfourier y₀
      have hf1 := hfourier y₁
      have hdiff : (2 : ℤ) ^ S.card * (f y₀ - f y₁) = 2 * ci idx := by
        have hsum_eq : (∑ m : Fin S.card, ci m * bitSign (y₀ m)) - (∑ m : Fin S.card, ci m * bitSign (y₁ m)) =
            2 * ci idx := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single idx]
          · simp [y₀, y₁, flip, bitSign]; ring
          · intro m _ hm
            have hmy : y₁ m = y₀ m := by simp [y₁, y₀, flip, hm]
            rw [hmy, sub_self]
          · intro h; exact absurd (Finset.mem_univ idx) h
        linarith
      have hfy_diff : f y₀ - f y₁ = 0 ∨ f y₀ - f y₁ = 2 ∨ f y₀ - f y₁ = -2 := by
        have h0 : f y₀ = 1 ∨ f y₀ = -1 := int_sq_eq_one (hf_sq y₀)
        have h1 : f y₁ = 1 ∨ f y₁ = -1 := int_sq_eq_one (hf_sq y₁)
        omega
      rcases hfy_diff with h | h | h
      · refine ⟨0, ?_⟩; rw [h] at hdiff; linarith
      · refine ⟨1, ?_⟩; rw [h] at hdiff; linarith
      · refine ⟨-1, ?_⟩; rw [h] at hdiff; linarith
    choose ai hai using hdiv_ci
    have hdiv_c0 : ∃ a₀ : ℤ, c₀ = (2 : ℤ) ^ S.card * a₀ := by
      let y₀ : Cube S.card := fun _ => false
      have hf0 := hfourier y₀
      simp_rw [hai] at hf0
      have hfy0 : f y₀ = 1 ∨ f y₀ = -1 := int_sq_eq_one (hf_sq y₀)
      have hsum_ai : (∑ idx : Fin S.card, (2 : ℤ) ^ S.card * ai idx * bitSign (y₀ idx)) =
          (2 : ℤ) ^ S.card * ∑ idx : Fin S.card, ai idx * bitSign (y₀ idx) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => by ring
      rw [hsum_ai] at hf0
      refine ⟨f y₀ - ∑ idx : Fin S.card, ai idx * bitSign (y₀ idx), ?_⟩
      linarith
    obtain ⟨a₀, ha₀⟩ := hdiv_c0
    have hparseval : a₀ * a₀ + ∑ idx : Fin S.card, ai idx * ai idx = 1 := by
      have heq : (2 : ℤ) ^ S.card * (2 : ℤ) ^ S.card =
          c₀ * c₀ + ∑ idx : Fin S.card, ci idx * ci idx := by
        calc (2 : ℤ) ^ S.card * (2 : ℤ) ^ S.card
            = ∑ y : Cube S.card, (2 : ℤ) ^ S.card * (f y * f y) := by
              simp [hf_sq, Fintype.card_fun, nsmul_eq_mul]
          _ = ∑ y : Cube S.card, (c₀ + ∑ idx : Fin S.card, ci idx * bitSign (y idx)) * f y := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [← mul_assoc, hfourier]
          _ = c₀ * c₀ + ∑ idx : Fin S.card, ci idx * ci idx := by
              simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
              congr 1
              · rw [← Finset.mul_sum]
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun idx _ => ?_
                conv_rhs => rhs; unfold ci
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by ring

      have hrhs2 : c₀ * c₀ + ∑ idx : Fin S.card, ci idx * ci idx =
          (2 : ℤ) ^ S.card * (2 : ℤ) ^ S.card * (a₀ * a₀ + ∑ idx : Fin S.card, ai idx * ai idx) := by
        rw [ha₀]
        simp_rw [hai]
        have hsum_ai : (∑ idx : Fin S.card, ((2 : ℤ) ^ S.card * ai idx) * ((2 : ℤ) ^ S.card * ai idx)) =
            (2 : ℤ) ^ S.card * (2 : ℤ) ^ S.card * ∑ idx : Fin S.card, ai idx * ai idx := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ => by ring
        rw [hsum_ai]
        ring
      rw [hrhs2] at heq
      have hpow_ne : (2 : ℤ) ^ S.card ≠ 0 := pow_ne_zero S.card (by norm_num)
      exact (mul_left_cancel₀ (mul_ne_zero hpow_ne hpow_ne)
        ((mul_one _).trans heq)).symm

    have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ S.card := by positivity
    have hf_eval : ∀ x : Cube n, g x ≠ 0 → f (fun idx => x (e idx).1) = bitSign (x j) := by
      intro x hx
      let y : Cube S.card := fun idx => x (e idx).1
      have h1 := (hlift_spec y).1
      have h2 := (hlift_spec y).2
      have hxeq : lift y = x :=
        (huniq x).unique ⟨fun i hi => by simpa [y, hi] using (h1 i hi), h2⟩ ⟨fun _ _ => rfl, hx⟩
      simp [f, y, hxeq]
    rcases int_sq_sum_eq_one a₀ ai hparseval with ⟨rfl, hall0⟩ | ⟨rfl, hall0⟩ | ⟨rfl, idx₀, hidx₀, hall0⟩
    · refine ⟨false, none, fun _ h => by simp at h, ?_⟩
      intro x hx
      have hfy := hfourier (fun idx => x (e idx).1)
      rw [ha₀] at hfy
      simp_rw [hai, hall0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at hfy
      have hfx : f (fun idx => x (e idx).1) = 1 := mul_left_cancel₀ (ne_of_gt hpow_pos) hfy
      rw [hf_eval x hx] at hfx
      cases hxj : x j <;> simp_all [bitSign]
    · refine ⟨true, none, fun _ h => by simp at h, ?_⟩
      intro x hx
      have hfy := hfourier (fun idx => x (e idx).1)
      rw [ha₀] at hfy
      simp_rw [hai, hall0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at hfy
      have hfx : f (fun idx => x (e idx).1) = -1 := mul_left_cancel₀ (ne_of_gt hpow_pos) hfy
      rw [hf_eval x hx] at hfx
      cases hxj : x j <;> simp_all [bitSign]
    · refine ⟨decide (ai idx₀ = -1), some (e idx₀).1, ?_, ?_⟩
      · intro i hi; injection hi with h; exact h ▸ (e idx₀).2
      · intro x hx
        have hfy := hfourier (fun idx => x (e idx).1)
        rw [ha₀, mul_zero, zero_add] at hfy
        have hsum_single : (∑ idx : Fin S.card, ci idx * bitSign (x (e idx).1)) =
            (2 : ℤ) ^ S.card * (ai idx₀ * bitSign (x (e idx₀).1)) := by
          rw [Finset.sum_eq_single idx₀]
          · rw [hai idx₀]; ring
          · intro idx _ hne; rw [hai idx, hall0 idx hne]; ring
          · intro h; exact absurd (Finset.mem_univ idx₀) h
        rw [hsum_single] at hfy
        have hfx : f (fun idx => x (e idx).1) = ai idx₀ * bitSign (x (e idx₀).1) :=
          mul_left_cancel₀ (by positivity) hfy
        rw [hf_eval x hx] at hfx
        rcases hidx₀ with h1 | h1 <;> rw [h1] at hfx ⊢ <;> cases hxj : x j <;> cases hxi : x (e idx₀).1 <;> simp_all [bitSign]

theorem minimal_trade_support_plane {n k : ℕ} {g : Cube n → ℤ}
    (hg : IsTrade k g) (hn : ∃ x, g x ≠ 0) (hvol : twiceVolume g = (2 : ℤ) ^ k) :
    IsAffinePlane n k (support g) := by
  classical
  obtain ⟨S, c, hScard, hc, hform, huniq, hcoords⟩ := minimal_trade_affine_coords hg hn hvol
  choose b opt hoptS hoptEq using hcoords
  obtain ⟨x₀, hx₀⟩ := hn
  let e := (S.orderIsoOfFin rfl).toEquiv
  let φ : (Fin S.card → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun v j => match opt j with
        | none => 0
        | some i => if h : i ∈ S then v (e.symm ⟨i, h⟩) else 0
      map_add' := fun v w => by
        funext j
        simp only [Pi.add_apply]
        cases opt j <;> simp <;> split_ifs <;> simp

      map_smul' := fun r v => by
        funext j
        simp only [Pi.smul_apply, RingHom.id_apply]
        cases opt j <;> simp <;> split_ifs <;> simp }
  have φapp (v : Fin S.card → ZMod 2) (j : Fin n) : φ v j =
      match opt j with
      | none => 0
      | some i => if h : i ∈ S then v (e.symm ⟨i, h⟩) else 0 := rfl
  let U := LinearMap.range φ
  have hinj : Function.Injective φ := by
    intro v₁ v₂ heq
    funext idx
    have hj := congrFun heq (e idx).1
    -- For i = (e idx).1 ∈ S, opt i must be some i
    have hopt_i : opt (e idx).1 = some (e idx).1 := by
      -- Because for any a, there is x ∈ supp g with x (e idx).1 = a (e idx).1
      -- Actually, if opt i = none, x i = b i on supp g, contradicting huniq!
      -- If opt i = some i' with i' ≠ i, pick a with a i ≠ boolXor (b i) (a i'), contradicting huniq!
      by_contra hne
      let a₀ : Cube n := fun m => false
      let a₁ : Cube n := fun m => decide (m = (e idx).1)
      obtain ⟨y₀, ⟨hy₀S, hy₀g⟩, _⟩ := huniq a₀
      obtain ⟨y₁, ⟨hy₁S, hy₁g⟩, _⟩ := huniq a₁
      have heq0 := hoptEq (e idx).1 y₀ hy₀g
      have heq1 := hoptEq (e idx).1 y₁ hy₁g
      have hy0i : y₀ (e idx).1 = false := hy₀S (e idx).1 (e idx).2
      have hy1i : y₁ (e idx).1 = true := by simpa [a₁] using hy₁S (e idx).1 (e idx).2
      cases hopt_case : opt (e idx).1 with
      | none =>
        rw [hopt_case] at heq0 heq1
        rw [hy0i] at heq0; rw [hy1i] at heq1
        exact absurd (heq0.trans heq1.symm) (by decide)
      | some i' =>
        have hi'S : i' ∈ S := hoptS (e idx).1 i' hopt_case
        have hi'ne : i' ≠ (e idx).1 := fun h => hne (hopt_case.trans (congrArg some h))
        rw [hopt_case] at heq0 heq1
        have hy0i' : y₀ i' = false := hy₀S i' hi'S
        have hy1i' : y₁ i' = false := by simpa [a₁, hi'ne] using hy₁S i' hi'S
        dsimp only at heq0 heq1
        rw [hy0i, hy0i'] at heq0
        rw [hy1i, hy1i'] at heq1
        exact absurd (heq0.trans heq1.symm) (by decide)
    simp only [φapp, hopt_i, (e idx).2, ↓reduceDIte, e.symm_apply_apply] at hj
    exact hj
  have hdim : Module.finrank (ZMod 2) U = k := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun, hScard]
  refine ⟨x₀, U, hdim, ?_⟩
  intro x
  rw [mem_support]
  constructor
  · intro hx
    refine ⟨fun idx => (toZMod x - toZMod x₀) (e idx).1, ?_⟩
    funext j
    simp only [φapp]
    have hxj := hoptEq j x hx
    have hx0j := hoptEq j x₀ hx₀
    cases hopt_case : opt j with
    | none =>
      simp only [hopt_case] at hxj hx0j
      simp only [Pi.sub_apply, toZMod, hxj, hx0j, sub_self]
    | some i =>
      have hiS : i ∈ S := hoptS j i hopt_case
      simp only [hopt_case] at hxj hx0j
      simp only [hiS, ↓reduceDIte]
      have hidx : (e (e.symm ⟨i, hiS⟩)).1 = i := by simp
      simp only [e.apply_symm_apply]
      simp only [Pi.sub_apply, toZMod, hxj, hx0j, boolToZMod_xor]
      ring
  · rintro ⟨v, hv⟩
    -- Uniqueness: let x' be the unique element of support g matching x on S
    obtain ⟨x', ⟨hx'S, hx'g⟩, _⟩ := huniq x
    have hx'_eq : x = x' := by
      funext j
      -- First show for all i ∈ S, x i = x' i (true by hx'S)
      -- Then for general j, use hv and hoptEq for x' and x₀!
      have hv_idx : ∀ idx : Fin S.card, v idx = (toZMod x - toZMod x₀) (e idx).1 := by
        intro idx
        have hj := congrFun hv (e idx).1
        -- same opt (e idx).1 = some (e idx).1 argument:
        have hopt_i : opt (e idx).1 = some (e idx).1 := by
          by_contra hne
          let a₀ : Cube n := fun _ => false
          let a₁ : Cube n := fun m => decide (m = (e idx).1)
          obtain ⟨y₀, ⟨hy₀S, hy₀g⟩, _⟩ := huniq a₀
          obtain ⟨y₁, ⟨hy₁S, hy₁g⟩, _⟩ := huniq a₁
          have heq0 := hoptEq (e idx).1 y₀ hy₀g
          have heq1 := hoptEq (e idx).1 y₁ hy₁g
          have hy0i : y₀ (e idx).1 = false := hy₀S (e idx).1 (e idx).2
          have hy1i : y₁ (e idx).1 = true := by simpa [a₁] using hy₁S (e idx).1 (e idx).2
          cases hopt_case : opt (e idx).1 with
          | none =>
            rw [hopt_case, hy0i] at heq0; rw [hopt_case, hy1i] at heq1
            exact absurd (heq0.trans heq1.symm) (by decide)
          | some i' =>
            have hi'S : i' ∈ S := hoptS (e idx).1 i' hopt_case
            have hi'ne : i' ≠ (e idx).1 := fun h => hne (hopt_case.trans (congrArg some h))
            rw [hopt_case] at heq0 heq1
            have hy0i' : y₀ i' = false := hy₀S i' hi'S
            have hy1i' : y₁ i' = false := by simpa [a₁, hi'ne] using hy₁S i' hi'S
            dsimp only at heq0 heq1
            rw [hy0i, hy0i'] at heq0; rw [hy1i, hy1i'] at heq1
            exact absurd (heq0.trans heq1.symm) (by decide)
        simp only [φapp, hopt_i, (e idx).2, ↓reduceDIte, e.symm_apply_apply] at hj
        exact hj
      have hj_zmod := congrFun hv j
      have hx'j := hoptEq j x' hx'g
      have hx0j := hoptEq j x₀ hx₀
      cases hopt_case : opt j with
      | none =>
        simp only [hopt_case] at hx'j hx0j
        simp only [φapp, hopt_case] at hj_zmod
        have : toZMod x j = toZMod x₀ j := sub_eq_zero.mp hj_zmod.symm
        have hxj0 : x j = x₀ j := by
          have := congrArg zmodToBool this
          simpa [toZMod, zmodToBool_boolToZMod] using this
        rw [hxj0, hx0j, hx'j]
      | some i =>
        have hiS : i ∈ S := hoptS j i hopt_case
        simp only [hopt_case] at hx'j hx0j
        simp only [φapp, hopt_case, hiS, ↓reduceDIte] at hj_zmod
        rw [hv_idx (e.symm ⟨i, hiS⟩)] at hj_zmod
        have hidx : (e (e.symm ⟨i, hiS⟩)).1 = i := by simp
        rw [hidx] at hj_zmod
        have hxi : x i = x' i := (hx'S i hiS).symm
        have hsub : boolToZMod (x j) - boolToZMod (x₀ j) = boolToZMod (x i) - boolToZMod (x₀ i) := hj_zmod.symm
        have hsum : boolToZMod (x j) = boolToZMod (b j) + boolToZMod (x i) := by
          have hx0_zmod : boolToZMod (x₀ j) = boolToZMod (b j) + boolToZMod (x₀ i) := by
            rw [hx0j, boolToZMod_xor]
          rw [hx0_zmod] at hsub
          calc boolToZMod (x j)
              = (boolToZMod (x j) - (boolToZMod (b j) + boolToZMod (x₀ i))) + (boolToZMod (b j) + boolToZMod (x₀ i)) := by abel
            _ = (boolToZMod (x i) - boolToZMod (x₀ i)) + (boolToZMod (b j) + boolToZMod (x₀ i)) := by rw [hsub]
            _ = boolToZMod (b j) + boolToZMod (x i) := by abel
        rw [← boolToZMod_xor, hxi, ← hx'j] at hsum
        have := congrArg zmodToBool hsum
        simpa [zmodToBool_boolToZMod] using this
    rw [hx'_eq]
    exact hx'g

theorem minimal_trade_sign_unique {n k : ℕ} {g₁ g₂ : Cube n → ℤ}
    (hg₁ : IsTrade k g₁) (hn₁ : ∃ x, g₁ x ≠ 0) (hv₁ : twiceVolume g₁ = (2 : ℤ) ^ k)
    (hg₂ : IsTrade k g₂) (hn₂ : ∃ x, g₂ x ≠ 0) (hv₂ : twiceVolume g₂ = (2 : ℤ) ^ k)
    (hsupp : support g₁ = support g₂) :
    (∀ x, g₁ x = g₂ x) ∨ (∀ x, g₁ x = - g₂ x) := by
  classical
  obtain ⟨S, c₁, hScard, hc₁, hval₁, huniq₁, hform₁⟩ := minimal_trade_exists_basis hg₁ hn₁ hv₁
  -- Project g₂ onto S; since support g₂ = support g₁, each fiber over S has exactly one nonzero point of g₂
  have hS_inj : ∀ a : Cube n, ∃! x : Cube n, (∀ i ∈ S, x i = a i) ∧ g₂ x ≠ 0 := by
    intro a
    obtain ⟨x₀, ⟨hx₀S, hx₀g₁⟩, huniq₀⟩ := huniq₁ a
    have hx₀g₂ : g₂ x₀ ≠ 0 := by
      rw [← mem_support, ← hsupp, mem_support]; exact hx₀g₁
    refine ⟨x₀, ⟨hx₀S, hx₀g₂⟩, ?_⟩
    intro x₁ ⟨hx₁S, hx₁g₂⟩
    have hx₁g₁ : g₁ x₁ ≠ 0 := by
      rw [← mem_support, hsupp, mem_support]; exact hx₁g₂
    exact huniq₀ x₁ ⟨hx₁S, hx₁g₁⟩
  -- For any i ∈ S, summing g₂ on S \ {i} is 0 since (S.erase i).card < k
  have hflip_neg₂ : ∀ (i : Fin n) (hi : i ∈ S) (a : Cube n),
      (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = flip (fun m => decide (m = i)) a j), g₂ x) =
      - (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = a j), g₂ x) := by
    intro i hi a
    have hcard_lt : (S.erase i).card < k := by
      exact (Finset.card_erase_lt_of_mem hi).trans_eq hScard
    have hzero := hg₂ (S.erase i) a hcard_lt
    have hsplit :
        Finset.univ.filter (fun x : Cube n => ∀ j ∈ S.erase i, x j = a j) =
        Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = a j) ∪
        Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = flip (fun m => decide (m = i)) a j) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_cases hxi : x i = a i
        · left
          intro j hj
          by_cases hji : j = i
          · subst j; exact hxi
          · exact hx j (Finset.mem_erase.mpr ⟨hji, hj⟩)
        · right; intro j hj; by_cases hji : j = i
          · subst j
            simp only [flip, decide_true, Bool.xor_true]
            exact (by decide : ∀ b d : Bool, b ≠ d → b = !d) _ _ hxi
          · have : flip (fun m => decide (m = i)) a j = a j := by simp [flip, hji]
            rw [this]; exact hx j (Finset.mem_erase.mpr ⟨hji, hj⟩)
      · rintro (hx | hx) j hj
        · exact hx j (Finset.erase_subset i S hj)
        · have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have : flip (fun m => decide (m = i)) a j = a j := by simp [flip, hji]
          rw [← this]; exact hx j (Finset.erase_subset i S hj)
    have hdisj : Disjoint
        (Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = a j))
        (Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = flip (fun m => decide (m = i)) a j)) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have h1 := (Finset.mem_filter.mp hx₁).2 i hi
      have h2 := (Finset.mem_filter.mp hx₂).2 i hi
      unfold flip at h2; cases a i <;> simp_all
    rw [hsplit, Finset.sum_union hdisj] at hzero
    omega
  let c₂ : ℤ := ∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = false), g₂ x
  have hfib₂ : ∀ a : Cube n,
      (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = a j), g₂ x) = c₂ * chi S a := by
    intro a
    have hind : ∀ (m : ℕ) (a : Cube n), (S.filter (fun j => a j = true)).card = m →
        (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = a j), g₂ x) = c₂ * chi S a := by
      intro m; induction m with
      | zero =>
        intro a hm
        have ha_false : ∀ j ∈ S, a j = false := by
          intro j hj; by_contra hne
          have htrue : a j = true := by cases a j <;> simp_all
          have hpos : 0 < (S.filter (fun j => a j = true)).card := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, htrue⟩⟩
          omega
        have hfilt :
            Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = a j) =
            Finset.univ.filter (fun x : Cube n => ∀ j ∈ S, x j = false) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h j hj => (h j hj).trans (ha_false j hj), fun h j hj => (h j hj).trans (ha_false j hj).symm⟩
        have hchi : chi S a = 1 := by
          unfold chi; apply Finset.prod_eq_one; intro j hj; simp [bitSign, ha_false j hj]
        rw [hfilt, hchi, mul_one]
      | succ m ih =>
        intro a hm
        obtain ⟨i, hi_mem⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun j => a j = true)).card)
        rw [Finset.mem_filter] at hi_mem
        rcases hi_mem with ⟨hiS, hai⟩
        let u : Cube n := fun j => decide (j = i)
        let a' := flip u a
        have hm' : (S.filter (fun j => a' j = true)).card = m := by
          have heq : S.filter (fun j => a' j = true) = (S.filter (fun j => a j = true)).erase i := by
            ext j; simp only [Finset.mem_filter, Finset.mem_erase, a', u, flip]
            by_cases hji : j = i
            · subst j; simp [hai]
            · simp [hji]
          rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hiS, hai⟩), hm]; simp
        rw [(flip_flip u a).symm, hflip_neg₂ i hiS a', ih a' hm', chi_flip_single i S a', if_pos hiS]; ring
    exact hind (S.filter (fun j => a j = true)).card a rfl
  have hg₂_form : ∀ x : Cube n, g₂ x ≠ 0 → g₂ x = c₂ * chi S x := by
    intro x hx
    obtain ⟨x₀, ⟨hx₀S, hgx₀⟩, huniq₀⟩ := hS_inj x
    have hxx₀ : x = x₀ := huniq₀ x ⟨fun _ _ => rfl, hx⟩
    have hsum_single :
        (∑ z ∈ Finset.univ.filter (fun z : Cube n => ∀ i ∈ S, z i = x i), g₂ z) = g₂ x := by
      apply Finset.sum_eq_single x
      · intro z hz hzx; by_contra hgz
        exact hzx ((huniq₀ z ⟨(Finset.mem_filter.mp hz).2, hgz⟩).trans hxx₀.symm)
      · intro h; exfalso; apply h; simp
    rw [← hsum_single, hfib₂ x]
  -- Since |g₂ x| = 1 on support g₂ (by minimal_trade_exists_basis on g₂), |c₂| = 1
  obtain ⟨_, _, _, _, hval₂, _, _⟩ := minimal_trade_exists_basis hg₂ hn₂ hv₂
  obtain ⟨x₀, hx₀⟩ := hn₂
  have hc₂_pm : c₂ = 1 ∨ c₂ = -1 := by
    have h1 := hg₂_form x₀ hx₀
    have h2 := hval₂ x₀
    have hchi : chi S x₀ = 1 ∨ chi S x₀ = -1 := int_sq_eq_one (chi_sq S x₀)
    rcases h2 with h | h | h
    · exact absurd h hx₀
    · rcases hchi with h' | h'
      · left; rw [h, h'] at h1; omega
      · right; rw [h, h'] at h1; omega
    · rcases hchi with h' | h'
      · right; rw [h, h'] at h1; omega
      · left; rw [h, h'] at h1; omega
  have hsame : c₁ = c₂ ∨ c₁ = -c₂ := by
    omega
  rcases hsame with rfl | hneg
  · left
    intro x
    by_cases hx : g₁ x = 0
    · have hx₂ : g₂ x = 0 := by
        by_contra h
        exact (mem_support.mp (hsupp.symm ▸ mem_support.mpr h : x ∈ support g₁)) hx
      rw [hx, hx₂]
    · have hx₂ : g₂ x ≠ 0 := mem_support.mp (hsupp ▸ mem_support.mpr hx)
      rw [hform₁ x hx, hg₂_form x hx₂]
  · right
    intro x
    by_cases hx : g₁ x = 0
    · have hx₂ : g₂ x = 0 := by
        by_contra h
        exact (mem_support.mp (hsupp.symm ▸ mem_support.mpr h : x ∈ support g₁)) hx
      rw [hx, hx₂, neg_zero]
    · have hx₂ : g₂ x ≠ 0 := mem_support.mp (hsupp ▸ mem_support.mpr hx)
      rw [hform₁ x hx, hg₂_form x hx₂, hneg]
      ring

theorem minimal_trade_inter_cancellations {n k : ℕ} {g₁ g₂ : Cube n → ℤ}
    (hg₁ : IsTrade k g₁) (hn₁ : ∃ x, g₁ x ≠ 0) (hv₁ : twiceVolume g₁ = (2 : ℤ) ^ k)
    (hg₂ : IsTrade k g₂) (hn₂ : ∃ x, g₂ x ≠ 0) (hv₂ : twiceVolume g₂ = (2 : ℤ) ^ k)
    (hne : (support g₁ ∩ support g₂).Nonempty) :
    let C := support g₁ ∩ support g₂
    let canc := (C.filter (fun x => g₁ x = - g₂ x)).card
    canc = 0 ∨ 2 * canc = C.card ∨ canc = C.card := by
  classical
  obtain ⟨S₁, c₁, _, hc₁, _, _, hform₁⟩ := minimal_trade_exists_basis hg₁ hn₁ hv₁
  obtain ⟨S₂, c₂, _, hc₂, _, _, hform₂⟩ := minimal_trade_exists_basis hg₂ hn₂ hv₂
  have hA₁ := minimal_trade_support_plane hg₁ hn₁ hv₁
  have hA₂ := minimal_trade_support_plane hg₂ hn₂ hv₂
  obtain ⟨d, _, _, x₀, U, _, hmemC⟩ := affine_plane_inter hA₁ hA₂ hne
  let C := support g₁ ∩ support g₂
  let I := symmDiff S₁ S₂
  have hprod : ∀ x ∈ C, g₁ x * g₂ x = (c₁ * c₂) * chi I x := by
    intro x hx
    rw [Finset.mem_inter, mem_support, mem_support] at hx
    rw [hform₁ x hx.1, hform₂ x hx.2]
    calc (c₁ * chi S₁ x) * (c₂ * chi S₂ x)
        = (c₁ * c₂) * (chi S₁ x * chi S₂ x) := by ring
      _ = (c₁ * c₂) * chi I x := by rw [chi_mul_chi]
  have hneg_iff : ∀ x ∈ C, g₁ x = - g₂ x ↔ g₁ x * g₂ x = -1 := by
    intro x hx
    rw [Finset.mem_inter, mem_support, mem_support] at hx
    have h1 : g₁ x = 1 ∨ g₁ x = -1 := by
      have := hform₁ x hx.1
      have hchi : chi S₁ x = 1 ∨ chi S₁ x = -1 := int_sq_eq_one (chi_sq S₁ x)
      rcases hc₁ with rfl | rfl <;> rcases hchi with h | h <;> rw [this, h] <;> norm_num
    have h2 : g₂ x = 1 ∨ g₂ x = -1 := by
      have := hform₂ x hx.2
      have hchi : chi S₂ x = 1 ∨ chi S₂ x = -1 := int_sq_eq_one (chi_sq S₂ x)
      rcases hc₂ with rfl | rfl <;> rcases hchi with h | h <;> rw [this, h] <;> norm_num
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide
  by_cases hodd : ∃ u : Cube n, toZMod u ∈ U ∧ chi I u = -1
  · right; left
    obtain ⟨u, huU, hchiu⟩ := hodd
    have hper : ∀ x, x ∈ C ↔ flip u x ∈ C :=
      (affine_plane_period_iff hmemC u).mpr huU
    let A := C.filter (fun x => g₁ x = - g₂ x)
    let B := C.filter (fun x => g₁ x ≠ - g₂ x)
    have hAB_card : A.card = B.card := by
      refine Finset.card_bij (fun x _ => flip u x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        have hfxC : flip u x ∈ C := (hper x).mp hx.1
        refine ⟨hfxC, ?_⟩
        rw [hneg_iff x hx.1] at hx
        change ¬ g₁ (flip u x) = -g₂ (flip u x)
        rw [hneg_iff (flip u x) hfxC, hprod (flip u x) hfxC, chi_flip, hchiu]
        have hx1 := hprod x hx.1
        rw [hx.2] at hx1
        intro hneg1
        have : (c₁ * c₂) * (-1 * chi I x) = - ((c₁ * c₂) * chi I x) := by ring
        rw [this, ← hx1] at hneg1
        omega
      · intro x₁ _ x₂ _ heq
        have := congrArg (flip u) heq
        simpa [flip_flip] using this
      · intro y hy
        rw [Finset.mem_filter] at hy
        have hfyC : flip u y ∈ C := (hper y).mp hy.1
        refine ⟨flip u y, Finset.mem_filter.mpr ⟨hfyC, ?_⟩, flip_flip u y⟩
        rw [hneg_iff (flip u y) hfyC, hprod (flip u y) hfyC, chi_flip, hchiu]
        have hy1 := hprod y hy.1
        have hy_ne : g₁ y * g₂ y ≠ -1 := fun h => hy.2 ((hneg_iff y hy.1).mpr h)
        have hpm : g₁ y * g₂ y = 1 ∨ g₁ y * g₂ y = -1 := by
          have hchi : chi I y = 1 ∨ chi I y = -1 := int_sq_eq_one (chi_sq I y)
          rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl <;> rcases hchi with h | h <;>
            rw [hy1, h] <;> norm_num
        have hy_pos : g₁ y * g₂ y = 1 := by omega
        rw [hy_pos] at hy1
        calc (c₁ * c₂) * (-1 * chi I y) = - ((c₁ * c₂) * chi I y) := by ring
          _ = -1 := by rw [← hy1]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      exact (Finset.mem_filter.mp hxB).2 (Finset.mem_filter.mp hxA).2
    have hunion : A ∪ B = C := Finset.filter_union_filter_not_eq (fun x => g₁ x = -g₂ x) C
    have hsum : A.card + B.card = C.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    change 2 * A.card = C.card
    omega
  · push_neg at hodd
    have hconst : ∀ x ∈ C, chi I x = chi I x₀ := by
      intro x hx
      have hxU : toZMod x - toZMod x₀ ∈ U := (hmemC x).mp hx
      let u := ofZMod (toZMod x - toZMod x₀)
      have huU : toZMod u ∈ U := by
        change toZMod (ofZMod (toZMod x - toZMod x₀)) ∈ U
        rw [show toZMod (ofZMod (toZMod x - toZMod x₀)) = toZMod x - toZMod x₀ from (cubeZModEquiv n).right_inv _]; exact hxU
      have hchi_u : chi I u = 1 := by
        have h1 : chi I u = 1 ∨ chi I u = -1 := int_sq_eq_one (chi_sq I u)
        have hne := hodd u huU
        omega
      have hx_flip : x = flip u x₀ := by
        apply toZMod_inj
        rw [toZMod_flip]
        change toZMod x = toZMod x₀ + toZMod (ofZMod (toZMod x - toZMod x₀))
        rw [show toZMod (ofZMod (toZMod x - toZMod x₀)) = toZMod x - toZMod x₀ from (cubeZModEquiv n).right_inv _]
        abel
      rw [hx_flip, chi_flip, hchi_u, one_mul]
    have hprod_const : ∀ x ∈ C, g₁ x * g₂ x = g₁ x₀ * g₂ x₀ := by
      intro x hx
      have hx₀C : x₀ ∈ C := (hmemC x₀).mpr (by rw [sub_self]; exact U.zero_mem)
      rw [hprod x hx, hprod x₀ hx₀C, hconst x hx]
    have hx₀C : x₀ ∈ C := (hmemC x₀).mpr (by rw [sub_self]; exact U.zero_mem)
    by_cases hneg0 : g₁ x₀ = - g₂ x₀
    · right; right
      have hfilt : C.filter (fun x => g₁ x = - g₂ x) = C := by
        rw [Finset.filter_eq_self]
        intro x hx
        rw [hneg_iff x hx, hprod_const x hx, ← hneg_iff x₀ hx₀C]
        exact hneg0
      rw [hfilt]
    · left
      have hfilt : C.filter (fun x => g₁ x = - g₂ x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hnegx
        apply hneg0
        rw [hneg_iff x₀ hx₀C, ← hprod_const x hx, ← hneg_iff x hx]
        exact hnegx
      rw [hfilt, Finset.card_empty]

end Lemma2_MinimalTrade

#print axioms minimal_trade_exists_basis
#print axioms minimal_trade_affine_coords
#print axioms minimal_trade_support_plane
#print axioms minimal_trade_sign_unique
#print axioms minimal_trade_inter_cancellations
end GapsVerification
