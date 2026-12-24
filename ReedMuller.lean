module

public import CubeCore
public import Structure

@[expose] public section

/-!
# Reed-Muller Codes, Type A Period Group (Lemma 5), and Sum-of-Squares Divisibility (Lemma 7)

This module formalizes:
1. Reed-Muller membership `InRM m n W` and the proof that `oddSupport g ∈ RM (n - k) n`
   for any `[t]`-trade `g` (`IsTrade k g`).
2. Lemma 5 (`typeA_period_group`): for two affine `k`-planes `A, B` with nonempty
   intersection of size `2^{k-μ}` (`μ ≥ 2`), `Per (symmDiff A B)` is the direction
   `U ⊓ V` of `A ∩ B` (size `2^{k-μ}`).
3. Lemma 7 (`deg_le_two_sum_sq_dvd`): for `P : Cube m → ℤ` of Walsh degree `≤ 2`
   (`m ≥ 3`), `2^{m-3} ∣ ∑ x, P x * P x`.
4. The nonzero polynomial weight lower bound (`walsh_deg_support_card_ge`) and degree bound
   for products (`walsh_deg_cubic_le`).
-/

namespace GapsVerification
open scoped BigOperators

section ReedMuller

def InRM (m n : ℕ) (W : Finset (Cube n)) : Prop :=
  ∀ I : Finset (Fin n), m < I.card →
    Even ((Finset.univ.filter (fun x : Cube n => (∀ j : Fin n, j ∉ I → x j = false) ∧ x ∈ W)).card)

lemma oddSupport_in_RM {n k : ℕ} {g : Cube n → ℤ} (hg : IsTrade k g) (hkn : k ≤ n) :
    InRM (n - k) n (oddSupport g) := by
  intro I hI
  let S : Finset (Fin n) := Finset.univ \ I
  have hScard : S.card < k := by
    unfold S
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
    have hbound : I.card ≤ n := by simpa using Finset.card_le_univ I
    omega
  have hsum0 := hg S (fun _ => false) hScard
  have hfilt_eq :
      Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = false) =
      Finset.univ.filter (fun x : Cube n => ∀ j : Fin n, j ∉ I → x j = false) := by
    ext x
    simp [S]
  rw [hfilt_eq] at hsum0
  have hmod : (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j : Fin n, j ∉ I → x j = false), g x) % 2 = 0 := by
    rw [hsum0]; norm_num
  have hsum_mod :
      (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j : Fin n, j ∉ I → x j = false), g x) % 2 =
      ((Finset.univ.filter (fun x : Cube n => (∀ j : Fin n, j ∉ I → x j = false) ∧ x ∈ oddSupport g)).card : ℤ) % 2 := by
    rw [Finset.sum_int_mod]
    have h1 :
        (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j : Fin n, j ∉ I → x j = false), g x % 2) % 2 =
        (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j : Fin n, j ∉ I → x j = false),
          if x ∈ oddSupport g then (1 : ℤ) else 0) % 2 := by
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mem_oddSupport]
      have : g x % 2 = 0 ∨ g x % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [h1]
    have h2 :
        (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j : Fin n, j ∉ I → x j = false),
          if x ∈ oddSupport g then (1 : ℤ) else 0) =
        ((Finset.univ.filter (fun x : Cube n => (∀ j : Fin n, j ∉ I → x j = false) ∧ x ∈ oddSupport g)).card : ℤ) := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.filter_filter]



    rw [h2]
  rw [hmod] at hsum_mod
  have hcard_even : (Finset.univ.filter (fun x : Cube n => (∀ j : Fin n, j ∉ I → x j = false) ∧ x ∈ oddSupport g)).card % 2 = 0 := by
    omega
  exact Nat.even_iff.mpr hcard_even

lemma oddSupport_card_even {n k : ℕ} {g : Cube n → ℤ} (hg : IsTrade k g) (hk : 0 < k) :
    Even (oddSupport g).card := by
  have h0 := hg ∅ (fun _ => false) hk
  have hfilt : Finset.univ.filter (fun x : Cube n => ∀ i ∈ (∅ : Finset (Fin n)), x i = false) = Finset.univ := by
    ext x; simp
  rw [hfilt] at h0
  have hmod : (∑ x : Cube n, g x) % 2 = 0 := by rw [h0]; norm_num
  have hsum_mod : (∑ x : Cube n, g x) % 2 = ((oddSupport g).card : ℤ) % 2 := by
    rw [Finset.sum_int_mod]
    have h1 : (∑ x : Cube n, g x % 2) % 2 = (∑ x : Cube n, if x ∈ oddSupport g then (1 : ℤ) else 0) % 2 := by
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mem_oddSupport]
      have : g x % 2 = 0 ∨ g x % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [h1, ← Finset.sum_filter]
    simp [oddSupport]
  rw [hmod] at hsum_mod
  exact Nat.even_iff.mpr (by omega)

end ReedMuller

section Lemma5_TypeAPeriods

lemma exists_two_witnesses_in_diff {n : ℕ} (U V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hdim : Module.finrank (ZMod 2) ↥(U ⊓ V) + 2 ≤ Module.finrank (ZMod 2) U) :
    ∃ x y : Fin n → ZMod 2, x ∈ U ∧ y ∈ U ∧ x ∉ V ∧ y ∉ V ∧ x + y ∉ V := by
  classical
  have hlt1 : (U ⊓ V : Submodule (ZMod 2) (Fin n → ZMod 2)) < U := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    rw [heq] at hdim
    omega
  have hex_x : ∃ x ∈ U, x ∉ V := by
    by_contra hnone
    push_neg at hnone
    apply hlt1.ne
    exact le_antisymm inf_le_left (fun x hx => ⟨hx, hnone x hx⟩)
  obtain ⟨x, hxU, hxV⟩ := hex_x
  let V' : Submodule (ZMod 2) (Fin n → ZMod 2) := V ⊔ Submodule.span (ZMod 2) {x}
  have hdimV' : Module.finrank (ZMod 2) ↥(U ⊓ V') ≤ Module.finrank (ZMod 2) ↥(U ⊓ V) + 1 := by
    have heq_sub : U ⊓ V' = (U ⊓ V) ⊔ Submodule.span (ZMod 2) {x} := by
      apply le_antisymm
      · rintro z ⟨hzU, hzV'⟩
        change z ∈ V ⊔ Submodule.span (ZMod 2) {x} at hzV'
        rw [Submodule.mem_sup] at hzV' ⊢
        rcases hzV' with ⟨v, hv, s, hs, rfl⟩
        rw [Submodule.mem_span_singleton] at hs
        rcases hs with ⟨c, rfl⟩
        refine ⟨v, ⟨?_, hv⟩, c • x, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, rfl⟩
        have hcx : c • x ∈ U := U.smul_mem c hxU
        have := U.sub_mem hzU hcx
        simpa using this
      · refine sup_le ?_ ?_
        · exact le_inf inf_le_left (inf_le_right.trans le_sup_left)
        · exact le_inf (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxU)) le_sup_right
    rw [heq_sub]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ V) (Submodule.span (ZMod 2) {x})
    have hsp : Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) {x}) ≤ 1 := finrank_span_le_card ({x} : Set (Fin n → ZMod 2))
    omega
  have hlt2 : (U ⊓ V' : Submodule (ZMod 2) (Fin n → ZMod 2)) < U := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    rw [heq] at hdimV'
    omega
  have hex_y : ∃ y ∈ U, y ∉ V' := by
    by_contra hnone
    push_neg at hnone
    apply hlt2.ne
    exact le_antisymm inf_le_left (fun y hy => ⟨hy, hnone y hy⟩)
  obtain ⟨y, hyU, hyV'⟩ := hex_y
  have hyV : y ∉ V := fun h => hyV' (Submodule.mem_sup_left h)
  have hxyV : x + y ∉ V := by
    intro hsum
    apply hyV'
    rw [Submodule.mem_sup]
    refine ⟨x + y, hsum, x, Submodule.mem_span_singleton_self x, ?_⟩
    have := zmod2_add_self x
    calc (x + y) + x = (x + x) + y := by abel
      _ = y := by rw [this, zero_add]
  exact ⟨x, y, hxU, hyU, hxV, hyV, hxyV⟩

theorem typeA_period_group {n k μ : ℕ} {A B : Finset (Cube n)}
    (hA : IsAffinePlane n k A) (hB : IsAffinePlane n k B)
    (hne : (A ∩ B).Nonempty) (hcard : (A ∩ B).card = 2 ^ (k - μ))
    (hμ : 2 ≤ μ) (hμk : μ ≤ k) :
    ∃ H : Submodule (ZMod 2) (Fin n → ZMod 2),
      Module.finrank (ZMod 2) H = k - μ ∧
      (∀ u : Cube n, (∀ x : Cube n, x ∈ symmDiff A B ↔ flip u x ∈ symmDiff A B) ↔ toZMod u ∈ H) := by
  classical
  rcases hA with ⟨x₁, U, hdU, hmemA⟩
  rcases hB with ⟨x₂, V, hdV, hmemB⟩
  change Module.finrank (ZMod 2) U = k at hdU
  change Module.finrank (ZMod 2) V = k at hdV
  obtain ⟨x₀, hx₀⟩ := hne
  rw [Finset.mem_inter, hmemA, hmemB] at hx₀
  have hmemA₀ : ∀ x : Cube n, x ∈ A ↔ toZMod x - toZMod x₀ ∈ U := by
    intro x; rw [hmemA]
    have heq : toZMod x - toZMod x₁ = (toZMod x - toZMod x₀) + (toZMod x₀ - toZMod x₁) := by abel
    rw [heq]; exact ⟨fun h => by simpa using U.sub_mem h hx₀.1, fun h => U.add_mem h hx₀.1⟩
  have hmemB₀ : ∀ x : Cube n, x ∈ B ↔ toZMod x - toZMod x₀ ∈ V := by
    intro x; rw [hmemB]
    have heq : toZMod x - toZMod x₂ = (toZMod x - toZMod x₀) + (toZMod x₀ - toZMod x₂) := by abel
    rw [heq]; exact ⟨fun h => by simpa using V.sub_mem h hx₀.2, fun h => V.add_mem h hx₀.2⟩
  have hAB_plane : IsAffinePlane n (Module.finrank (ZMod 2) ↥(U ⊓ V)) (A ∩ B) := by
    refine ⟨x₀, U ⊓ V, rfl, fun x => ?_⟩
    rw [Finset.mem_inter, hmemA₀, hmemB₀, Submodule.mem_inf]
  have hdim_inter : Module.finrank (ZMod 2) ↥(U ⊓ V) = k - μ := by
    have hc := affine_plane_card hAB_plane
    rw [hcard] at hc
    exact Nat.pow_right_injective (by norm_num) hc.symm
  refine ⟨U ⊓ V, hdim_inter, ?_⟩
  have hwit : ∃ x y : Fin n → ZMod 2, x ∈ U ∧ y ∈ U ∧ x ∉ V ∧ y ∉ V ∧ x + y ∉ V :=
    exists_two_witnesses_in_diff U V (by rw [hdU, hdim_inter]; omega)
  obtain ⟨x, y, hxU, hyU, hxV, hyV, hxyV⟩ := hwit
  intro u
  have hper_iff :
      (∀ z : Cube n, z ∈ symmDiff A B ↔ flip u z ∈ symmDiff A B) ↔
      GapsStructure.IsPeriod (GapsStructure.SymDiff U.toAddSubgroup V.toAddSubgroup) (toZMod u) := by
    constructor
    · intro hp v
      let z := ofZMod (v + toZMod x₀)
      have hz_eq : toZMod z - toZMod x₀ = v := by
        change toZMod (ofZMod (v + toZMod x₀)) - toZMod x₀ = v
        rw [show toZMod (ofZMod (v + toZMod x₀)) = v + toZMod x₀ from (cubeZModEquiv n).right_inv _, add_sub_cancel_right]
      have hfz_eq : toZMod (flip u z) - toZMod x₀ = v + toZMod u := by
        rw [toZMod_flip]; calc (toZMod z + toZMod u) - toZMod x₀ = (toZMod z - toZMod x₀) + toZMod u := by abel
          _ = v + toZMod u := by rw [hz_eq]
      have h1 : z ∈ symmDiff A B ↔ GapsStructure.SymDiff U.toAddSubgroup V.toAddSubgroup v := by
        simp only [Finset.mem_symmDiff, hmemA₀, hmemB₀, hz_eq, GapsStructure.SymDiff]
        rfl
      have h2 : flip u z ∈ symmDiff A B ↔ GapsStructure.SymDiff U.toAddSubgroup V.toAddSubgroup (v + toZMod u) := by
        simp only [Finset.mem_symmDiff, hmemA₀, hmemB₀, hfz_eq, GapsStructure.SymDiff]
        rfl
      exact h1.symm.trans ((hp z).trans h2)
    · intro hp z
      have h1 : z ∈ symmDiff A B ↔ GapsStructure.SymDiff U.toAddSubgroup V.toAddSubgroup (toZMod z - toZMod x₀) := by
        simp only [Finset.mem_symmDiff, hmemA₀, hmemB₀, GapsStructure.SymDiff]
        rfl
      have h2 : flip u z ∈ symmDiff A B ↔
          GapsStructure.SymDiff U.toAddSubgroup V.toAddSubgroup ((toZMod z - toZMod x₀) + toZMod u) := by
        simp only [Finset.mem_symmDiff, hmemA₀, hmemB₀, GapsStructure.SymDiff, toZMod_flip]
        have heq : (toZMod z + toZMod u) - toZMod x₀ = (toZMod z - toZMod x₀) + toZMod u := by abel
        rw [heq]
        rfl
      exact h1.trans ((hp (toZMod z - toZMod x₀)).trans h2.symm)
  rw [hper_iff]
  constructor
  · intro hp
    have hres := GapsStructure.no_extra_period U.toAddSubgroup V.toAddSubgroup (toZMod u) x y
      hxU hyU hxV hyV hxyV zmod2_add_self hp
    exact Submodule.mem_inf.mpr hres
  · intro hu
    rw [Submodule.mem_inf] at hu
    exact GapsStructure.common_direction_period U.toAddSubgroup V.toAddSubgroup hu.1 hu.2

end Lemma5_TypeAPeriods

section WalshDegreeAndLemma7

def WalshDegLe {m : ℕ} (r : ℕ) (F : Cube m → ℤ) : Prop :=
  ∀ I : Finset (Fin m), r < I.card → (∑ x : Cube m, F x * chi I x) = 0

lemma walsh_expansion {m : ℕ} (F : Cube m → ℤ) (x : Cube m) :
    (2 : ℤ) ^ m * F x = ∑ I : Finset (Fin m), (∑ z : Cube m, F z * chi I z) * chi I x := by
  have h1 : (2 : ℤ) ^ m * F x = ∑ z : Cube m, F z * (∑ I : Finset (Fin m), chi I z * chi I x) := by
    have hinner : ∀ z : Cube m, (∑ I : Finset (Fin m), chi I z * chi I x) =
        if z = x then (2 : ℤ) ^ m else 0 := fun z => chi_dual_ortho z x
    simp_rw [hinner]
    simp [mul_comm]
  rw [h1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => by ring

lemma walsh_deg_le_expansion {m r : ℕ} {F : Cube m → ℤ} (hF : WalshDegLe r F) (x : Cube m) :
    (2 : ℤ) ^ m * F x =
    ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ r),
      (∑ z : Cube m, F z * chi I z) * chi I x := by
  rw [walsh_expansion]
  symm
  apply Finset.sum_filter_of_ne
  intro I _ hne
  by_contra hnot
  push_neg at hnot
  apply hne
  rw [hF I hnot, zero_mul]

lemma walsh_deg_support_card_ge {m r : ℕ} {F : Cube m → ℤ}
    (hF : WalshDegLe r F) (hne : ∃ x, F x ≠ 0) (hrm : r ≤ m) :
    2 ^ (m - r) ≤ (support F).card := by
  classical
  let coeff (I : Finset (Fin m)) : ℤ := ∑ z : Cube m, F z * chi I z
  have hex_nz : ∃ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ r), coeff I ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    obtain ⟨x₀, hx₀⟩ := hne
    have hexp := walsh_deg_le_expansion hF x₀
    have hz : (2 : ℤ) ^ m * F x₀ = 0 := by
      rw [hexp]
      apply Finset.sum_eq_zero
      intro I hI
      exact mul_eq_zero_of_left (hnone I hI) _
    have hpow : (2 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    exact hx₀ (mul_eq_zero.mp hz |>.resolve_left hpow)
  obtain ⟨I₀, hI₀_mem, hI₀_max⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ r ∧ coeff I ≠ 0))
    Finset.card
    (by
      obtain ⟨I, hI, hnz⟩ := hex_nz
      exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hI).2, hnz⟩⟩)
  rw [Finset.mem_filter] at hI₀_mem
  have hI₀_card : I₀.card ≤ r := hI₀_mem.2.1
  have hI₀_nz : coeff I₀ ≠ 0 := hI₀_mem.2.2
  let eO := ((Finset.univ \ I₀).orderIsoOfFin rfl).toEquiv
  let restrictOut (x : Cube m) : Cube (Finset.univ \ I₀).card :=
    fun idx => x (eO idx).1
  have hfiber_nz : ∀ y : Cube (Finset.univ \ I₀).card,
      ∃ x ∈ support F, restrictOut x = y := by
    intro y
    by_contra hnone
    push_neg at hnone
    let fib := Finset.univ.filter (fun x : Cube m => restrictOut x = y)
    have hsum0 : (∑ x ∈ fib, F x * chi I₀ x) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hFx0 : F x = 0 := by
        by_contra hFx
        exact hnone x (mem_support.mpr hFx) (Finset.mem_filter.mp hx).2
      simp [hFx0]

    have hsum_nz : (2 : ℤ) ^ m * ∑ x ∈ fib, F x * chi I₀ x = (2 : ℤ) ^ I₀.card * coeff I₀ := by
      rw [Finset.mul_sum]
      have hexp : ∀ x ∈ fib, (2 : ℤ) ^ m * (F x * chi I₀ x) =
          ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin m) => J.card ≤ r), coeff J * (chi J x * chi I₀ x) := by
        intro x _
        calc (2 : ℤ) ^ m * (F x * chi I₀ x)
            = ((2 : ℤ) ^ m * F x) * chi I₀ x := by ring
          _ = (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin m) => J.card ≤ r), coeff J * chi J x) * chi I₀ x := by
              rw [walsh_deg_le_expansion hF x]
          _ = ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin m) => J.card ≤ r), coeff J * (chi J x * chi I₀ x) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun J _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      rw [Finset.sum_eq_single I₀]
      · rw [← Finset.mul_sum]
        have hsq : ∀ x ∈ fib, chi I₀ x * chi I₀ x = 1 := fun x _ => chi_sq I₀ x
        rw [Finset.sum_congr rfl hsq, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hfib_card : fib.card = 2 ^ I₀.card := by
          let eI := (I₀.orderIsoOfFin rfl).toEquiv
          have hbij : fib.card = Fintype.card (Cube I₀.card) := by
            refine Finset.card_bij (fun x _ => fun idx => x (eI idx).1) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro x₁ hx₁ x₂ hx₂ heq
              funext i
              by_cases hi : i ∈ I₀
              · have := congrFun heq (eI.symm ⟨i, hi⟩)
                simpa [eI.apply_symm_apply] using this
              · have hiO : i ∈ Finset.univ \ I₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
                have h1 := congrFun (Finset.mem_filter.mp hx₁).2 (eO.symm ⟨i, hiO⟩)
                have h2 := congrFun (Finset.mem_filter.mp hx₂).2 (eO.symm ⟨i, hiO⟩)
                simp only [restrictOut, eO.apply_symm_apply] at h1 h2
                exact h1.trans h2.symm
            · intro z _
              let x : Cube m := fun i =>
                if hi : i ∈ I₀ then z (eI.symm ⟨i, hi⟩)
                else y (eO.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)
              refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · funext idx
                have hnot : (eO idx).1 ∉ I₀ := (Finset.mem_sdiff.mp (eO idx).2).2
                simp only [restrictOut, x, dif_neg hnot, eO.symm_apply_apply]
              · funext idx
                simp [x, (eI idx).2, eI.symm_apply_apply]
          rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [hfib_card]
        push_cast; ring
      · intro J hJ hJne
        by_cases hcJ : coeff J = 0
        · simp only [hcJ, zero_mul, Finset.sum_const_zero]
        · have hJ_mem : J ∈ Finset.univ.filter (fun K : Finset (Fin m) => K.card ≤ r ∧ coeff K ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hJ).2, hcJ⟩
          have hJcard : J.card ≤ I₀.card := hI₀_max J hJ_mem
          have hdiff_ne : (I₀ \ J).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
            exact hJne (Finset.eq_of_subset_of_card_le hempty hJcard).symm
          obtain ⟨i, hi⟩ := hdiff_ne
          rw [Finset.mem_sdiff] at hi
          let u : Cube m := fun j => decide (j = i)
          have hfib_flip : ∀ x, x ∈ fib ↔ flip u x ∈ fib := by
            intro x
            simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, restrictOut]
            constructor <;> intro hx <;> funext idx
            · have hnot : (eO idx).1 ∉ I₀ := (Finset.mem_sdiff.mp (eO idx).2).2
              have hne_i : (eO idx).1 ≠ i := fun h => hnot (h ▸ hi.1)
              simpa only [u, flip, hne_i, decide_false, Bool.xor_false] using congrFun hx idx
            · have hnot : (eO idx).1 ∉ I₀ := (Finset.mem_sdiff.mp (eO idx).2).2
              have hne_i : (eO idx).1 ≠ i := fun h => hnot (h ▸ hi.1)
              simpa only [u, flip, hne_i, decide_false, Bool.xor_false] using congrFun hx idx
          have hsum_flip : (∑ x ∈ fib, chi J x * chi I₀ x) = ∑ x ∈ fib, chi J (flip u x) * chi I₀ (flip u x) := by
            refine Finset.sum_bij (fun x _ => flip u x) ?_ ?_ ?_ ?_
            · intro x hx; exact (hfib_flip x).mp hx
            · intro x₁ _ x₂ _ heq; have := congrArg (flip u) heq; simpa [flip_flip] using this
            · intro y hy; exact ⟨flip u y, (hfib_flip y).mp hy, flip_flip u y⟩
            · intro x _; simp only [flip_flip]
          have hsum_neg : (∑ x ∈ fib, chi J (flip u x) * chi I₀ (flip u x)) =
              - ∑ x ∈ fib, chi J x * chi I₀ x := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [chi_flip_single i J x, chi_flip_single i I₀ x, if_neg hi.2, if_pos hi.1]
            ring
          have hzero_chi : (∑ x ∈ fib, chi J x * chi I₀ x) = 0 := by omega
          rw [← Finset.mul_sum, hzero_chi, mul_zero]
      · intro h; exfalso; apply h; simp [hI₀_card]
    rw [hsum0, mul_zero] at hsum_nz
    have hpow : (2 : ℤ) ^ I₀.card ≠ 0 := pow_ne_zero _ (by norm_num)
    exact hI₀_nz (mul_eq_zero.mp hsum_nz.symm |>.resolve_left hpow)
  have himg : (support F).image restrictOut = Finset.univ := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact hfiber_nz y
  calc 2 ^ (m - r) ≤ 2 ^ (m - I₀.card) := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left hI₀_card m)
    _ = 2 ^ (Finset.univ \ I₀).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₀), Finset.card_univ, Fintype.card_fin]
    _ = Fintype.card (Cube (Finset.univ \ I₀).card) := by
        simp [Fintype.card_fun, Fintype.card_bool]
    _ = ((support F).image restrictOut).card := by rw [himg, Finset.card_univ]
    _ ≤ (support F).card := Finset.card_image_le

lemma walsh_deg_mul_le {m r₁ r₂ : ℕ} {F₁ F₂ : Cube m → ℤ}
    (h₁ : WalshDegLe r₁ F₁) (h₂ : WalshDegLe r₂ F₂) :
    WalshDegLe (r₁ + r₂) (fun x => F₁ x * F₂ x) := by
  intro K hK
  have hpow : (2 : ℤ) ^ m * (2 : ℤ) ^ m ≠ 0 := by positivity
  suffices h : (2 : ℤ) ^ m * (2 : ℤ) ^ m * (∑ x : Cube m, (F₁ x * F₂ x) * chi K x) = 0 by
    exact mul_eq_zero.mp h |>.resolve_left hpow
  rw [Finset.mul_sum]
  have hterm : ∀ x : Cube m,
      (2 : ℤ) ^ m * (2 : ℤ) ^ m * ((F₁ x * F₂ x) * chi K x) =
      ∑ I₁ ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ r₁),
        ∑ I₂ ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ r₂),
          (∑ z, F₁ z * chi I₁ z) * (∑ z, F₂ z * chi I₂ z) * (chi (symmDiff I₁ I₂) x * chi K x) := by
    intro x
    calc (2 : ℤ) ^ m * (2 : ℤ) ^ m * ((F₁ x * F₂ x) * chi K x)
        = (((2 : ℤ) ^ m * F₁ x) * ((2 : ℤ) ^ m * F₂ x)) * chi K x := by ring
      _ = (∑ I₁ ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ r₁), (∑ z, F₁ z * chi I₁ z) * chi I₁ x) *
          (∑ I₂ ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ r₂), (∑ z, F₂ z * chi I₂ z) * chi I₂ x) *
          chi K x := by rw [walsh_deg_le_expansion h₁ x, walsh_deg_le_expansion h₂ x]
      _ = _ := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun I₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun I₂ _ => ?_

          rw [← chi_mul_chi I₁ I₂ x]
          ring
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro I₁ hI₁
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro I₂ hI₂
  rw [← Finset.mul_sum, chi_ortho]
  have hcard1 : I₁.card ≤ r₁ := (Finset.mem_filter.mp hI₁).2
  have hcard2 : I₂.card ≤ r₂ := (Finset.mem_filter.mp hI₂).2
  have hne : symmDiff I₁ I₂ ≠ K := by
    intro heq
    have hle : (symmDiff I₁ I₂).card ≤ I₁.card + I₂.card := by
      have := symmDiff_card_eq I₁ I₂
      omega



    rw [heq] at hle
    omega
  rw [if_neg hne, mul_zero]

lemma walsh_deg_sub {m r : ℕ} {F₁ F₂ : Cube m → ℤ}
    (h₁ : WalshDegLe r F₁) (h₂ : WalshDegLe r F₂) :
    WalshDegLe r (fun x => F₁ x - F₂ x) := by
  intro K hK
  simp_rw [sub_mul, Finset.sum_sub_distrib, h₁ K hK, h₂ K hK, sub_self]

lemma walsh_deg_const {m r : ℕ} (c : ℤ) : WalshDegLe r (fun _ : Cube m => c) := by
  intro K hK
  have hne : K ≠ ∅ := fun e => by subst K; simp at hK
  rw [← Finset.mul_sum, sum_chi_eq, if_neg hne, mul_zero]

lemma walsh_deg_cubic_le {m : ℕ} {P : Cube m → ℤ} (hP : WalshDegLe 2 P) :
    WalshDegLe 6 (fun x => P x * (P x - 1) * (P x + 1)) := by
  have h1 : WalshDegLe 2 (fun x => P x - 1) := walsh_deg_sub hP (walsh_deg_const 1)
  have h2 : WalshDegLe 2 (fun x => P x + 1) := by
    simpa [sub_neg_eq_add] using (walsh_deg_sub hP (walsh_deg_const (-1)))


  have h12 : WalshDegLe 4 (fun x => P x * (P x - 1)) := walsh_deg_mul_le hP h1
  exact walsh_deg_mul_le h12 h2

theorem deg_le_two_sum_sq_dvd {m : ℕ} (hm : 3 ≤ m) {P : Cube m → ℤ} (hP : WalshDegLe 2 P) :
    (2 : ℤ) ^ (m - 3) ∣ ∑ x : Cube m, P x * P x := by
  classical
  let coeff (I : Finset (Fin m)) : ℤ := ∑ x : Cube m, P x * chi I x
  let e_zero : Cube m := fun _ => false
  let e_single (i : Fin m) : Cube m := fun k => decide (k = i)
  let e_pair (i j : Fin m) : Cube m := fun k => decide (k = i ∨ k = j)
  have hdiv2 : ∀ i j : Fin m, i ≠ j →
      coeff ({i, j} : Finset (Fin m)) =
      (2 : ℤ) ^ (m - 2) * (P e_zero - P (e_single i) - P (e_single j) + P (e_pair i j)) := by
    intro i j hij
    have h0 := walsh_deg_le_expansion hP e_zero
    have hi := walsh_deg_le_expansion hP (e_single i)
    have hj := walsh_deg_le_expansion hP (e_single j)
    have hij_exp := walsh_deg_le_expansion hP (e_pair i j)
    have hcomb : (2 : ℤ) ^ m * (P e_zero - P (e_single i) - P (e_single j) + P (e_pair i j)) =
        ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2),
          coeff I * (chi I e_zero - chi I (e_single i) - chi I (e_single j) + chi I (e_pair i j)) := by
      have hlhs : (2 : ℤ) ^ m * (P e_zero - P (e_single i) - P (e_single j) + P (e_pair i j)) =
          (2 : ℤ) ^ m * P e_zero - (2 : ℤ) ^ m * P (e_single i) - (2 : ℤ) ^ m * P (e_single j) +
          (2 : ℤ) ^ m * P (e_pair i j) := by ring
      rw [hlhs, h0, hi, hj, hij_exp]
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => by ring
    have hterm : ∀ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2),
        coeff I * (chi I e_zero - chi I (e_single i) - chi I (e_single j) + chi I (e_pair i j)) =
        if I = ({i, j} : Finset (Fin m)) then 4 * coeff ({i, j} : Finset (Fin m)) else 0 := by
      intro I hI
      have hcard : I.card ≤ 2 := (Finset.mem_filter.mp hI).2
      by_cases hIeq : I = {i, j}
      · subst I
        rw [if_pos rfl]
        have hc0 : chi ({i, j} : Finset (Fin m)) e_zero = 1 := by
          unfold chi; apply Finset.prod_eq_one; intro k _; simp [e_zero, bitSign]
        have hci : chi ({i, j} : Finset (Fin m)) (e_single i) = -1 := by
          unfold chi; rw [Finset.prod_pair hij]; simp [e_single, bitSign, hij, hij.symm]
        have hcj : chi ({i, j} : Finset (Fin m)) (e_single j) = -1 := by
          unfold chi; rw [Finset.prod_pair hij]; simp [e_single, bitSign, hij, hij.symm]
        have hcij : chi ({i, j} : Finset (Fin m)) (e_pair i j) = 1 := by
          unfold chi; rw [Finset.prod_pair hij]; simp [e_pair, bitSign]
        rw [hc0, hci, hcj, hcij]; ring
      · rw [if_neg hIeq]
        have hnot : i ∉ I ∨ j ∉ I := by
          by_contra hboth; push_neg at hboth
          have hsub : ({i, j} : Finset (Fin m)) ⊆ I := by
            intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> tauto
          exact hIeq (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij]; exact hcard)).symm
        rcases hnot with hi_not | hj_not
        · have h1 : chi I e_zero = chi I (e_single i) := by
            unfold chi; refine Finset.prod_congr rfl fun k hk => ?_
            have hki : k ≠ i := fun h => hi_not (h ▸ hk)
            simp [e_zero, e_single, hki]
          have h2 : chi I (e_single j) = chi I (e_pair i j) := by
            unfold chi; refine Finset.prod_congr rfl fun k hk => ?_
            have hki : k ≠ i := fun h => hi_not (h ▸ hk)
            simp [e_single, e_pair, hki]
          rw [h1, h2]; ring
        · have h1 : chi I e_zero = chi I (e_single j) := by
            unfold chi; refine Finset.prod_congr rfl fun k hk => ?_
            have hkj : k ≠ j := fun h => hj_not (h ▸ hk)
            simp [e_zero, e_single, hkj]
          have h2 : chi I (e_single i) = chi I (e_pair i j) := by
            unfold chi; refine Finset.prod_congr rfl fun k hk => ?_
            have hkj : k ≠ j := fun h => hj_not (h ▸ hk)
            simp [e_single, e_pair, hkj]
          rw [h1, h2]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcomb
    have hmem : ({i, j} : Finset (Fin m)) ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2) := by
      simp [Finset.card_pair hij]
    rw [if_pos hmem] at hcomb
    have hm2 : (2 : ℤ) ^ m = 4 * (2 : ℤ) ^ (m - 2) := by
      have : m = (m - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      norm_num; ring
    rw [hm2] at hcomb
    linarith
  have hdvd2 : ∀ I : Finset (Fin m), I.card = 2 → (2 : ℤ) ^ (m - 2) ∣ coeff I := by
    intro I hI
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hI
    exact ⟨P e_zero - P (e_single i) - P (e_single j) + P (e_pair i j), hdiv2 i j hij⟩
  have hdvd1 : ∀ i : Fin m, (2 : ℤ) ^ (m - 2) ∣ coeff ({i} : Finset (Fin m)) := by
    intro i
    have h0 := walsh_deg_le_expansion hP e_zero
    have hi := walsh_deg_le_expansion hP (e_single i)
    have hcomb : (2 : ℤ) ^ m * (P e_zero - P (e_single i)) =
        ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2),
          coeff I * (chi I e_zero - chi I (e_single i)) := by
      have hlhs : (2 : ℤ) ^ m * (P e_zero - P (e_single i)) =
          (2 : ℤ) ^ m * P e_zero - (2 : ℤ) ^ m * P (e_single i) := by ring
      rw [hlhs, h0, hi, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => by ring
    have hterm : ∀ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2),
        coeff I * (chi I e_zero - chi I (e_single i)) =
        if i ∈ I then 2 * coeff I else 0 := by
      intro I _
      by_cases hiI : i ∈ I
      · rw [if_pos hiI]
        have hc0 : chi I e_zero = 1 := by
          unfold chi; apply Finset.prod_eq_one; intro k _; simp [e_zero, bitSign]
        have hci : chi I (e_single i) = -1 := by
          unfold chi
          rw [← Finset.mul_prod_erase I _ hiI]
          have hhead : bitSign (e_single i i) = -1 := by simp [e_single, bitSign]
          have htail : (∏ k ∈ I.erase i, bitSign (e_single i k)) = 1 := by
            apply Finset.prod_eq_one; intro k hk
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            simp [e_single, bitSign, hki]
          rw [hhead, htail, mul_one]
        rw [hc0, hci]; ring
      · rw [if_neg hiI]
        have h1 : chi I e_zero = chi I (e_single i) := by
          unfold chi; refine Finset.prod_congr rfl fun k hk => ?_
          have hki : k ≠ i := fun h => hiI (h ▸ hk)
          simp [e_zero, e_single, hki]
        rw [h1, sub_self, mul_zero]
    rw [Finset.sum_congr rfl hterm] at hcomb
    have hsplit :
        (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2),
          if i ∈ I then 2 * coeff I else 0) =
        2 * coeff ({i} : Finset (Fin m)) +
        2 * ∑ I ∈ (Finset.univ.filter (fun I : Finset (Fin m) => I.card = 2 ∧ i ∈ I)), coeff I := by
      rw [← Finset.sum_filter, Finset.filter_filter]
      have hpart :
          Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2 ∧ i ∈ I) =
          insert ({i} : Finset (Fin m)) (Finset.univ.filter (fun I : Finset (Fin m) => I.card = 2 ∧ i ∈ I)) := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hcard, hiI⟩
          rcases Nat.le_iff_lt_or_eq.mp hcard with hlt2 | h2
          · left
            have hcard1 : I.card = 1 := by
              have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hiI⟩
              omega
            obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard1
            simp only [Finset.mem_singleton] at hiI
            subst hiI; rfl
          · right; exact ⟨h2, hiI⟩
        · rintro (rfl | ⟨h2, hiI⟩)
          · simp
          · exact ⟨by omega, hiI⟩
      have hnot_mem : ({i} : Finset (Fin m)) ∉ Finset.univ.filter (fun I : Finset (Fin m) => I.card = 2 ∧ i ∈ I) := by
        simp
      rw [hpart, Finset.sum_insert hnot_mem, ← Finset.mul_sum]
    rw [hsplit] at hcomb
    have hdvd_sum : (2 : ℤ) ^ (m - 2) ∣
        ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card = 2 ∧ i ∈ I), coeff I :=
      Finset.dvd_sum fun I hI => hdvd2 I (Finset.mem_filter.mp hI).2.1
    have hm2 : (2 : ℤ) ^ m = 2 * (2 * (2 : ℤ) ^ (m - 2)) := by
      have : m = (m - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      norm_num; ring
    rw [hm2] at hcomb
    obtain ⟨S2, hS2⟩ := hdvd_sum
    refine ⟨2 * (P e_zero - P (e_single i)) - S2, ?_⟩
    linarith
  have hdvd_all : ∀ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2),
      (2 : ℤ) ^ (m - 2) ∣ coeff I := by
    intro I hI
    have hcard : I.card ≤ 2 := (Finset.mem_filter.mp hI).2
    rcases Nat.le_iff_lt_or_eq.mp hcard with hlt2 | h2
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt2) with h0 | h1
      · have hI0 : I = ∅ := Finset.card_eq_zero.mp h0
        subst hI0
        have h0exp := walsh_deg_le_expansion hP e_zero
        have hchi0 : ∀ J : Finset (Fin m), chi J e_zero = 1 := fun J => by
          unfold chi; apply Finset.prod_eq_one; intro k _; simp [e_zero, bitSign]
        simp_rw [hchi0, mul_one] at h0exp
        have hsplit0 :
            Finset.univ.filter (fun J : Finset (Fin m) => J.card ≤ 2) =
            insert ∅ (Finset.univ.filter (fun J : Finset (Fin m) => 1 ≤ J.card ∧ J.card ≤ 2)) := by
          ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          rw [← Finset.card_eq_zero]; omega
        rw [hsplit0, Finset.sum_insert (by simp)] at h0exp
        have hdvd_rest : (2 : ℤ) ^ (m - 2) ∣
            ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin m) => 1 ≤ J.card ∧ J.card ≤ 2), coeff J := by
          apply Finset.dvd_sum
          intro J hJ
          have hJc := (Finset.mem_filter.mp hJ).2
          rcases Nat.le_iff_lt_or_eq.mp hJc.2 with hlt | h2'
          · have h1' : J.card = 1 := by omega
            obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1'
            exact hdvd1 i
          · exact hdvd2 J h2'
        obtain ⟨R, hR⟩ := hdvd_rest
        have hm2 : (2 : ℤ) ^ m = 4 * (2 : ℤ) ^ (m - 2) := by
          have : m = (m - 2) + 2 := by omega
          conv_lhs => rw [this, pow_add]
          ring
        rw [hm2] at h0exp
        refine ⟨4 * P e_zero - R, ?_⟩
        linarith
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        exact hdvd1 i
    · exact hdvd2 I h2
  let C (I : Finset (Fin m)) : ℤ := coeff I / (2 : ℤ) ^ (m - 2)
  have hC_eq : ∀ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2),
      coeff I = (2 : ℤ) ^ (m - 2) * C I := by
    intro I hI
    exact (Int.mul_ediv_cancel' (hdvd_all I hI)).symm
  have hsum_C_even : (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2), C I) % 2 = 0 := by
    have h0exp := walsh_deg_le_expansion hP e_zero
    have hchi0 : ∀ J : Finset (Fin m), chi J e_zero = 1 := fun J => by
      unfold chi; apply Finset.prod_eq_one; intro k _; simp [e_zero, bitSign]
    simp_rw [hchi0, mul_one] at h0exp
    have hrhs : (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2), coeff I) =
        (2 : ℤ) ^ (m - 2) * ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2), C I := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun I hI => hC_eq I hI
    rw [hrhs] at h0exp
    have hm2 : (2 : ℤ) ^ m = 4 * (2 : ℤ) ^ (m - 2) := by
      have : m = (m - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    rw [hm2] at h0exp
    have hpow_ne : (2 : ℤ) ^ (m - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4 : ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2), C I = 4 * P e_zero := by
      have := mul_left_cancel₀ hpow_ne (by linarith : (2 : ℤ) ^ (m - 2) * (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2), C I) = (2 : ℤ) ^ (m - 2) * (4 * P e_zero))
      exact this
    omega
  have hT_even : (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2), C I * C I) % 2 = 0 := by
    rw [sum_square_residue, hsum_C_even]
  -- Parseval: 2^(2m) * ∑ x, (P x)^2 = 2^m * ∑_{|I| ≤ 2} (coeff I)^2 = 2^m * 2^(2m-4) * T
  have hparseval : (2 : ℤ) ^ m * (∑ x : Cube m, P x * P x) =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2), coeff I * coeff I := by
    rw [Finset.mul_sum]
    have hx (x : Cube m) : (2 : ℤ) ^ m * (P x * P x) =
        ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2),
          coeff I * (P x * chi I x) := by
      rw [← mul_assoc, walsh_deg_le_expansion hP, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => ?_
      change coeff I * chi I x * P x = _
      ring
    rw [Finset.sum_congr rfl (fun x _ => hx x), Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.mul_sum]



























  have hsum_coeff_sq :
      (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2), coeff I * coeff I) =
      (2 : ℤ) ^ (m - 2) * (2 : ℤ) ^ (m - 2) *
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2), C I * C I := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [hC_eq I hI]; ring
  rw [hsum_coeff_sq] at hparseval
  let T := ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 2), C I * C I
  have hT_half : ∃ k' : ℤ, T = 2 * k' := ⟨T / 2, by omega⟩
  obtain ⟨k', hk'⟩ := hT_half
  have hm_split : (2 : ℤ) ^ (m - 2) * (2 : ℤ) ^ (m - 2) * 2 = (2 : ℤ) ^ m * (2 : ℤ) ^ (m - 3) := by
    have h1 : (m - 2) + (m - 2) + 1 = m + (m - 3) := by omega
    calc (2 : ℤ) ^ (m - 2) * (2 : ℤ) ^ (m - 2) * 2
        = (2 : ℤ) ^ ((m - 2) + (m - 2) + 1) := by rw [pow_add, pow_add, pow_one]
      _ = (2 : ℤ) ^ (m + (m - 3)) := by rw [h1]
      _ = (2 : ℤ) ^ m * (2 : ℤ) ^ (m - 3) := by rw [pow_add]
  have hfinal : (2 : ℤ) ^ m * (∑ x : Cube m, P x * P x) = (2 : ℤ) ^ m * ((2 : ℤ) ^ (m - 3) * k') := by
    rw [hparseval]
    change (2 : ℤ) ^ (m - 2) * (2 : ℤ) ^ (m - 2) * T = (2 : ℤ) ^ m * ((2 : ℤ) ^ (m - 3) * k')
    rw [hk']
    calc (2 : ℤ) ^ (m - 2) * (2 : ℤ) ^ (m - 2) * (2 * k')
        = ((2 : ℤ) ^ (m - 2) * (2 : ℤ) ^ (m - 2) * 2) * k' := by ring
      _ = (2 : ℤ) ^ m * ((2 : ℤ) ^ (m - 3) * k') := by rw [hm_split]; ring
  exact ⟨k', mul_left_cancel₀ (pow_ne_zero m (by norm_num)) hfinal⟩

end WalshDegreeAndLemma7

#print axioms typeA_period_group
#print axioms deg_le_two_sum_sq_dvd
#print axioms oddSupport_in_RM
#print axioms oddSupport_card_even
#print axioms exists_two_witnesses_in_diff
#print axioms walsh_expansion
#print axioms walsh_deg_le_expansion
#print axioms walsh_deg_support_card_ge
#print axioms walsh_deg_mul_le
#print axioms walsh_deg_sub
#print axioms walsh_deg_const
#print axioms walsh_deg_cubic_le
end GapsVerification
