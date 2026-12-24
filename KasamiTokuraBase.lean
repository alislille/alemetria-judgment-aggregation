module

public import KasamiTokuraDef

@[expose] public section

/-!
# Stage B Foundation: F₂-Algebraic Normal Form and Weight Lower Bound

This module formalizes the foundational layer of the Appendix of Blinkova (2026):
1. `anfCoeff F I`: the Algebraic Normal Form (Möbius) coefficient of `F : Cube n → ZMod 2`.
2. `anf_expansion`: exact expansion `F x = ∑ I, anfCoeff F I * ∏ i ∈ I, boolToZMod (x i)`.
3. `inRM_iff_anfDegLe`: `InRM m n W` is equivalent to `anfDegLe m (fun x => if x ∈ W then 1 else 0)`.
4. `anf_weight_lower_bound`: any nonzero `F : Cube n → ZMod 2` with `anfDegLe d F` (`d ≤ n`)
   has `2 ^ (n - d) ≤ (Finset.univ.filter (fun x => F x ≠ 0)).card`.
-/

namespace GapsVerification
open scoped BigOperators

section ANF

def anfCoeff {n : ℕ} (F : Cube n → ZMod 2) (I : Finset (Fin n)) : ZMod 2 :=
  ∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j : Fin n, j ∉ I → x j = false), F x

def anfDegLe {n : ℕ} (d : ℕ) (F : Cube n → ZMod 2) : Prop :=
  ∀ I : Finset (Fin n), d < I.card → anfCoeff F I = 0

lemma anf_monom_eval {n : ℕ} (I : Finset (Fin n)) (x : Cube n) :
    (∏ i ∈ I, boolToZMod (x i)) = if (∀ i ∈ I, x i = true) then (1 : ZMod 2) else 0 := by
  by_cases h : ∀ i ∈ I, x i = true
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i hi
    simp [boolToZMod, h i hi]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, hiI, hxi⟩ := h
    apply Finset.prod_eq_zero hiI
    have hxf : x i = false := by cases h' : x i <;> simp_all
    simp [boolToZMod, hxf]

lemma anf_expansion {n : ℕ} (F : Cube n → ZMod 2) (x : Cube n) :
    F x = ∑ I : Finset (Fin n), anfCoeff F I * ∏ i ∈ I, boolToZMod (x i) := by
  classical
  unfold anfCoeff
  have hswap : ∀ z : Cube n,
      (∑ I : Finset (Fin n),
        (if ∀ j : Fin n, j ∉ I → z j = false then F z else 0) * ∏ i ∈ I, boolToZMod (x i)) =
      if z = x then F z else 0 := by
    intro z
    let Sz : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => z j = true)
    let Sx : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => x j = true)
    have hpt : ∀ I : Finset (Fin n),
        (if ∀ j : Fin n, j ∉ I → z j = false then F z else 0) * ∏ i ∈ I, boolToZMod (x i) =
        if Sz ⊆ I ∧ I ⊆ Sx then F z else 0 := by
      intro I
      rw [anf_monom_eval]
      have h1 : (∀ j : Fin n, j ∉ I → z j = false) ↔ Sz ⊆ I := by
        simp only [Finset.subset_iff, Sz, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h j hj; by_contra hnot; have := h j hnot; simp_all
        · intro h j hj; by_contra hnot; have hjt : z j = true := by cases h' : z j <;> simp_all
          exact hj (h hjt)
      have h2 : (∀ i ∈ I, x i = true) ↔ I ⊆ Sx := by
        simp only [Finset.subset_iff, Sx, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ha : Sz ⊆ I <;> by_cases hb : I ⊆ Sx <;> simp [h1,h2,ha,hb]

    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hzx : z = x
    · subst hzx
      rw [if_pos rfl]
      have hsingle : Finset.univ.filter (fun I : Finset (Fin n) => Sz ⊆ I ∧ I ⊆ Sz) = {Sz} := by
        ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
      rw [hsingle, Finset.card_singleton]; simp
    · rw [if_neg hzx]
      by_cases hsub : Sz ⊆ Sx
      · have hne : Sz ≠ Sx := by
          intro heq; apply hzx; funext i
          have hmem : i ∈ Sz ↔ i ∈ Sx := by rw [heq]
          simp only [Sz, Sx, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          cases hz' : z i <;> cases hx' : x i <;> simp_all
        have hssub : (Sx \ Sz).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          exact hne (le_antisymm hsub hempty)
        have hcard : (Finset.univ.filter (fun I : Finset (Fin n) => Sz ⊆ I ∧ I ⊆ Sx)).card =
            (Sx \ Sz).powerset.card := by
          refine Finset.card_bij (fun I _ => I \ Sz) ?_ ?_ ?_
          · intro I hI
            rw [Finset.mem_filter] at hI
            rw [Finset.mem_powerset]
            exact Finset.sdiff_subset_sdiff hI.2.2 le_rfl
          · intro I₁ hI₁ I₂ hI₂ heq
            rw [Finset.mem_filter] at hI₁ hI₂
            rw [← Finset.sdiff_union_of_subset hI₁.2.1, ← Finset.sdiff_union_of_subset hI₂.2.1, heq]
          · intro K hK
            rw [Finset.mem_powerset] at hK
            refine ⟨K ∪ Sz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right,
              Finset.union_subset (hK.trans Finset.sdiff_subset) hsub⟩, ?_⟩
            ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨h1 | h1, h2⟩; exact h1; exact absurd h1 h2
            · intro hiK; exact ⟨Or.inl hiK, (Finset.mem_sdiff.mp (hK hiK)).2⟩
        rw [hcard, Finset.card_powerset]
        have hpos : 0 < (Sx \ Sz).card := Finset.card_pos.mpr hssub
        have heven : 2 ∣ 2 ^ (Sx \ Sz).card := dvd_pow_self 2 (by omega)
        obtain ⟨m, hm⟩ := heven
        rw [hm]; push_cast
        have h2z : (2 : ZMod 2) = 0 := by decide
        rw [h2z, zero_mul, zero_mul]
      · have hempty : Finset.univ.filter (fun I : Finset (Fin n) => Sz ⊆ I ∧ I ⊆ Sx) = ∅ := by
          ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro ⟨h1, h2⟩; exact hsub (h1.trans h2)
        rw [hempty, Finset.card_empty]; simp
  have hsum_all : (∑ I : Finset (Fin n),
      (∑ z ∈ Finset.univ.filter (fun z : Cube n => ∀ j : Fin n, j ∉ I → z j = false), F z) *
        ∏ i ∈ I, boolToZMod (x i)) =
      ∑ z : Cube n, ∑ I : Finset (Fin n),
        (if ∀ j : Fin n, j ∉ I → z j = false then F z else 0) * ∏ i ∈ I, boolToZMod (x i) := by
    have hlhs : (∑ I : Finset (Fin n),
        (∑ z ∈ Finset.univ.filter (fun z : Cube n => ∀ j : Fin n, j ∉ I → z j = false), F z) *
          ∏ i ∈ I, boolToZMod (x i)) =
        ∑ I : Finset (Fin n), ∑ z : Cube n,
          (if ∀ j : Fin n, j ∉ I → z j = false then F z else 0) * ∏ i ∈ I, boolToZMod (x i) := by
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.sum_filter, Finset.sum_mul]
    rw [hlhs, Finset.sum_comm]
  rw [hsum_all]
  simp_rw [hswap]
  simp

theorem inRM_iff_anfDegLe (m n : ℕ) (W : Finset (Cube n)) :
    InRM m n W ↔ anfDegLe m (fun x => if x ∈ W then (1 : ZMod 2) else 0) := by
  unfold InRM anfDegLe anfCoeff
  refine forall₂_congr fun I _ => ?_
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ j : Fin n, j ∉ I → x j = false),
      if x ∈ W then (1 : ZMod 2) else 0) =
      ((Finset.univ.filter (fun x : Cube n => (∀ j : Fin n, j ∉ I → x j = false) ∧ x ∈ W)).card : ZMod 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp [Finset.filter_filter]
  rw [hsum, ZMod.natCast_eq_zero_iff_even]

theorem anf_weight_lower_bound {n d : ℕ} {F : Cube n → ZMod 2}
    (hF : anfDegLe d F) (hne : ∃ x, F x ≠ 0) (hdn : d ≤ n) :
    2 ^ (n - d) ≤ (Finset.univ.filter (fun x : Cube n => F x ≠ 0)).card := by
  classical
  have hex_nz : ∃ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => I.card ≤ d), anfCoeff F I ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    obtain ⟨x₀, hx₀⟩ := hne
    apply hx₀
    rw [anf_expansion F x₀]
    apply Finset.sum_eq_zero
    intro I _
    by_cases hI : I.card ≤ d
    · rw [hnone I (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩), zero_mul]
    · rw [hF I (by omega), zero_mul]
  obtain ⟨I₀, hI₀_mem, hI₀_max⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun I : Finset (Fin n) => I.card ≤ d ∧ anfCoeff F I ≠ 0))
    Finset.card
    (by obtain ⟨I, hI, hnz⟩ := hex_nz
        exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hI).2, hnz⟩⟩)
  rw [Finset.mem_filter] at hI₀_mem
  have hI₀_card : I₀.card ≤ d := hI₀_mem.2.1
  have hI₀_nz : anfCoeff F I₀ ≠ 0 := hI₀_mem.2.2
  have hI₀_one : anfCoeff F I₀ = 1 := by
    have h01 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (anfCoeff F I₀)
    exact h01.resolve_left hI₀_nz
  let O := Finset.univ \ I₀
  let eO := (O.orderIsoOfFin rfl).toEquiv
  let restrictOut (x : Cube n) : Cube O.card := fun idx => x (eO idx).1
  have hfib_nz : ∀ y : Cube O.card, ∃ x : Cube n, F x ≠ 0 ∧ restrictOut x = y := by
    intro y
    by_contra hnone
    push_neg at hnone
    let fib := Finset.univ.filter (fun x : Cube n => restrictOut x = y)
    have hsum0 : ∑ x ∈ fib, F x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      by_contra hFx
      exact hnone x hFx (Finset.mem_filter.mp hx).2
    have hsum_eq1 : ∑ x ∈ fib, F x = 1 := by
      have hexp : ∀ x ∈ fib, F x = ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ d),
          anfCoeff F J * ∏ i ∈ J, boolToZMod (x i) := by
        intro x _
        rw [anf_expansion F x]
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro J _ hJ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hJ
        rw [hF J hJ, zero_mul]





      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      have hterm : ∀ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ d),
          (∑ x ∈ fib, anfCoeff F J * ∏ i ∈ J, boolToZMod (x i)) =
          if J = I₀ then 1 else 0 := by
        intro J hJ
        rw [← Finset.mul_sum]
        by_cases hJI : J = I₀
        · subst J
          rw [if_pos rfl, hI₀_one, one_mul]
          have hsingle : (fib.filter (fun x : Cube n => ∀ i ∈ I₀, x i = true)).card = 1 := by
            have hset : fib.filter (fun x : Cube n => ∀ i ∈ I₀, x i = true) =
                {fun i => if hi : i ∈ I₀ then true else y (eO.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, fib, restrictOut]
              constructor
              · rintro ⟨hxO, hxI⟩
                funext i
                by_cases hi : i ∈ I₀
                · simp [hi, hxI i hi]
                · have hiO : i ∈ O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
                  have := congrFun hxO (eO.symm ⟨i, hiO⟩)
                  simp only [eO.apply_symm_apply] at this
                  simp [hi, this]
              · intro hx_eq
                subst hx_eq
                refine ⟨?_, fun i hi => by simp [hi]⟩
                funext idx
                have hnot : (eO idx).1 ∉ I₀ := (Finset.mem_sdiff.mp (eO idx).2).2
                simp [hnot, eO.symm_apply_apply]
            rw [hset, Finset.card_singleton]
          have hprod_sum : ∑ x ∈ fib, (∏ i ∈ I₀, boolToZMod (x i)) =
              ((fib.filter (fun x : Cube n => ∀ i ∈ I₀, x i = true)).card : ZMod 2) := by
            simp_rw [anf_monom_eval, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hprod_sum, hsingle]; simp
        · rw [if_neg hJI]
          by_cases hcJ : anfCoeff F J = 0
          · rw [hcJ, zero_mul]
          · have hJ_mem : J ∈ Finset.univ.filter (fun K : Finset (Fin n) => K.card ≤ d ∧ anfCoeff F K ≠ 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hJ).2, hcJ⟩
            have hJcard : J.card ≤ I₀.card := hI₀_max J hJ_mem
            have hdiff_ne : (I₀ \ J).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
              exact hJI (Finset.eq_of_subset_of_card_le hempty hJcard).symm
            obtain ⟨i₀, hi₀⟩ := hdiff_ne
            rw [Finset.mem_sdiff] at hi₀
            let u : Cube n := fun j => decide (j = i₀)
            have hfib_flip : ∀ x : Cube n, x ∈ fib ↔ flip u x ∈ fib := by
              intro x
              simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, restrictOut]
              constructor <;> intro hx <;> funext idx
              · have hnot : (eO idx).1 ∉ I₀ := (Finset.mem_sdiff.mp (eO idx).2).2
                have hne_i : (eO idx).1 ≠ i₀ := fun h => hnot (h ▸ hi₀.1)
                simpa [u, flip, hne_i] using congrFun hx idx
              · have hnot : (eO idx).1 ∉ I₀ := (Finset.mem_sdiff.mp (eO idx).2).2
                have hne_i : (eO idx).1 ≠ i₀ := fun h => hnot (h ▸ hi₀.1)
                simpa [u, flip, hne_i] using congrFun hx idx
            have hinv_zero : ∑ x ∈ fib, ∏ i ∈ J, boolToZMod (x i) = 0 := by
              have hdisj : Disjoint (fib.filter (fun x : Cube n => x i₀ = false))
                  (fib.filter (fun x : Cube n => x i₀ = true)) := by
                rw [Finset.disjoint_left]; intro x h1 h2
                exact Bool.false_ne_true ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)


              have hunion : fib.filter (fun x : Cube n => x i₀ = false) ∪
                  fib.filter (fun x : Cube n => x i₀ = true) = fib := by
                ext x; simp only [Finset.mem_union, Finset.mem_filter]
                constructor
                · rintro (h | h) <;> exact h.1
                · intro hx;
                  cases h : x i₀
                  · left; exact ⟨hx, rfl⟩
                  · right; exact ⟨hx, rfl⟩
              rw [← hunion, Finset.sum_union hdisj]
              have hbij_sum : ∑ x ∈ fib.filter (fun x : Cube n => x i₀ = false), ∏ i ∈ J, boolToZMod (x i) =
                  ∑ x ∈ fib.filter (fun x : Cube n => x i₀ = true), ∏ i ∈ J, boolToZMod (x i) := by
                refine Finset.sum_bij (fun x _ => flip u x) ?_ ?_ ?_ ?_
                · intro x hx
                  rw [Finset.mem_filter] at hx ⊢
                  refine ⟨(hfib_flip x).mp hx.1, ?_⟩
                  simp [flip, u, hx.2]
                · intro x₁ _ x₂ _ heq; have := congrArg (flip u) heq; simpa [flip_flip] using this
                · intro z hz
                  rw [Finset.mem_filter] at hz
                  refine ⟨flip u z, Finset.mem_filter.mpr ⟨(hfib_flip z).mp hz.1, ?_⟩, flip_flip u z⟩
                  simp [flip, u, hz.2]
                · intro x _
                  refine Finset.prod_congr rfl fun i hi => ?_
                  have hne_i : i ≠ i₀ := fun h => hi₀.2 (h ▸ hi)
                  simp [flip, u, hne_i]
              rw [hbij_sum]
              have h2z : ∀ a : ZMod 2, a + a = 0 := fun a => by fin_cases a <;> decide
              exact h2z _
            rw [hinv_zero, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hI₀_card]
    rw [hsum0] at hsum_eq1
    exact zero_ne_one hsum_eq1
  choose f hf using hfib_nz
  have hinj : Function.Injective f := by
    intro y₁ y₂ heq
    rw [← (hf y₁).2, ← (hf y₂).2, heq]
  have hcard_le : Fintype.card (Cube O.card) ≤ (Finset.univ.filter (fun x : Cube n => F x ≠ 0)).card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn f (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf y).1⟩)
      (fun y₁ _ y₂ _ heq => hinj heq)
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard_le
  have hO_card : O.card = n - I₀.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₀), Finset.card_univ, Fintype.card_fin]
  have hpow : 2 ^ (n - d) ≤ 2 ^ O.card := by
    rw [hO_card]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact hpow.trans hcard_le

end ANF

#print axioms inRM_iff_anfDegLe
#print axioms anf_weight_lower_bound
#print axioms anf_monom_eval
#print axioms anf_expansion
end GapsVerification
