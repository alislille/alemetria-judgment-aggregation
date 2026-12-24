module

public import PeriodDivisibility
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-!
# Minimal Odd Support (Section 8)

This module formalizes Section 8 of Blinkova (2026):
when `oddSupport g` is an affine `k`-plane `W`, either `E = 0` (so `V = M`),
or there exists a periodic decomposition with `|A ∩ W| < M` (Subsection 8.1),
or all decompositions have `|A ∩ W| = M` (Subsection 8.2), in which case
`supp g` is contained in `W ∪ L` for at most one coset `L ≠ W`, yielding
the linear-form bound `q ∈ {2, 4, 6}` and `V ∈ {M, 3·2^{k-2}, 15·2^{k-4}}`.
-/

namespace GapsVerification
open scoped BigOperators

section AffinePlaneProjection

lemma exists_inj_coords_of_submodule {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ∃ I : Finset (Fin n),
      I.card = Module.finrank (ZMod 2) U ∧
      ∀ v ∈ U, (∀ i ∈ I, v i = 0) → v = 0 := by
  classical
  have hle : ∀ (d : ℕ) (K : Submodule (ZMod 2) (Fin n → ZMod 2)),
      Module.finrank (ZMod 2) K = d →
      ∃ I : Finset (Fin n), I.card ≤ d ∧ ∀ v ∈ K, (∀ i ∈ I, v i = 0) → v = 0 := by
    intro d
    induction d with
    | zero =>
      intro K hK
      refine ⟨∅, le_rfl, fun v hv _ => ?_⟩
      have hbot : K = ⊥ := Submodule.finrank_eq_zero.mp hK
      rw [hbot, Submodule.mem_bot] at hv
      exact hv
    | succ d ih =>
      intro K hK
      have hne_bot : K ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hK
        omega
      obtain ⟨v₀, hv₀K, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hex_i : ∃ i : Fin n, v₀ i ≠ 0 := by
        by_contra hnone; push_neg at hnone; exact hv₀_ne (funext hnone)
      obtain ⟨i, hi⟩ := hex_i
      let K'' : Submodule (ZMod 2) (Fin n → ZMod 2) :=
        K ⊓ LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) i)
      have hlt : K'' < K := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro heq
        have hv₀_in : v₀ ∈ K'' := by rw [heq]; exact hv₀K
        have hker : v₀ i = 0 := (Submodule.mem_inf.mp hv₀_in).2
        exact hi hker
      have hdim_lt : Module.finrank (ZMod 2) K'' < Module.finrank (ZMod 2) K :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hdim_ge : d ≤ Module.finrank (ZMod 2) K'' := by
        let f : K →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i).domRestrict K
        have hker_eq : LinearMap.ker f = K''.comap K.subtype := by
          ext ⟨x, hx⟩
          simp [f, K'', LinearMap.mem_ker, Submodule.mem_inf, hx]
        have hrank_null := LinearMap.finrank_range_add_finrank_ker f
        have hrange : Module.finrank (ZMod 2) (LinearMap.range f) ≤ 1 := by
          calc Module.finrank (ZMod 2) (LinearMap.range f)
              ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
            _ = 1 := Module.finrank_self (ZMod 2)
        have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker f) = Module.finrank (ZMod 2) K'' := by
          rw [hker_eq]
          rw [← Submodule.finrank_map_subtype_eq K (K''.comap K.subtype), Submodule.map_comap_subtype, inf_eq_right.mpr hlt.le]
        omega
      have hdim_eq : Module.finrank (ZMod 2) K'' = d := by omega
      obtain ⟨I', hI'card, hI'inj⟩ := ih K'' hdim_eq
      refine ⟨insert i I', (Finset.card_insert_le i I').trans (by omega), ?_⟩
      intro v hvK hvI
      have hv_in : v ∈ K'' := Submodule.mem_inf.mpr ⟨hvK, hvI i (Finset.mem_insert_self i I')⟩
      exact hI'inj v hv_in fun j hj => hvI j (Finset.mem_insert_of_mem hj)
  obtain ⟨I, hIcard, hIinj⟩ := hle (Module.finrank (ZMod 2) U) U rfl
  have hge : Module.finrank (ZMod 2) U ≤ I.card := by
    let e := (I.orderIsoOfFin rfl).toEquiv
    have hinj : Function.Injective (fun v : U => fun idx : Fin I.card => v.1 (e idx).1) := by
      intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
      ext j
      have hdiff : v₁ - v₂ ∈ U := U.sub_mem hv₁ hv₂
      have hzero : ∀ i ∈ I, (v₁ - v₂) i = 0 := by
        intro i hi
        have := congrFun heq (e.symm ⟨i, hi⟩)
        simp only [e.apply_symm_apply] at this
        simp [this]
      have h0 := hIinj (v₁ - v₂) hdiff hzero
      have := congrFun h0 j
      simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
      exact this
    have hcard_le := Fintype.card_le_of_injective _ hinj
    have hU : Fintype.card U = 2 ^ Module.finrank (ZMod 2) U := by
      simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
    have hC : Fintype.card (Fin I.card → ZMod 2) = 2 ^ I.card := by
      simp [Fintype.card_fun, ZMod.card]
    rw [hU, hC] at hcard_le
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard_le
  exact ⟨I, le_antisymm hIcard hge, hIinj⟩

lemma affine_plane_exists_inj_proj {n d : ℕ} {P : Finset (Cube n)}
    (hP : IsAffinePlane n d P) :
    ∃ I : Finset (Fin n),
      I.card = d ∧
      Set.InjOn (fun x : Cube n => fun idx : Fin I.card => x ((I.orderIsoOfFin rfl).toEquiv idx).1)
        (P : Set (Cube n)) := by
  rcases hP with ⟨x₀, U, hdim, hmem⟩
  obtain ⟨I, hIcard, hIinj⟩ := exists_inj_coords_of_submodule U
  refine ⟨I, hIcard.trans hdim, ?_⟩
  let e := (I.orderIsoOfFin rfl).toEquiv
  intro x₁ hx₁ x₂ hx₂ heq
  rw [Finset.mem_coe, hmem] at hx₁ hx₂
  have hdiff : toZMod x₁ - toZMod x₂ ∈ U := by
    have : toZMod x₁ - toZMod x₂ = (toZMod x₁ - toZMod x₀) - (toZMod x₂ - toZMod x₀) := by abel
    rw [this]
    exact U.sub_mem hx₁ hx₂
  have hzero : ∀ i ∈ I, (toZMod x₁ - toZMod x₂) i = 0 := by
    intro i hi
    have hxi := congrFun heq (e.symm ⟨i, hi⟩)
    have he : x₁ i = x₂ i := by simpa [e] using hxi
    simp [toZMod, he]
  have h0 := hIinj (toZMod x₁ - toZMod x₂) hdiff hzero
  exact toZMod_inj (sub_eq_zero.mp h0)

lemma affine_plane_same_dir_eq_or_disjoint {n : ℕ} {P₁ P₂ : Finset (Cube n)}
    {x₁ x₂ : Cube n} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (h1 : ∀ x, x ∈ P₁ ↔ toZMod x - toZMod x₁ ∈ U)
    (h2 : ∀ x, x ∈ P₂ ↔ toZMod x - toZMod x₂ ∈ U) :
    P₁ = P₂ ∨ Disjoint P₁ P₂ := by
  by_cases hne : (P₁ ∩ P₂).Nonempty
  · left
    obtain ⟨x₀, hx₀⟩ := hne
    rw [Finset.mem_inter, h1, h2] at hx₀
    ext x
    rw [h1, h2]
    have heq1 : toZMod x - toZMod x₁ = (toZMod x - toZMod x₀) + (toZMod x₀ - toZMod x₁) := by abel
    have heq2 : toZMod x - toZMod x₂ = (toZMod x - toZMod x₀) + (toZMod x₀ - toZMod x₂) := by abel
    rw [heq1, heq2]
    constructor <;> intro h
    · exact U.add_mem (by simpa using U.sub_mem h hx₀.1) hx₀.2
    · exact U.add_mem (by simpa using U.sub_mem h hx₀.2) hx₀.1
  · right
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ⟨x, Finset.mem_inter.mpr ⟨hx₁, hx₂⟩⟩

lemma affine_plane_union_coset {n k : ℕ} {W L : Finset (Cube n)}
    {x₀ x₁ : Cube n} {U : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hdim : Module.finrank (ZMod 2) U = k)
    (hW : ∀ x, x ∈ W ↔ toZMod x - toZMod x₀ ∈ U)
    (hL : ∀ x, x ∈ L ↔ toZMod x - toZMod x₁ ∈ U)
    (hx₁ : x₁ ∉ W) :
    IsAffinePlane n (k + 1) (W ∪ L) := by
  let v := toZMod x₁ - toZMod x₀
  have hvU : v ∉ U := by simpa [v, hW] using hx₁
  let U' : Submodule (ZMod 2) (Fin n → ZMod 2) := U ⊔ Submodule.span (ZMod 2) {v}
  have hinf : U ⊓ Submodule.span (ZMod 2) {v} = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨hwU, hwv⟩
    change w ∈ Submodule.span (ZMod 2) {v} at hwv
    rw [Submodule.mem_span_singleton] at hwv
    rcases hwv with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · have hc1 : c = 1 := (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) c hc
      subst hc1
      simp only [one_smul] at hwU
      exact absurd hwU hvU
  have hspan_dim : Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) {v}) = 1 := by
    have hv0 : v ≠ 0 := by intro h; apply hvU; rw [h]; exact U.zero_mem
    exact finrank_span_singleton hv0
  have hdim' : Module.finrank (ZMod 2) U' = k + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) {v})
    rw [hinf, finrank_bot, add_zero, hdim, hspan_dim] at h
    exact h
  refine ⟨x₀, U', hdim', fun x => ?_⟩
  rw [Finset.mem_union, hW, hL]
  constructor
  · rintro (hx | hx)
    · exact Submodule.mem_sup_left hx
    · rw [Submodule.mem_sup]
      refine ⟨toZMod x - toZMod x₁, hx, v, Submodule.mem_span_singleton_self v, ?_⟩
      simp only [v]; abel
  · intro hx
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨u, hu, w, hw, heq⟩
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    have hc : c = 0 ∨ c = 1 := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c
    rcases hc with rfl | rfl
    · left; simpa [← heq] using hu
    · right
      have : toZMod x - toZMod x₁ = u := by
        have hv' : u + v = toZMod x - toZMod x₀ := by simpa using heq
        simp only [v] at hv'
        calc toZMod x - toZMod x₁ = (toZMod x - toZMod x₀) - (toZMod x₁ - toZMod x₀) := by abel
          _ = u := by rw [← hv']; abel
      rw [this]; exact hu

end AffinePlaneProjection

section SignSumBounds

lemma sign_sum_coeff_bound {m : ℕ} (a₀ : ℤ) (a : Fin m → ℤ)
    (hlt : ∑ z : Cube m, |a₀ + ∑ i : Fin m, a i * bitSign (z i)| < 2 * (2 : ℤ) ^ m) :
    |a₀| ≤ 1 ∧ ∀ i : Fin m, |a i| ≤ 1 := by
  have ha0 : |a₀| ≤ 1 := by
    have hflip_sum : ∑ z : Cube m, |a₀ + ∑ i : Fin m, a i * bitSign (flip (fun _ => true) z i)| =
        ∑ z : Cube m, |a₀ + ∑ i : Fin m, a i * bitSign (z i)| :=
      sum_flip (fun _ => true) (fun z => |a₀ + ∑ i : Fin m, a i * bitSign (z i)|)
    have hneg_sum : ∀ z : Cube m,
        ∑ i : Fin m, a i * bitSign (flip (fun _ => true) z i) = - ∑ i : Fin m, a i * bitSign (z i) := by
      intro z
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hbit : bitSign (flip (fun _ => true) z i) = - bitSign (z i) := by
        cases h : z i <;> simp [flip, h, bitSign]
      rw [hbit]; ring
    have hdouble : (2 : ℤ) ^ m * (2 * |a₀|) ≤ 2 * ∑ z : Cube m, |a₀ + ∑ i : Fin m, a i * bitSign (z i)| := by
      calc (2 : ℤ) ^ m * (2 * |a₀|)
          = ∑ z : Cube m, (2 * |a₀|) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
        _ ≤ ∑ z : Cube m, (|a₀ + ∑ i : Fin m, a i * bitSign (z i)| + |a₀ - ∑ i : Fin m, a i * bitSign (z i)|) := by
            apply Finset.sum_le_sum; intro z _; simp only [abs_eq_max_neg, max_def] <;> split_ifs <;> omega
        _ = (∑ z : Cube m, |a₀ + ∑ i : Fin m, a i * bitSign (z i)|) +
            (∑ z : Cube m, |a₀ - ∑ i : Fin m, a i * bitSign (z i)|) := Finset.sum_add_distrib
        _ = 2 * ∑ z : Cube m, |a₀ + ∑ i : Fin m, a i * bitSign (z i)| := by
            have h2 : ∑ z : Cube m, |a₀ - ∑ i : Fin m, a i * bitSign (z i)| =
                ∑ z : Cube m, |a₀ + ∑ i : Fin m, a i * bitSign (z i)| := by
              rw [← hflip_sum]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [hneg_sum z]; ring_nf
            rw [h2]; ring
    have hpos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
    nlinarith
  refine ⟨ha0, fun i => ?_⟩
  let u : Cube m := fun j => decide (j = i)
  have hflip_sum : ∑ z : Cube m, |a₀ + ∑ j : Fin m, a j * bitSign (flip u z j)| =
      ∑ z : Cube m, |a₀ + ∑ j : Fin m, a j * bitSign (z j)| :=
    sum_flip u (fun z => |a₀ + ∑ j : Fin m, a j * bitSign (z j)|)
  have hpair_ge : ∀ z : Cube m,
      2 * |a i| ≤ |a₀ + ∑ j : Fin m, a j * bitSign (z j)| + |a₀ + ∑ j : Fin m, a j * bitSign (flip u z j)| := by
    intro z
    let rest := a₀ + ∑ j ∈ Finset.univ.erase i, a j * bitSign (z j)
    have h1 : a₀ + ∑ j : Fin m, a j * bitSign (z j) = rest + a i * bitSign (z i) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => a j * bitSign (z j)) (Finset.mem_univ i)]
      simp [rest]; ring
    have h2 : a₀ + ∑ j : Fin m, a j * bitSign (flip u z j) = rest - a i * bitSign (z i) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => a j * bitSign (flip u z j)) (Finset.mem_univ i)]
      have hhead : bitSign (flip u z i) = - bitSign (z i) := by cases h : z i <;> simp [flip, u, h, bitSign]
      have htail : ∑ j ∈ Finset.univ.erase i, a j * bitSign (flip u z j) =
          ∑ j ∈ Finset.univ.erase i, a j * bitSign (z j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [u, flip, hne]
      rw [hhead, htail]
      simp [rest]; ring
    rw [h1, h2]
    have hpm : a i * bitSign (z i) = a i ∨ a i * bitSign (z i) = - a i := by
      cases z i <;> simp [bitSign]
    rcases hpm with h | h <;> rw [h] <;> simp only [abs_eq_max_neg, max_def] <;> split_ifs <;> omega
  have hdouble : (2 : ℤ) ^ m * (2 * |a i|) ≤ 2 * ∑ z : Cube m, |a₀ + ∑ j : Fin m, a j * bitSign (z j)| := by
    calc (2 : ℤ) ^ m * (2 * |a i|)
        = ∑ z : Cube m, (2 * |a i|) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ ∑ z : Cube m, (|a₀ + ∑ j : Fin m, a j * bitSign (z j)| + |a₀ + ∑ j : Fin m, a j * bitSign (flip u z j)|) :=
          Finset.sum_le_sum fun z _ => hpair_ge z
      _ = 2 * ∑ z : Cube m, |a₀ + ∑ j : Fin m, a j * bitSign (z j)| := by
          rw [Finset.sum_add_distrib, hflip_sum]; ring
  have hpos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
  nlinarith

def signAbsSum (q : ℕ) : ℤ :=
  ∑ z : Cube q, |∑ i : Fin q, bitSign (z i)|

lemma signAbsSum_step (q : ℕ) : 2 * signAbsSum q ≤ signAbsSum (q + 1) := by
  unfold signAbsSum
  let splitEquiv : Cube (q + 1) ≃ Bool × Cube q :=
    { toFun := fun z => (z 0, fun i => z i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun z => Fin.cons_self_tail z
      right_inv := fun ⟨b, z⟩ => by ext <;> simp }
  rw [Fintype.sum_equiv splitEquiv _ (fun p => |bitSign p.1 + ∑ i : Fin q, bitSign (p.2 i)|) (fun z => by
    rw [Fin.sum_univ_succ]; rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hfalse : bitSign false = 1 := by decide
  have htrue : bitSign true = -1 := by decide
  dsimp only
  rw [htrue, hfalse, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  simp only [abs_eq_max_neg, max_def] <;> split_ifs <;> omega

lemma signAbsSum_mono {q₁ q₂ : ℕ} (h : q₁ ≤ q₂) :
    (2 : ℤ) ^ (q₂ - q₁) * signAbsSum q₁ ≤ signAbsSum q₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := signAbsSum_step (q₁ + d)
    calc (2 : ℤ) ^ (d + 1) * signAbsSum q₁
        = 2 * ((2 : ℤ) ^ d * signAbsSum q₁) := by rw [pow_succ]; ring
      _ ≤ 2 * signAbsSum (q₁ + d) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ signAbsSum (q₁ + d + 1) := hstep

lemma signAbsSum_eq_binom (q : ℕ) :
    signAbsSum q = ∑ j ∈ Finset.range (q + 1), (Nat.choose q j : ℤ) * |(q : ℤ) - 2 * (j : ℤ)| := by
  classical
  unfold signAbsSum
  let wt (z : Cube q) : ℕ := (Finset.univ.filter (fun i : Fin q => z i = true)).card
  have hpt : ∀ z : Cube q, |∑ i : Fin q, bitSign (z i)| = |(q : ℤ) - 2 * (wt z : ℤ)| := by
    intro z
    congr 1
    have h1 : (∑ i : Fin q, bitSign (z i)) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin q => z i = false), (1 : ℤ)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin q => z i = true), (-1 : ℤ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin q => z i = false)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp [(Finset.mem_filter.mp hi).2, bitSign]
      · refine Finset.sum_congr ?_ fun i hi => ?_
        · ext i; simp [Finset.mem_filter]
        · simp [(Finset.mem_filter.mp hi).2, bitSign]
    have hcard_sum : (Finset.univ.filter (fun i : Fin q => z i = false)).card + wt z = q := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
        (p := fun i => z i = false)
      simpa [wt, Finset.card_univ, Fintype.card_fin] using this
    rw [h1, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    change (((Finset.univ.filter (fun i : Fin q => z i = false)).card : ℤ) * 1 +
      (wt z : ℤ) * (-1)) = (q : ℤ) - 2 * (wt z : ℤ)
    omega
  simp_rw [hpt]
  have hmaps : ∀ z ∈ (Finset.univ : Finset (Cube q)), wt z ∈ Finset.range (q + 1) := by
    intro z _
    rw [Finset.mem_range]
    have hle : wt z ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_filter_le _ _
    simpa [Finset.card_univ, Fintype.card_fin] using Nat.lt_succ_of_le hle
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun z => |(q : ℤ) - 2 * (wt z : ℤ)|)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hconst : ∀ z ∈ Finset.univ.filter (fun z : Cube q => wt z = j),
      |(q : ℤ) - 2 * (wt z : ℤ)| = |(q : ℤ) - 2 * (j : ℤ)| := by
    intro z hz
    rw [(Finset.mem_filter.mp hz).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hfib_card : (Finset.univ.filter (fun z : Cube q => wt z = j)).card = Nat.choose q j := by
    have hbij : (Finset.univ.filter (fun z : Cube q => wt z = j)).card =
        (Finset.powersetCard j (Finset.univ : Finset (Fin q))).card := by
      refine Finset.card_bij (fun z _ => Finset.univ.filter (fun i : Fin q => z i = true)) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hz).2⟩
      · intro z₁ _ z₂ _ heq
        funext i
        have hi : i ∈ Finset.univ.filter (fun k : Fin q => z₁ k = true) ↔
            i ∈ Finset.univ.filter (fun k : Fin q => z₂ k = true) := by rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases hz1 : z₁ i <;> cases hz2 : z₂ i <;> simp_all
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        refine ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have : Finset.univ.filter (fun i : Fin q => decide (i ∈ S) = true) = S := by
            ext i; simp
          unfold wt; rw [this, hS.2]
        · ext i; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hfib_card]

lemma signAbsSum_two : signAbsSum 2 = 4 := by decide
lemma signAbsSum_four : signAbsSum 4 = 24 := by decide
lemma signAbsSum_six : signAbsSum 6 = 120 := by decide

lemma signAbsSum_eight : signAbsSum 8 = 560 := by
  rw [signAbsSum_eq_binom]
  norm_num [Finset.sum_range_succ, Nat.choose]

end SignSumBounds

section Subsection8_1

set_option maxHeartbeats 1400000 in
lemma minimalW_subcase_lt_M {n k : ℕ} {g : Cube n → ℤ}
    (hk : 0 < k) (hkn : k ≤ n) (hg : IsTrade k g) (hlt : twiceVolume g < 2 * (2 : ℤ) ^ k)
    (hW : IsAffinePlane n k (oddSupport g))
    {u : Cube n} {a b : Cube n → ℤ}
    (hab : (a = plus u g ∧ b = minus u g) ∨ (a = minus u g ∧ b = plus u g))
    (hup : OddPeriod u g)
    (ha_min : twiceVolume a = (2 : ℤ) ^ k) (hb_ne : ∃ x, b x ≠ 0)
    (hinter_lt : (support a ∩ oddSupport g).card < 2 ^ (k - 1)) :
    ∃ j : ℕ, j < k ∧ twiceVolume g = 2 * ((2 : ℤ) ^ k - (2 : ℤ) ^ j) := by
  have htr := split_is_trade hg hup
  have ha_tr : IsTrade k a := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact htr.1
    · exact htr.2
  have hb_tr : IsTrade k b := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact htr.2
    · exact htr.1
  have ha_ne : ∃ x, a x ≠ 0 := by
    by_contra hnone; push_neg at hnone
    have h0 : twiceVolume a = 0 := by unfold twiceVolume; simp [hnone]
    have hpos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    omega
  obtain ⟨_, _, _, _, ha_val, _, _⟩ := minimal_trade_exists_basis ha_tr ha_ne ha_min
  have ha_plane := minimal_trade_support_plane ha_tr ha_ne ha_min
  have hE_nonneg : 0 ≤ ∑ x : Cube n, excess (g x) :=
    Finset.sum_nonneg fun x _ => by unfold excess ab; split_ifs <;> omega
  have hvol_g : twiceVolume g = (2 : ℤ) ^ k + 2 * ∑ x : Cube n, excess (g x) := by
    rw [twiceVolume_eq_odd_plus_excess, affine_plane_card hW]; push_cast; rfl
  have hle_split := split_exact_norm_le hup
  have hvol_b_lt : twiceVolume b < 2 * (2 : ℤ) ^ k := by
    have hsum : twiceVolume a + twiceVolume b = twiceVolume (plus u g) + twiceVolume (minus u g) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact add_comm _ _
    omega
  have hg_sum : ∀ x, g x = a x + b x := fun x => by
    have h1 := (split_reconstruction _ _ (hup x)).1
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.symm
    · rw [add_comm]; exact h1.symm
  have hgf_abs : ∀ x, |g (flip u x)| = |a x - b x| := fun x => by
    have h2 := (split_reconstruction _ _ (hup x)).2
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact congrArg (fun z : ℤ => |z|) h2.symm
    · calc |g (flip u x)| = |plus u g x - minus u g x| :=
            congrArg (fun z : ℤ => |z|) h2.symm
        _ = |-(plus u g x - minus u g x)| := (abs_neg _).symm
        _ = |minus u g x - plus u g x| := by congr 1; ring
  have hvol_g_max : twiceVolume g = twiceVolume b + ((support a \ support b).card : ℤ) := by
    have h2g : 2 * twiceVolume g = ∑ x : Cube n, (|a x + b x| + |a x - b x|) := by
      have hflip : twiceVolume g = ∑ x : Cube n, |g (flip u x)| := by
        unfold twiceVolume; exact (sum_flip u (fun x => |g x|)).symm
      calc 2 * twiceVolume g = twiceVolume g + twiceVolume g := by ring
        _ = (∑ x : Cube n, |g x|) + (∑ x : Cube n, |g (flip u x)|) := by
            change twiceVolume g + twiceVolume g = twiceVolume g + _
            exact congrArg (fun t : ℤ => twiceVolume g + t) hflip
        _ = ∑ x : Cube n, (|a x + b x| + |a x - b x|) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hg_sum x, hgf_abs x]
    have hpt : ∀ x : Cube n, |a x + b x| + |a x - b x| =
        2 * (|b x| + if x ∈ support a \ support b then (1 : ℤ) else 0) := by
      intro x
      simp only [Finset.mem_sdiff, mem_support]
      rcases ha_val x with ha0 | ha1 | ha1
      · simp [ha0]; omega
      · by_cases hb0 : b x = 0
        · simp [ha1, hb0]
        · simp [ha1, hb0]; simp only [abs_eq_max_neg, max_def]; split_ifs <;> omega
      · by_cases hb0 : b x = 0
        · simp [ha1, hb0]
        · simp [ha1, hb0]; simp only [abs_eq_max_neg, max_def]; split_ifs <;> omega
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib] at h2g
    have hcard_sdiff : (∑ x : Cube n, if x ∈ support a \ support b then (1 : ℤ) else 0) =
        ((support a \ support b).card : ℤ) := by
      rw [← Finset.sum_filter, show Finset.univ.filter (fun x => x ∈ support a \ support b) = support a \ support b by ext; simp]
      simp
    rw [hcard_sdiff] at h2g
    change 2 * twiceVolume g = 2 * (twiceVolume b + ((support a \ support b).card : ℤ)) at h2g
    omega
  have hWb_eq : oddSupport b = symmDiff (support a) (oddSupport g) := by
    ext x
    simp only [mem_oddSupport, Finset.mem_symmDiff, mem_support]
    have := hg_sum x
    rcases ha_val x with ha0 | ha1 | ha1 <;> omega
  let A := support a
  let W := oddSupport g
  let B := A ∩ W
  have hB_ne : B.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hs := symmDiff_card_eq (support a) (oddSupport g)
    change support a ∩ oddSupport g = ∅ at hempty
    rw [← hWb_eq, hempty, Finset.card_empty, affine_plane_card ha_plane, affine_plane_card hW] at hs
    have hWb_card : (oddSupport b).card = 2 ^ (k + 1) := by rw [pow_succ]; omega



    have hEb_nonneg : 0 ≤ ∑ x : Cube n, excess (b x) :=
      Finset.sum_nonneg fun x _ => by unfold excess ab; split_ifs <;> omega
    have hle_b := twiceVolume_eq_odd_plus_excess b
    rw [hWb_card] at hle_b
    push_cast at hle_b
    rw [pow_succ] at hle_b; omega
  obtain ⟨r, -, -, hB_plane⟩ := affine_plane_inter ha_plane hW hB_ne
  have hr_lt : r < k - 1 := by
    by_contra hge
    have hpow : 2 ^ (k - 1) ≤ B.card := by
      rw [affine_plane_card hB_plane]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (not_lt_of_ge hpow) hinter_lt
  have hr_le : r ≤ k := by omega
  let μ := k - r
  have hμ2 : 2 ≤ μ := by omega
  have hμk : μ ≤ k := by omega
  have hB_card : B.card = 2 ^ (k - μ) := by
    rw [affine_plane_card hB_plane]; congr 1; omega
















  have hAW_sdiff : A \ support b = B \ (B ∩ support b) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter, B]
    constructor
    · rintro ⟨hxA, hxb⟩
      refine ⟨⟨hxA, ?_⟩, fun h => hxb h.2⟩
      by_contra hxW
      have hodd : x ∈ oddSupport b := by rw [hWb_eq, Finset.mem_symmDiff]; exact Or.inl ⟨hxA, hxW⟩
      rw [mem_oddSupport] at hodd
      rw [mem_support] at hxb
      omega
    · rintro ⟨⟨hxA, hxW⟩, hxnot⟩
      exact ⟨hxA, fun hxb => hxnot ⟨⟨hxA, hxW⟩, hxb⟩⟩
  let d : ℤ := (B.card : ℤ)
  let z : ℤ := ((B ∩ support b).card : ℤ)
  have hsub_le : (B ∩ support b).card ≤ B.card := Finset.card_le_card Finset.inter_subset_left
  have hsdiff_card : ((support a \ support b).card : ℤ) = d - z := by
    change ((A \ support b).card : ℤ) = d - z
    rw [hAW_sdiff, Finset.card_sdiff_of_subset Finset.inter_subset_left]
    unfold d z; zify [hsub_le]
  have hd_eq : d = (2 : ℤ) ^ (k - μ) := by unfold d; exact_mod_cast hB_card
  have hd_pos : 0 < d := by rw [hd_eq]; positivity
  have hVg_even : ∃ Vg : ℤ, twiceVolume g = 2 * Vg := by
    refine ⟨(2 : ℤ) ^ (k - 1) + ∑ x : Cube n, excess (g x), ?_⟩
    rw [hvol_g]
    have : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      nth_rw 1 [hk1, pow_succ]; ring
    rw [this]; ring
  obtain ⟨Vg, hVg⟩ := hVg_even
  let Dg : ℤ := (2 : ℤ) ^ k - Vg
  have hDg_pos : 0 < Dg := by omega
  ·
























    have hvol_b_eq : twiceVolume b = 2 * ((2 : ℤ) ^ k - d) + 2 * ∑ x : Cube n, excess (b x) := by
      rw [twiceVolume_eq_odd_plus_excess]
      have hWb_int : ((oddSupport b).card : ℤ) = 2 * (2 : ℤ) ^ k - 2 * d := by
        have hs := symmDiff_card_eq (support a) (oddSupport g)
        rw [← hWb_eq, affine_plane_card ha_plane, affine_plane_card hW] at hs
        have hz : ((oddSupport b).card : ℤ) + 2 * d = (2 : ℤ)^k + (2 : ℤ)^k := by
          unfold d B A W
          exact_mod_cast hs
        omega



      rw [hWb_int]; ring
    have h2Dg_eq : 2 * Dg = d - 2 * (∑ x : Cube n, excess (b x)) + z := by
      rw [hvol_g_max, hsdiff_card, hvol_b_eq] at hVg
      omega
    rcases typeA_excess_structure hk hb_tr hvol_b_lt hμ2 hμk ha_plane hW hB_ne hB_card hWb_eq with
      ⟨hEb0, hb_val⟩ | ⟨hEb_eq, C', D', hC', hD', hCD'ne, hCD'card, hWb_cd', hb_supp, hb_inter⟩
    · have hz0 : z = 0 := by
        have hnone : B ∩ support b = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          obtain ⟨hxB, hxb⟩ := Finset.mem_inter.mp hx
          have hne := mem_support.mp hxb
          obtain ⟨hxA, hxW⟩ := Finset.mem_inter.mp hxB
          have ho : x ∈ oddSupport b := by
            rw [mem_oddSupport]
            rcases hb_val x with h | h | h <;> omega
          rw [hWb_eq, Finset.mem_symmDiff] at ho
          exact ho.elim (fun h => h.2 hxW) (fun h => h.2 hxA)





        simp [z, hnone]
      have h2D := simple_b_deficit Dg d (∑ x : Cube n, excess (b x)) z hDg_pos hd_pos hEb0 hz0 h2Dg_eq
      have hk_mu : 1 ≤ k - μ := by
        by_contra hle
        have : k - μ = 0 := by omega
        rw [this, pow_zero] at hd_eq
        omega
      refine ⟨k - μ - 1, by omega, ?_⟩
      have hpow : d = 2 * (2 : ℤ) ^ (k - μ - 1) := by
        have : k - μ = (k - μ - 1) + 1 := by omega
        rw [hd_eq]; nth_rw 1 [this, pow_succ]; ring
      omega
    · have hEb_eq' : 2 * ∑ x : Cube n, excess (b x) = d := by rw [hd_eq]; exact hEb_eq
      have hz_cases : z = 0 ∨ 2 * z = d := by
        obtain ⟨H₁, hH₁_dim, hH₁_per⟩ := typeA_period_group ha_plane hW hB_ne hB_card hμ2 hμk
        obtain ⟨H₂, hH₂_dim, hH₂_per⟩ := typeA_period_group hC' hD' hCD'ne hCD'card hμ2 hμk
        have hH_eq : H₁ = H₂ := by
          ext v
          let u' := ofZMod v
          have hu' : toZMod u' = v := (cubeZModEquiv n).right_inv v
          rw [← hu', ← hH₁_per u', ← hH₂_per u', ← hWb_eq, hWb_cd']
        rcases ha_plane with ⟨xA, UA, hUA_dim, hmemA⟩
        rcases hW with ⟨xW, UW, hUW_dim, hmemW⟩
        rcases hC' with ⟨xC', UC', hUC'_dim, hmemC'⟩
        rcases hD' with ⟨xD', UD', hUD'_dim, hmemD'⟩
        obtain ⟨xB₀, hxB₀⟩ := hB_ne
        obtain ⟨xCD₀, hxCD₀⟩ := hCD'ne
        have hB_dir : ∀ x, x ∈ B ↔ toZMod x - toZMod xB₀ ∈ UA ⊓ UW := by
          intro x
          rw [Finset.mem_inter, hmemA, hmemW] at hxB₀ ⊢
          rw [Submodule.mem_inf]
          have h1 : toZMod x - toZMod xA = (toZMod x - toZMod xB₀) + (toZMod xB₀ - toZMod xA) := by abel
          have h2 : toZMod x - toZMod xW = (toZMod x - toZMod xB₀) + (toZMod xB₀ - toZMod xW) := by abel
          rw [h1, h2]
          exact ⟨fun ⟨hA1, hW1⟩ => ⟨by simpa using UA.sub_mem hA1 hxB₀.1, by simpa using UW.sub_mem hW1 hxB₀.2⟩,
            fun ⟨hA1, hW1⟩ => ⟨UA.add_mem hA1 hxB₀.1, UW.add_mem hW1 hxB₀.2⟩⟩
        have hCD_dir : ∀ x, x ∈ C' ∩ D' ↔ toZMod x - toZMod xCD₀ ∈ UC' ⊓ UD' := by
          intro x
          rw [Finset.mem_inter, hmemC', hmemD'] at hxCD₀ ⊢
          rw [Submodule.mem_inf]
          have h1 : toZMod x - toZMod xC' = (toZMod x - toZMod xCD₀) + (toZMod xCD₀ - toZMod xC') := by abel
          have h2 : toZMod x - toZMod xD' = (toZMod x - toZMod xCD₀) + (toZMod xCD₀ - toZMod xD') := by abel
          rw [h1, h2]
          exact ⟨fun ⟨hC1, hD1⟩ => ⟨by simpa using UC'.sub_mem hC1 hxCD₀.1, by simpa using UD'.sub_mem hD1 hxCD₀.2⟩,
            fun ⟨hC1, hD1⟩ => ⟨UC'.add_mem hC1 hxCD₀.1, UD'.add_mem hD1 hxCD₀.2⟩⟩
        -- Cleanly use `Submodule.eq_of_le_of_finrank_eq` for both `UA ⊓ UW = H₁` and `UC' ⊓ UD' = H₂`:
        have hinf1_eq : UA ⊓ UW = H₁ := by
          have hle : UA ⊓ UW ≤ H₁ := by
            intro w hw
            let uw := ofZMod w
            have huw : toZMod uw = w := (cubeZModEquiv n).right_inv w
            rw [← huw, ← hH₁_per uw]
            intro x
            have hxA : x ∈ A ↔ flip uw x ∈ A := (affine_plane_period_iff hmemA uw).mpr (by rw [huw]; exact hw.1) x
            have hxW : x ∈ W ↔ flip uw x ∈ W := (affine_plane_period_iff hmemW uw).mpr (by rw [huw]; exact hw.2) x
            change x ∈ symmDiff A W ↔ flip uw x ∈ symmDiff A W
            simp only [Finset.mem_symmDiff, hxA, hxW]
          have hdim_inf : Module.finrank (ZMod 2) ↥(UA ⊓ UW) = k - μ := by
            have hpl : IsAffinePlane n (Module.finrank (ZMod 2) ↥(UA ⊓ UW)) B := ⟨xB₀, UA ⊓ UW, rfl, hB_dir⟩
            have hc := affine_plane_card hpl
            rw [hB_card] at hc
            exact Nat.pow_right_injective (by norm_num) hc.symm
          exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_inf, hH₁_dim])
        have hinf2_eq : UC' ⊓ UD' = H₂ := by
          have hle : UC' ⊓ UD' ≤ H₂ := by
            intro w hw
            let uw := ofZMod w
            have huw : toZMod uw = w := (cubeZModEquiv n).right_inv w
            rw [← huw, ← hH₂_per uw]
            intro x
            have hxC : x ∈ C' ↔ flip uw x ∈ C' := (affine_plane_period_iff hmemC' uw).mpr (by rw [huw]; exact hw.1) x
            have hxD : x ∈ D' ↔ flip uw x ∈ D' := (affine_plane_period_iff hmemD' uw).mpr (by rw [huw]; exact hw.2) x
            simp only [Finset.mem_symmDiff, hxC, hxD]
          have hdim_inf : Module.finrank (ZMod 2) ↥(UC' ⊓ UD') = k - μ := by
            have hpl : IsAffinePlane n (Module.finrank (ZMod 2) ↥(UC' ⊓ UD')) (C' ∩ D') := ⟨xCD₀, UC' ⊓ UD', rfl, hCD_dir⟩
            have hc := affine_plane_card hpl
            rw [hCD'card] at hc
            exact Nat.pow_right_injective (by norm_num) hc.symm
          exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_inf, hH₂_dim])
        have hB_H1 : ∀ x, x ∈ B ↔ toZMod x - toZMod xB₀ ∈ H₁ := fun x => by rw [← hinf1_eq]; exact hB_dir x
        have hCD_H1 : ∀ x, x ∈ C' ∩ D' ↔ toZMod x - toZMod xCD₀ ∈ H₁ := fun x => by rw [hH_eq, ← hinf2_eq]; exact hCD_dir x
        rcases affine_plane_same_dir_eq_or_disjoint hB_H1 hCD_H1 with heq | hdisj
        · right
          have hk_mu1 : 1 ≤ k - μ := by
            by_contra hlt0
            have hkm0 : k - μ = 0 := by omega
            have hpow1 : (2 : ℤ) ^ (k - μ) = 1 := by rw [hkm0]; norm_num
            rw [hd_eq, hpow1] at hEb_eq'
            omega
          have hz_eq : z = ((support b ∩ (C' ∩ D')).card : ℤ) := by
            simp only [z]
            rw [Finset.inter_comm B (support b), heq]
          have hCD_even : Even (C' ∩ D').card := by
            rw [hCD'card]
            exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
          obtain ⟨m, hm⟩ := hCD_even
          have hdiv2 : (C' ∩ D').card / 2 = m := by omega
          have hb_inter' : (support b ∩ (C' ∩ D')).card = m := by rw [hb_inter, hdiv2]
          have hcd_eq : (C' ∩ D').card = B.card := by rw [heq]
          omega
        · left
          have hnone : B ∩ support b = ∅ := by
            ext x
            simp only [Finset.mem_inter, mem_support, Finset.notMem_empty, iff_false, not_and]
            intro hxB hxb
            have hx1 : x ∉ symmDiff C' D' := by
              rw [← hWb_cd', hWb_eq, Finset.mem_symmDiff]
              have := Finset.mem_inter.mp hxB
              tauto
            have hx2 : x ∉ C' ∩ D' := Finset.disjoint_left.mp hdisj hxB
            exact hxb (hb_supp x hx1 hx2)
          simp [z, hnone]
      have h4D := repeated_b_deficit Dg d (∑ x : Cube n, excess (b x)) z hDg_pos hd_pos hEb_eq' hz_cases h2Dg_eq
      have hk_mu2 : 2 ≤ k - μ := by
        by_contra hle
        have hlt2 : k - μ = 0 ∨ k - μ = 1 := by omega
        rcases hlt2 with h0 | h1
        · rw [h0, pow_zero] at hd_eq; omega
        · rw [h1, pow_one] at hd_eq; omega
      refine ⟨k - μ - 2, by omega, ?_⟩
      have hpow : d = 4 * (2 : ℤ) ^ (k - μ - 2) := by
        have : k - μ = (k - μ - 2) + 2 := by omega
        rw [hd_eq]; nth_rw 1 [this, pow_add]; norm_num; ring
      omega






































end Subsection8_1

section Subsection8_2

lemma walsh_deg1_proj_linear {m : ℕ} {g' : Cube m → ℤ} (hm : 0 < m)
    (hg' : IsTrade (m - 1) g') :
    let F : Cube m → ℤ := fun x => chi Finset.univ x * g' x
    WalshDegLe 1 F ∧
    ∃ (a₀ : ℤ) (a : Fin m → ℤ),
      (∀ x : Cube m, 2 * F x = a₀ + ∑ i : Fin m, a i * bitSign (x i)) ∧
      Even (a₀ + ∑ i : Fin m, a i) := by
  intro F
  have hdeg : WalshDegLe 1 F := by
    intro I hI
    have hScard : (Finset.univ \ I).card < m - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
      have : I.card ≤ m := by simpa using Finset.card_le_univ I
      omega
    have hchi := trade_chi_sum_eq_zero hg' (I := Finset.univ \ I) hScard
    rw [← hchi]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmul : chi Finset.univ x * g' x * chi I x = g' x * (chi Finset.univ x * chi I x) := by ring
    rw [hmul, chi_mul_chi, show symmDiff Finset.univ I = Finset.univ \ I by ext; simp [Finset.mem_symmDiff]]
  refine ⟨hdeg, ?_⟩
  let c₀ : ℤ := ∑ z : Cube m, F z
  let c : Fin m → ℤ := fun i => ∑ z : Cube m, F z * bitSign (z i)
  have hexp : ∀ x : Cube m, (2 : ℤ) ^ m * F x = c₀ + ∑ i : Fin m, c i * bitSign (x i) := by
    intro x
    rw [walsh_deg_le_expansion hdeg x]
    have hsplit : Finset.univ.filter (fun I : Finset (Fin m) => I.card ≤ 1) =
        insert ∅ (Finset.univ.image (fun i : Fin m => ({i} : Finset (Fin m)))) := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hI
        by_cases h0 : I.card = 0
        · left; exact Finset.card_eq_zero.mp h0
        · right
          have h1 : I.card = 1 := by omega
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
          exact ⟨i, hi.symm⟩
      · rintro (rfl | ⟨i, rfl⟩) <;> simp
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : (∑ z : Cube m, F z * chi (∅ : Finset (Fin m)) z) * chi (∅ : Finset (Fin m)) x = c₀ := by
      simp [c₀, chi_empty]
    rw [h0]
    congr 1
    rw [Finset.sum_image (by intro i _ j _ h; exact Finset.singleton_injective h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hchi_s : ∀ y : Cube m, chi ({i} : Finset (Fin m)) y = bitSign (y i) := by
      intro y; simp [chi]
    simp only [c, hchi_s]
  have hdvd_c : ∀ i : Fin m, (2 : ℤ) ^ (m - 1) ∣ c i := by
    intro i
    let x₀ : Cube m := fun _ => false
    let u : Cube m := fun j => decide (j = i)
    have h1 := hexp x₀
    have h2 := hexp (flip u x₀)
    have hdiff_sum : (∑ j : Fin m, c j * bitSign (x₀ j)) - (∑ j : Fin m, c j * bitSign (flip u x₀ j)) =
        2 * c i := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · have hb1 : bitSign (x₀ i) = 1 := by simp [x₀, bitSign]
        have hb2 : bitSign (flip u x₀ i) = -1 := by simp [x₀, u, flip, bitSign]
        rw [hb1, hb2]; ring
      · intro j _ hji
        have hb : flip u x₀ j = x₀ j := by simp [flip, u, hji]
        rw [hb]; ring
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hpow : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      nth_rw 1 [this, pow_succ]; ring
    have heq : 2 * c i = 2 * (2 : ℤ) ^ (m - 1) * (F x₀ - F (flip u x₀)) := by
      rw [← hdiff_sum, ← hpow]; linarith
    exact ⟨F x₀ - F (flip u x₀), by linarith⟩
  have hdvd_c0 : (2 : ℤ) ^ (m - 1) ∣ c₀ := by
    let x₀ : Cube m := fun _ => false
    have h1 := hexp x₀
    have hdvd_sum : (2 : ℤ) ^ (m - 1) ∣ ∑ i : Fin m, c i * bitSign (x₀ i) :=
      Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hdvd_c i) _
    have hpow : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      nth_rw 1 [this, pow_succ]; ring
    have hdvd_lhs : (2 : ℤ) ^ (m - 1) ∣ (2 : ℤ) ^ m * F x₀ := by
      rw [hpow]; exact ⟨2 * F x₀, by ring⟩
    have hc0_eq : c₀ = (2 : ℤ) ^ m * F x₀ - ∑ i : Fin m, c i * bitSign (x₀ i) := by linarith
    rw [hc0_eq]
    exact dvd_sub hdvd_lhs hdvd_sum
  choose a ha using hdvd_c
  choose a₀ ha₀ using hdvd_c0
  have hpow : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    nth_rw 1 [this, pow_succ]; ring
  have hpow_ne : (2 : ℤ) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) (by norm_num)
  have hlin : ∀ x : Cube m, 2 * F x = a₀ + ∑ i : Fin m, a i * bitSign (x i) := by
    intro x
    have hx := hexp x
    rw [ha₀, hpow] at hx
    have hsum_eq : ∑ i : Fin m, c i * bitSign (x i) =
        (2 : ℤ) ^ (m - 1) * ∑ i : Fin m, a i * bitSign (x i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha i]; ring
    rw [hsum_eq] at hx
    have hx' : (2 : ℤ) ^ (m - 1) * (2 * F x) = (2 : ℤ) ^ (m - 1) * (a₀ + ∑ i : Fin m, a i * bitSign (x i)) := by
      linarith
    exact mul_left_cancel₀ hpow_ne hx'
  refine ⟨a₀, a, hlin, ?_⟩
  have h0 := hlin (fun _ => false)
  have hsum : (∑ i : Fin m, a i * bitSign ((fun _ : Fin m => false) i)) = ∑ i : Fin m, a i := by
    refine Finset.sum_congr rfl fun i _ => by simp [bitSign]
  rw [hsum] at h0
  exact ⟨F (fun _ => false), by omega⟩

lemma linear_form_sum_eq_signAbsSum {m : ℕ} (a₀ : ℤ) (a : Fin m → ℤ)
    (ha₀ : a₀ = 0 ∨ a₀ = 1 ∨ a₀ = -1)
    (ha : ∀ i : Fin m, a i = 0 ∨ a i = 1 ∨ a i = -1) :
    let S := Finset.univ.filter (fun i : Fin m => a i ≠ 0)
    let q := S.card + (if a₀ = 0 then 0 else 1)
    2 * ∑ z : Cube m, |a₀ + ∑ i : Fin m, a i * bitSign (z i)| =
      (2 : ℤ) ^ (m + 1 - q) * signAbsSum q := by
  classical
  intro S q
  -- Step 1: Normalize signs of `a i` by flipping coordinates where `a i = -1`
  let u : Cube m := fun i => decide (a i = -1)
  have hflip := sum_flip u (fun z => |a₀ + ∑ i : Fin m, a i * bitSign (z i)|)
  have hnorm_sum : ∑ z : Cube m, |a₀ + ∑ i : Fin m, a i * bitSign (z i)| =
      ∑ z : Cube m, |a₀ + ∑ i ∈ S, bitSign (z i)| := by
    rw [← hflip]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => a i ≠ 0)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ a i ≠ 0), a i * bitSign (flip u z i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hai : a i = 0 := by simpa using (Finset.mem_filter.mp hi).2
      simp [hai]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a i ≠ 0 := (Finset.mem_filter.mp hi).2
    rcases ha i with h0 | h1 | hm1
    · exact absurd h0 hne
    · have hui : u i = false := by simp [u, h1]
      simp [flip, hui, h1]
    · have hui : u i = true := by simp [u, hm1]
      have hb : bitSign (flip u z i) = - bitSign (z i) := by
        unfold flip bitSign; rw [hui]; cases z i <;> decide
      rw [hm1, hb]; ring
  rw [hnorm_sum]
  -- Step 2: Restrict to S using an equivalence Cube m ≃ Cube S.card × Cube (m - S.card)
  let T := Finset.univ \ S
  have hST : S.card + T.card = m := by
    unfold T
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  let eS := (S.orderIsoOfFin rfl).toEquiv
  let eT := (T.orderIsoOfFin rfl).toEquiv
  let splitST : Cube m ≃ Cube S.card × Cube T.card :=
    { toFun := fun z => (fun idx => z (eS idx).1, fun idx => z (eT idx).1)
      invFun := fun p i =>
        if hi : i ∈ S then p.1 (eS.symm ⟨i, hi⟩)
        else p.2 (eT.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)
      left_inv := fun z => by
        funext i
        by_cases hi : i ∈ S
        · simp [hi, eS.apply_symm_apply]
        · simp [hi, eT.apply_symm_apply]
      right_inv := fun ⟨p₁, p₂⟩ => by
        ext idx
        · simp [(eS idx).2, eS.symm_apply_apply]
        · have hnot : (eT idx).1 ∉ S := (Finset.mem_sdiff.mp (eT idx).2).2
          simp [hnot, eT.symm_apply_apply] }
  have hsum_split : ∑ z : Cube m, |a₀ + ∑ i ∈ S, bitSign (z i)| =
      (2 : ℤ) ^ T.card * ∑ y : Cube S.card, |a₀ + ∑ idx : Fin S.card, bitSign (y idx)| := by
    rw [Fintype.sum_equiv splitST _ (fun p => |a₀ + ∑ idx : Fin S.card, bitSign (p.1 idx)|) (fun z => by
      congr 2
      have hbij : ∑ i ∈ S, bitSign (z i) = ∑ idx : Fin S.card, bitSign ((splitST z).1 idx) := by
        refine Finset.sum_bij (fun i hi => eS.symm ⟨i, hi⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ heq
          have := congrArg eS heq
          simp only [eS.apply_symm_apply, Subtype.mk.injEq] at this
          exact this
        · intro idx _
          exact ⟨(eS idx).1, (eS idx).2, eS.symm_apply_apply idx⟩
        · intro i hi
          change bitSign (z i) = bitSign (z (eS (eS.symm ⟨i, hi⟩)).1)
          simp
      rw [hbij])]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl


  rw [hsum_split]
  -- Step 3: Handle a₀ = 0 vs a₀ = ±1
  rcases ha₀ with rfl | rfl | rfl
  · have hq : q = S.card := by simp [q]
    rw [hq]
    have hT : m + 1 - S.card = T.card + 1 := by omega
    rw [hT, pow_succ]
    simp only [zero_add]
    unfold signAbsSum
    ring
  · have hq : q = S.card + 1 := by simp [q]
    rw [hq]
    have hT : m + 1 - (S.card + 1) = T.card := by omega
    rw [hT]
    have hdouble : 2 * ∑ y : Cube S.card, |(1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)| =
        signAbsSum (S.card + 1) := by
      unfold signAbsSum
      let split1 : Cube (S.card + 1) ≃ Bool × Cube S.card :=
        { toFun := fun w => (w 0, fun i => w i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun w => Fin.cons_self_tail w
          right_inv := fun ⟨b, y⟩ => by ext <;> simp }
      rw [Fintype.sum_equiv split1 _ (fun p => |bitSign p.1 + ∑ idx : Fin S.card, bitSign (p.2 idx)|) (fun w => by
        rw [Fin.sum_univ_succ]; rfl)]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hfalse : bitSign false = 1 := by decide
      have htrue : bitSign true = -1 := by decide
      dsimp only
      rw [hfalse, htrue]
      have hflip_y : ∑ y : Cube S.card, |(-1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)| =
          ∑ y : Cube S.card, |(1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)| := by
        rw [← sum_flip (fun _ => true) (fun y => |(1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)|)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hneg : ∑ idx : Fin S.card, bitSign (flip (fun _ => true) y idx) =
            - ∑ idx : Fin S.card, bitSign (y idx) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun idx _ => by
            cases h : y idx <;> simp [flip, h, bitSign]
        rw [hneg]
        have : |(-1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)| =
            |(-(1 + - ∑ idx : Fin S.card, bitSign (y idx)))| := by ring_nf
        rw [this, abs_neg]
      rw [hflip_y]; ring
    calc 2 * ((2 : ℤ) ^ T.card * ∑ y : Cube S.card, |(1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)|)
        = (2 : ℤ) ^ T.card * (2 * ∑ y : Cube S.card, |(1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)|) := by ring
      _ = (2 : ℤ) ^ T.card * signAbsSum (S.card + 1) := by rw [hdouble]
  · have hq : q = S.card + 1 := by simp [q]
    rw [hq]
    have hT : m + 1 - (S.card + 1) = T.card := by omega
    rw [hT]
    have hneg_abs : ∑ y : Cube S.card, |(-1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)| =
        ∑ y : Cube S.card, |(1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)| := by
      rw [← sum_flip (fun _ => true) (fun y => |(1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)|)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hneg : ∑ idx : Fin S.card, bitSign (flip (fun _ => true) y idx) =
          - ∑ idx : Fin S.card, bitSign (y idx) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun idx _ => by
          cases h : y idx <;> simp [flip, h, bitSign]
      rw [hneg]
      have : |(-1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)| =
          |(-(1 + - ∑ idx : Fin S.card, bitSign (y idx)))| := by ring_nf
      rw [this, abs_neg]
    rw [hneg_abs]
    have hdouble : 2 * ∑ y : Cube S.card, |(1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)| =
        signAbsSum (S.card + 1) := by
      unfold signAbsSum
      let split1 : Cube (S.card + 1) ≃ Bool × Cube S.card :=
        { toFun := fun w => (w 0, fun i => w i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun w => Fin.cons_self_tail w
          right_inv := fun ⟨b, y⟩ => by ext <;> simp }
      rw [Fintype.sum_equiv split1 _ (fun p => |bitSign p.1 + ∑ idx : Fin S.card, bitSign (p.2 idx)|) (fun w => by
        rw [Fin.sum_univ_succ]; rfl)]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hfalse : bitSign false = 1 := by decide
      have htrue : bitSign true = -1 := by decide
      dsimp only
      rw [hfalse, htrue]
      have hflip_y : ∑ y : Cube S.card, |(-1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)| =
          ∑ y : Cube S.card, |(1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)| := by
        rw [← sum_flip (fun _ => true) (fun y => |(1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)|)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hneg : ∑ idx : Fin S.card, bitSign (flip (fun _ => true) y idx) =
            - ∑ idx : Fin S.card, bitSign (y idx) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun idx _ => by
            cases h : y idx <;> simp [flip, h, bitSign]
        rw [hneg]
        have : |(-1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)| =
            |(-(1 + - ∑ idx : Fin S.card, bitSign (y idx)))| := by ring_nf
        rw [this, abs_neg]
      rw [hflip_y]; ring
    calc 2 * ((2 : ℤ) ^ T.card * ∑ y : Cube S.card, |(1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)|)
        = (2 : ℤ) ^ T.card * (2 * ∑ y : Cube S.card, |(1 : ℤ) + ∑ idx : Fin S.card, bitSign (y idx)|) := by ring
      _ = (2 : ℤ) ^ T.card * signAbsSum (S.card + 1) := by rw [hdouble]

set_option maxHeartbeats 1400000 in
lemma minimalW_subcase_eq_M {n k : ℕ} {g : Cube n → ℤ}
    (hk : 0 < k) (hkn : k ≤ n) (hg : IsTrade k g) (hn : ∃ x, g x ≠ 0)
    (hlt : twiceVolume g < 2 * (2 : ℤ) ^ k)
    (hW : IsAffinePlane n k (oddSupport g))
    (hall : ∀ u : Cube n, ∀ a b : Cube n → ℤ,
      ((a = plus u g ∧ b = minus u g) ∨ (a = minus u g ∧ b = plus u g)) →
      OddPeriod u g → twiceVolume a = (2 : ℤ) ^ k → (∃ x, b x ≠ 0) →
      (support a ∩ oddSupport g).card = 2 ^ (k - 1)) :
    ∃ j : ℕ, j < k ∧ twiceVolume g = 2 * ((2 : ℤ) ^ k - (2 : ℤ) ^ j) := by
  classical
  rcases hW with ⟨x₀, U, hU_dim, hmemW⟩
  let W := oddSupport g
  have hE_nonneg : 0 ≤ ∑ x : Cube n, excess (g x) :=
    Finset.sum_nonneg fun x _ => by unfold excess ab; split_ifs <;> omega
  have hvol_g : twiceVolume g = (2 : ℤ) ^ k + 2 * ∑ x : Cube n, excess (g x) := by
    rw [twiceVolume_eq_odd_plus_excess, affine_plane_card ⟨x₀, U, hU_dim, hmemW⟩]; push_cast; rfl
  have hM : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := by positivity
  have hM2 : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    nth_rw 1 [this, pow_succ]; ring
  have hE_lt : ∑ x : Cube n, excess (g x) < (2 : ℤ) ^ (k - 1) := by omega
  -- Any two points in support g \ W must lie in the same coset of U
  have hsingle_coset : ∀ x₁ x₂ : Cube n,
      x₁ ∈ support g → x₁ ∉ W → x₂ ∈ support g → x₂ ∉ W →
      toZMod x₁ - toZMod x₂ ∈ U := by
    intro x₁ x₂ hx₁s hx₁W hx₂s hx₂W
    by_contra hdiff_not
    let L₁ := Finset.univ.filter (fun x : Cube n => toZMod x - toZMod x₁ ∈ U)
    let L₂ := Finset.univ.filter (fun x : Cube n => toZMod x - toZMod x₂ ∈ U)
    have hL₁_plane : IsAffinePlane n k L₁ := ⟨x₁, U, hU_dim, fun x => by simp [L₁]⟩
    have hL₂_plane : IsAffinePlane n k L₂ := ⟨x₂, U, hU_dim, fun x => by simp [L₂]⟩
    have hW_L₁ : Disjoint W L₁ := by
      rcases affine_plane_same_dir_eq_or_disjoint hmemW (fun x => by simp [L₁] : ∀ x, x ∈ L₁ ↔ toZMod x - toZMod x₁ ∈ U) with heq | hdisj
      · exact absurd (show x₁ ∈ oddSupport g by rw [heq]; simp [L₁]) hx₁W
      · exact hdisj
    have hW_L₂ : Disjoint W L₂ := by
      rcases affine_plane_same_dir_eq_or_disjoint hmemW (fun x => by simp [L₂] : ∀ x, x ∈ L₂ ↔ toZMod x - toZMod x₂ ∈ U) with heq | hdisj
      · exact absurd (show x₂ ∈ oddSupport g by rw [heq]; simp [L₂]) hx₂W
      · exact hdisj
    have hL₁_L₂ : Disjoint L₁ L₂ := by
      rcases affine_plane_same_dir_eq_or_disjoint (P₁ := L₁) (P₂ := L₂) (x₁ := x₁) (x₂ := x₂) (U := U) (fun x => by simp [L₁]) (fun x => by simp [L₂]) with heq | hdisj
      · have hx₁_L₂ : x₁ ∈ L₂ := heq ▸ (by simp [L₁] : x₁ ∈ L₁)
        simp only [L₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁_L₂
        exact absurd hx₁_L₂ hdiff_not
      · exact hdisj
    have hinv (v : Fin n → ZMod 2) : toZMod (ofZMod v) = v := (cubeZModEquiv n).right_inv v
    let stab (xi : Cube n) : AddSubgroup U :=
      { carrier := {a : U | ∀ x : Cube n,
          x ∈ (Finset.univ.filter (fun z : Cube n => toZMod z - toZMod xi ∈ U) ∩ support g) ↔
          flip (ofZMod a.1) x ∈ (Finset.univ.filter (fun z : Cube n => toZMod z - toZMod xi ∈ U) ∩ support g)}
        zero_mem' := fun x => by
          have hz : ofZMod (0 : Fin n → ZMod 2) = fun _ => false := by
            funext i; simp [ofZMod, zmodToBool]
          have hfl : flip (ofZMod (0 : Fin n → ZMod 2)) x = x := by
            funext i; simp [hz, flip]
          change x ∈ _ ↔ flip (ofZMod (0 : Fin n → ZMod 2)) x ∈ _
          rw [hfl]
        add_mem' := fun {a₁ a₂} ha₁ ha₂ x => by
          have hfl : flip (ofZMod (a₁ + a₂).1) x = flip (ofZMod a₂.1) (flip (ofZMod a₁.1) x) := by
            apply toZMod_inj
            simp only [toZMod_flip]
            change toZMod x + toZMod (ofZMod (a₁.1 + a₂.1)) =
              (toZMod x + toZMod (ofZMod a₁.1)) + toZMod (ofZMod a₂.1)
            simp only [hinv]
            abel
          rw [hfl]
          exact (ha₁ x).trans (ha₂ (flip (ofZMod a₁.1) x))
        neg_mem' := fun {a₁} ha₁ x => by
          have hneg : (-a₁).1 = a₁.1 := by
            funext i
            change -(a₁.1 i) = a₁.1 i
            exact (by decide : ∀ t : ZMod 2, -t = t) _
          simpa [hneg] using ha₁ x }
    have hex_not_stab : ∀ (xi : Cube n), xi ∈ support g → xi ∉ W → ∃ a : U, a ∉ stab xi := by
      intro xi hxis xiW
      let Li := Finset.univ.filter (fun x : Cube n => toZMod x - toZMod xi ∈ U)
      have hLi_card : Li.card = 2 ^ k := affine_plane_card ⟨xi, U, hU_dim, fun x => by simp [Li]⟩
      have hW_Li : Disjoint W Li := by
        rcases affine_plane_same_dir_eq_or_disjoint (P₂ := Li) (x₂ := xi) hmemW (fun x => by simp [Li]) with heq | hdisj
        · exact absurd (show xi ∈ oddSupport g by rw [heq]; simp [Li]) xiW
        · exact hdisj
      have hRi_le : (Li ∩ support g).card < Li.card := by
        have h1 : ((Li ∩ support g).card : ℤ) ≤ ∑ x ∈ Li ∩ support g, excess (g x) := by
          calc ((Li ∩ support g).card : ℤ) = ∑ _x ∈ Li ∩ support g, (1 : ℤ) := by simp
            _ ≤ ∑ x ∈ Li ∩ support g, excess (g x) := by
              apply Finset.sum_le_sum; intro x hx
              have hxL : x ∈ Li := (Finset.mem_inter.mp hx).1
              have hxs : g x ≠ 0 := mem_support.mp (Finset.mem_inter.mp hx).2
              have hxW : x ∉ W := Finset.disjoint_right.mp hW_Li hxL
              rw [mem_oddSupport] at hxW
              unfold excess ab; split_ifs <;> omega
        have h2 : ∑ x ∈ Li ∩ support g, excess (g x) ≤ ∑ x : Cube n, excess (g x) :=
          Finset.sum_le_univ_sum_of_nonneg fun x => by unfold excess ab; split_ifs <;> omega
        have hpow : ((Li.card : ℤ)) = (2 : ℤ) ^ k := by exact_mod_cast hLi_card
        omega
      by_contra hnone
      push_neg at hnone
      have hsub : Li ⊆ Li ∩ support g := by
        intro y hy
        let a : Fin n → ZMod 2 := toZMod y - toZMod xi
        have haU : a ∈ U := (Finset.mem_filter.mp hy).2
        have hxi_in : xi ∈ Li ∩ support g := Finset.mem_inter.mpr ⟨by simp [Li], hxis⟩
        have hy_eq : flip (ofZMod a) xi = y := by
          apply toZMod_inj
          rw [toZMod_flip]
          change toZMod xi + toZMod (ofZMod (toZMod y - toZMod xi)) = toZMod y
          rw [hinv]
          abel
        rw [← hy_eq]
        exact (hnone ⟨a, haU⟩ xi).mp hxi_in
      have hcard_le := Finset.card_le_card hsub
      omega
    obtain ⟨a₁, ha₁⟩ := hex_not_stab x₁ hx₁s hx₁W
    obtain ⟨a₂, ha₂⟩ := hex_not_stab x₂ hx₂s hx₂W
    obtain ⟨u₀, hu₀₁, hu₀₂⟩ := GapsStructure.two_proper_subgroups (stab x₁) (stab x₂) a₁ a₂ ha₁ ha₂
    let u : Cube n := ofZMod u₀.1
    have huU : toZMod u ∈ U := by
      change toZMod (ofZMod u₀.1) ∈ U
      rw [hinv]
      exact u₀.2
    have hup : OddPeriod u g :=
      oddPeriod_of_oddSupport_period ((affine_plane_period_iff hmemW u).mpr huU)
    have hex_witness : ∀ (xi : Cube n) (Li : Finset (Cube n)),
        (∀ z : Cube n, z ∈ Li ↔ toZMod z - toZMod xi ∈ U) →
        Disjoint W Li →
        u₀ ∉ stab xi →
        ∃ y ∈ Li, g y ≠ 0 ∧ g (flip u y) = 0 := by
      intro xi Li hLi hW_Li hu_not
      have hnot : ¬ (∀ x : Cube n, x ∈ Li ∩ support g ↔ flip u x ∈ Li ∩ support g)  := by
        have he : Li = Finset.univ.filter (fun z : Cube n => toZMod z - toZMod xi ∈ U) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hLi]
        rw [he]; exact hu_not
      push_neg at hnot
      obtain ⟨y, hy⟩ := hnot
      have hflip_Li : ∀ z : Cube n, z ∈ Li ↔ flip u z ∈ Li := by
        intro z
        rw [hLi z, hLi (flip u z), toZMod_flip]
        have heq : (toZMod z + toZMod u) - toZMod xi = (toZMod z - toZMod xi) + toZMod u := by abel
        rw [heq]
        exact ⟨fun h => U.add_mem h huU, fun h => by simpa using U.sub_mem h huU⟩
      have hyLi : y ∈ Li := by
        by_cases h1 : y ∈ Li ∩ support g
        · exact (Finset.mem_inter.mp h1).1
        · have h2 : flip u y ∈ Li ∩ support g := by tauto
          exact (hflip_Li y).mpr (Finset.mem_inter.mp h2).1
      have hyfLi : flip u y ∈ Li := (hflip_Li y).mp hyLi
      simp only [Finset.mem_inter, mem_support, hyLi, hyfLi, true_and] at hy
      by_cases hgy : g y = 0
      · have hgf : g (flip u y) ≠ 0 := by tauto
        refine ⟨flip u y, hyfLi, hgf, ?_⟩
        rw [flip_flip]; exact hgy
      · have hgf : g (flip u y) = 0 := by tauto
        exact ⟨y, hyLi, hgy, hgf⟩
    obtain ⟨y₁, hy₁L, hgy₁, hgf₁⟩ := hex_witness x₁ L₁ (fun z => by simp [L₁]) hW_L₁ hu₀₁
    obtain ⟨y₂, hy₂L, hgy₂, hgf₂⟩ := hex_witness x₂ L₂ (fun z => by simp [L₂]) hW_L₂ hu₀₂
    have hplus_ne : ∃ x, plus u g x ≠ 0 := by
      refine ⟨y₁, ?_⟩
      have hy₁W : y₁ ∉ W := Finset.disjoint_right.mp hW_L₁ hy₁L
      rw [mem_oddSupport] at hy₁W
      unfold plus; rw [hgf₁]; omega
    have hminus_ne : ∃ x, minus u g x ≠ 0 := by
      refine ⟨y₁, ?_⟩
      have hy₁W : y₁ ∉ W := Finset.disjoint_right.mp hW_L₁ hy₁L
      rw [mem_oddSupport] at hy₁W
      unfold minus; rw [hgf₁]; omega
    have htr := split_is_trade hg hup
    have hle_sum := split_exact_norm_le hup
    have ha_gap := first_gap hk htr.1 hplus_ne
    have hb_gap := first_gap hk htr.2 hminus_ne
    set M' : ℤ := (2 : ℤ) ^ (k - 1)
    have hboth : twiceVolume (plus u g) = 2 * M' ∨ twiceVolume (minus u g) = 2 * M' := by
      have ha2 : twiceVolume (plus u g) = 2 * M' ∨ 3 * M' ≤ twiceVolume (plus u g) := by
        omega
      have hb2 : twiceVolume (minus u g) = 2 * M' ∨ 3 * M' ≤ twiceVolume (minus u g) := by
        omega
      have hs' : twiceVolume (plus u g) + twiceVolume (minus u g) ≤ 2 * M' + 4 * ∑ x : Cube n, excess (g x) := by
        rw [hvol_g, hM2] at hle_sum; linarith
      omega
    have hchoose : ∃ (a b : Cube n → ℤ),
        ((a = plus u g ∧ b = minus u g) ∨ (a = minus u g ∧ b = plus u g)) ∧
        twiceVolume a = (2 : ℤ) ^ k ∧ (∃ x, b x ≠ 0) ∧
        a y₁ ≠ 0 ∧ a y₂ ≠ 0 := by
      have hp1 : plus u g y₁ ≠ 0 := by
        have hy₁W : y₁ ∉ W := Finset.disjoint_right.mp hW_L₁ hy₁L
        rw [mem_oddSupport] at hy₁W; unfold plus; rw [hgf₁]; omega
      have hm1 : minus u g y₁ ≠ 0 := by
        have hy₁W : y₁ ∉ W := Finset.disjoint_right.mp hW_L₁ hy₁L
        rw [mem_oddSupport] at hy₁W; unfold minus; rw [hgf₁]; omega
      have hp2 : plus u g y₂ ≠ 0 := by
        have hy₂W : y₂ ∉ W := Finset.disjoint_right.mp hW_L₂ hy₂L
        rw [mem_oddSupport] at hy₂W; unfold plus; rw [hgf₂]; omega
      have hm2 : minus u g y₂ ≠ 0 := by
        have hy₂W : y₂ ∉ W := Finset.disjoint_right.mp hW_L₂ hy₂L
        rw [mem_oddSupport] at hy₂W; unfold minus; rw [hgf₂]; omega
      rcases hboth with h | h
      · exact ⟨plus u g, minus u g, Or.inl ⟨rfl, rfl⟩, by rw [hM2, h], hminus_ne, hp1, hp2⟩
      · exact ⟨minus u g, plus u g, Or.inr ⟨rfl, rfl⟩, by rw [hM2, h], hplus_ne, hm1, hm2⟩
    obtain ⟨a, b, hab, ha_min, hb_ne, hay₁, hay₂⟩ := hchoose
    have ha_tr : IsTrade k a := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact htr.1
      · exact htr.2
    have ha_plane := minimal_trade_support_plane ha_tr ⟨y₁, hay₁⟩ ha_min
    have hAW_card : (support a ∩ W).card = 2 ^ (k - 1) := hall u a b hab hup ha_min hb_ne
    rcases ha_plane with ⟨xA, UA, hUA_dim, hmemA⟩
    have hinter_card_eq : ∀ (xi : Cube n) (Li : Finset (Cube n)),
        (∀ z : Cube n, z ∈ Li ↔ toZMod z - toZMod xi ∈ U) →
        (support a ∩ Li).Nonempty →
        (support a ∩ Li).card = 2 ^ Module.finrank (ZMod 2) ↥(UA ⊓ U) := by
      intro xi Li hLi hne
      obtain ⟨z₀, hz₀⟩ := hne
      rw [Finset.mem_inter, hmemA, hLi] at hz₀
      have hpl : IsAffinePlane n (Module.finrank (ZMod 2) ↥(UA ⊓ U)) (support a ∩ Li) := by
        refine ⟨z₀, UA ⊓ U, rfl, fun z => ?_⟩
        rw [Finset.mem_inter, hmemA, hLi, Submodule.mem_inf]
        have h1 : toZMod z - toZMod xA = (toZMod z - toZMod z₀) + (toZMod z₀ - toZMod xA) := by abel
        have h2 : toZMod z - toZMod xi = (toZMod z - toZMod z₀) + (toZMod z₀ - toZMod xi) := by abel
        rw [h1, h2]
        exact ⟨fun ⟨hA1, hL1⟩ => ⟨by simpa using UA.sub_mem hA1 hz₀.1, by simpa using U.sub_mem hL1 hz₀.2⟩,
          fun ⟨hA1, hL1⟩ => ⟨UA.add_mem hA1 hz₀.1, U.add_mem hL1 hz₀.2⟩⟩
      exact affine_plane_card hpl
    have hAW_ne : (support a ∩ W).Nonempty := Finset.card_pos.mp (by rw [hAW_card]; positivity)
    have hAL₁_ne : (support a ∩ L₁).Nonempty := ⟨y₁, Finset.mem_inter.mpr ⟨mem_support.mpr hay₁, hy₁L⟩⟩
    have hAL₂_ne : (support a ∩ L₂).Nonempty := ⟨y₂, Finset.mem_inter.mpr ⟨mem_support.mpr hay₂, hy₂L⟩⟩
    have hAL₁_card : (support a ∩ L₁).card = 2 ^ (k - 1) := by
      rw [hinter_card_eq x₁ L₁ (fun z => by simp [L₁]) hAL₁_ne,
        ← hinter_card_eq x₀ W hmemW hAW_ne, hAW_card]
    have hAL₂_card : (support a ∩ L₂).card = 2 ^ (k - 1) := by
      rw [hinter_card_eq x₂ L₂ (fun z => by simp [L₂]) hAL₂_ne,
        ← hinter_card_eq x₀ W hmemW hAW_ne, hAW_card]
    have hsub_union : (support a ∩ W) ∪ (support a ∩ L₁) ∪ (support a ∩ L₂) ⊆ support a := by
      intro z hz
      simp only [Finset.mem_union, Finset.mem_inter] at hz
      rcases hz with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
    have hd1 : Disjoint (support a ∩ W) (support a ∩ L₁) :=
      Finset.disjoint_of_subset_right Finset.inter_subset_right (Finset.disjoint_of_subset_left Finset.inter_subset_right hW_L₁)
    have hd2 : Disjoint ((support a ∩ W) ∪ (support a ∩ L₁)) (support a ∩ L₂) := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_of_subset_right Finset.inter_subset_right (Finset.disjoint_of_subset_left Finset.inter_subset_right hW_L₂),
        Finset.disjoint_of_subset_right Finset.inter_subset_right (Finset.disjoint_of_subset_left Finset.inter_subset_right hL₁_L₂)⟩
    have hcard_le := Finset.card_le_card hsub_union
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hAW_card, hAL₁_card, hAL₂_card,
      affine_plane_card ⟨xA, UA, hUA_dim, hmemA⟩] at hcard_le
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      nth_rw 1 [this, pow_succ]; ring
    have hpos : 0 < 2 ^ (k - 1) := by positivity
    omega
  -- From `hsingle_coset`, either `support g ⊆ W` or `∃ x₁ ∈ support g \ W, support g ⊆ W ∪ L₁`.
  by_cases hall_in_W : ∀ x, x ∈ support g → x ∈ W
  · -- Case 8.2a: support g ⊆ W
    obtain ⟨I, hI_card, hI_inj⟩ := affine_plane_exists_inj_proj ⟨x₀, U, hU_dim, hmemW⟩
    let g' : Cube I.card → ℤ := proj I g
    have hg' : IsTrade k g' := proj_is_trade I hg
    have hvol'_eq : twiceVolume g' = twiceVolume g := by
      apply proj_twiceVolume_eq_of_injOn I g
      intro x₁ hx₁ x₂ hx₂ heq
      exact hI_inj (hall_in_W x₁ hx₁) (hall_in_W x₂ hx₂) heq
    have hI_pos : 0 < I.card := by omega
    have hg'_str : IsTrade (I.card - 1) g' := by
      have : I.card - 1 ≤ k := by omega
      intro S a hS; exact hg' S a (by omega)
    -- Actually `g'` is `IsTrade k g'` on `Cube k`! Every point has `|g' y| = |g' 0|`:
    have hconst_abs : ∀ y : Cube I.card, |g' y| = |g' (fun _ => false)| := by
      intro y
      have h0_deg : WalshDegLe 0 (fun z => chi Finset.univ z * g' z) := by
        intro J hJ
        have hScard : (Finset.univ \ J).card < k := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
          omega
        rw [← trade_chi_sum_eq_zero hg' (I := Finset.univ \ J) hScard]
        refine Finset.sum_congr rfl fun z _ => ?_
        have : chi Finset.univ z * g' z * chi J z = g' z * (chi Finset.univ z * chi J z) := by ring
        rw [this, chi_mul_chi, show symmDiff Finset.univ J = Finset.univ \ J by ext; simp [Finset.mem_symmDiff]]
      have hexp_y := walsh_deg_le_expansion h0_deg y
      have hexp_0 := walsh_deg_le_expansion h0_deg (fun _ => false)
      have hpow_ne : (2 : ℤ) ^ I.card ≠ 0 := pow_ne_zero I.card (by norm_num)
      have hfilter_0 : Finset.univ.filter (fun J : Finset (Fin I.card) => J.card ≤ 0) = {∅} := by
        ext J; simp [Finset.card_eq_zero]
      rw [hfilter_0, Finset.sum_singleton, chi_empty, mul_one] at hexp_y hexp_0
      have hchi_sq_y := chi_sq (Finset.univ : Finset (Fin I.card)) y
      have hchi_sq_0 := chi_sq (Finset.univ : Finset (Fin I.card)) (fun _ => false)
      have hpm : g' y = g' (fun _ => false) ∨ g' y = - g' (fun _ => false) := by
        have heq_mul : (2 : ℤ) ^ I.card * (chi Finset.univ y * g' y) =
            (2 : ℤ) ^ I.card * (chi Finset.univ (fun _ : Fin I.card => false) * g' (fun _ => false)) :=
          hexp_y.trans hexp_0.symm
        have heq_f := mul_left_cancel₀ hpow_ne heq_mul
        have hcy : chi Finset.univ y = 1 ∨ chi Finset.univ y = -1 := by
          exact int_sq_eq_one (chi_sq (Finset.univ : Finset (Fin I.card)) y)
        have hc0 : chi Finset.univ (fun _ : Fin I.card => false) = 1 := by
          simp [chi, bitSign]
        rw [hc0, one_mul] at heq_f
        rcases hcy with h | h
        · left; rw [h] at heq_f; omega
        · right; rw [h] at heq_f; omega
      rcases hpm with h | h <;> rw [h] <;> simp
    have hvol_const : twiceVolume g' = (2 : ℤ) ^ k * |g' (fun _ => false)| := by
      unfold twiceVolume
      simp_rw [hconst_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rw [show (2:ℤ) ^ I.card = 2^k by rw [hI_card]]
    have hmin_g := trade_minimum hg hn
    have hc_eq1 : |g' (fun _ => false)| = 1 := by
      rw [hvol'_eq] at hvol_const
      set c := |g' (fun _ => false)|
      have hpos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
      nlinarith
    refine ⟨k - 1, by omega, ?_⟩
    have hpow : (2 : ℤ) ^ k = 2 * ((2 : ℤ) ^ k - (2 : ℤ) ^ (k - 1)) := by
      linarith
    rw [← hvol'_eq, hvol_const, hc_eq1, mul_one]
    exact hpow




  · -- Case 8.2b: ∃ x₁ ∈ support g \ W, support g ⊆ W ∪ L₁
    push_neg at hall_in_W
    obtain ⟨x₁, hx₁s, hx₁W⟩ := hall_in_W
    let L₁ := Finset.univ.filter (fun x : Cube n => toZMod x - toZMod x₁ ∈ U)
    have hsupp_sub : ∀ x, x ∈ support g → x ∈ W ∪ L₁ := by
      intro x hxs
      rw [Finset.mem_union]
      by_cases hxW : x ∈ W
      · exact Or.inl hxW
      · right
        simp only [L₁, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hsingle_coset x x₁ hxs hxW hx₁s hx₁W
    have hP_plane := affine_plane_union_coset (L := L₁) (x₁ := x₁) hU_dim hmemW (fun x => by simp [L₁]) hx₁W
    obtain ⟨I, hI_card, hI_inj⟩ := affine_plane_exists_inj_proj hP_plane
    let g' : Cube I.card → ℤ := proj I g
    have hg' : IsTrade k g' := proj_is_trade I hg
    have hvol'_eq : twiceVolume g' = twiceVolume g := by
      apply proj_twiceVolume_eq_of_injOn I g
      intro x₁' hx₁' x₂' hx₂' heq
      exact hI_inj (hsupp_sub x₁' hx₁') (hsupp_sub x₂' hx₂') heq
    have hg'_k : IsTrade (I.card - 1) g' := by
      intro S a hS; exact hg' S a (by omega)
    have hI_pos : 0 < I.card := by omega
    obtain ⟨hdeg, a₀, a, hlin, heven⟩ := walsh_deg1_proj_linear hI_pos hg'_k
    have hsum_abs_eq : ∑ z : Cube I.card, |a₀ + ∑ i : Fin I.card, a i * bitSign (z i)| = 2 * twiceVolume g := by
      rw [← hvol'_eq]
      unfold twiceVolume
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← hlin z]
      have hchi_pm : chi Finset.univ z = 1 ∨ chi Finset.univ z = -1 :=
        int_sq_eq_one (chi_sq (Finset.univ : Finset (Fin I.card)) z)
      rcases hchi_pm with h | h
      · simp [h, abs_mul]
      · simp [h, abs_mul]
    have hlt_bound : ∑ z : Cube I.card, |a₀ + ∑ i : Fin I.card, a i * bitSign (z i)| < 2 * (2 : ℤ) ^ I.card := by
      rw [hsum_abs_eq, hI_card, pow_succ]
      linarith
    obtain ⟨ha0_le, ha_le⟩ := sign_sum_coeff_bound a₀ a hlt_bound
    have ha0_vals : a₀ = 0 ∨ a₀ = 1 ∨ a₀ = -1 := by have := abs_le.mp ha0_le; omega
    have ha_vals : ∀ i : Fin I.card, a i = 0 ∨ a i = 1 ∨ a i = -1 := fun i => by have := abs_le.mp (ha_le i); omega
    let S := Finset.univ.filter (fun i : Fin I.card => a i ≠ 0)
    let q := S.card + (if a₀ = 0 then 0 else 1)
    have hq_formula : 4 * twiceVolume g = (2 : ℤ) ^ (k + 2 - q) * signAbsSum q := by
      have h1 := linear_form_sum_eq_signAbsSum a₀ a ha0_vals ha_vals
      change 2 * ∑ z : Cube I.card, |a₀ + ∑ i : Fin I.card, a i * bitSign (z i)| =
        (2 : ℤ) ^ (I.card + 1 - q) * signAbsSum q at h1
      rw [hsum_abs_eq, hI_card] at h1
      have : k + 1 + 1 - q = k + 2 - q := by omega
      rw [this] at h1
      linarith
    have hq_even : Even q := by
      -- sum of a₀ + ∑ a i is even, and each nonzero term is ±1 (odd)
      have hsum_mod : (a₀ + ∑ i : Fin I.card, a i) % 2 = 0 := by
        obtain ⟨m, hm⟩ := heven; omega
      have hmod_a0 : a₀ % 2 = if a₀ = 0 then 0 else 1 := by
        rcases ha0_vals with h | h | h <;> simp [h]
      have hmod_sum : (∑ i : Fin I.card, a i) % 2 = (S.card : ℤ) % 2 := by
        rw [Finset.sum_int_mod]
        have h1 : (∑ i : Fin I.card, a i % 2) % 2 =
            (∑ i : Fin I.card, if a i ≠ 0 then (1 : ℤ) else 0) % 2 := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases ha_vals i with h | h | h <;> simp [h]
        rw [h1, ← Finset.sum_filter]
        simp [S]
      have hq_mod : (q : ℤ) % 2 = 0 := by
        have : (q : ℤ) = (S.card : ℤ) + (if a₀ = 0 then 0 else 1) := by by_cases h0 : a₀ = 0 <;> simp [q,h0]
        omega
      exact Nat.even_iff.mpr (by omega)
    have hq_pos : 0 < q := by
      by_contra hq0
      have hq_eq0 : q = 0 := by omega
      rw [hq_eq0] at hq_formula
      have h0 : signAbsSum 0 = 0 := by simp [signAbsSum]
      rw [h0, mul_zero] at hq_formula
      have hmin := trade_minimum hg hn
      have hpos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
      omega
    have hq_le_k2 : q ≤ k + 2 := by
      have h1 : S.card ≤ I.card := by simpa using Finset.card_le_univ S
      dsimp [q]
      split_ifs <;> omega
    have hq_lt_8 : q < 8 := by
      by_contra hge8
      push_neg at hge8
      have hmono := signAbsSum_mono hge8
      rw [signAbsSum_eight] at hmono
      have h1 : (2 : ℤ) ^ (k + 2 - q) * ((2 : ℤ) ^ (q - 8) * 560) ≤ (2 : ℤ) ^ (k + 2 - q) * signAbsSum q :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
      have hpow_combine : (2 : ℤ) ^ (k + 2 - q) * ((2 : ℤ) ^ (q - 8) * 560) =
          (2 : ℤ) ^ (k - 6) * 560 := by
        have : (k + 2 - q) + (q - 8) = k - 6 := by omega
        rw [← mul_assoc, ← pow_add, this]
      have hpow_k : (2 : ℤ) ^ k = (2 : ℤ) ^ (k - 6) * 64 := by
        have hk6 : 6 ≤ k := by omega
        have : k = (k - 6) + 6 := by omega
        conv_lhs => rw [this, pow_add]
        norm_num
      rw [hpow_combine, ← hq_formula] at h1
      rw [hpow_k] at hlt
      have hpos : (0 : ℤ) < (2 : ℤ) ^ (k - 6) := by positivity
      nlinarith
    have hq_cases : q = 2 ∨ q = 4 ∨ q = 6 := by
      obtain ⟨m, hm⟩ := hq_even
      omega
    rcases hq_cases with hq2 | hq4 | hq6
    · rw [hq2, signAbsSum_two] at hq_formula
      have hpow : (2 : ℤ) ^ (k + 2 - 2) = (2 : ℤ) ^ k := by congr 1 <;> omega
      rw [hpow] at hq_formula
      refine ⟨k - 1, by omega, ?_⟩
      have hk1 : k = (k - 1) + 1 := by omega
      have hpow2 : (2 : ℤ) ^ k = 2^(k-1)*2 := by nth_rw 1 [hk1]; rw [pow_succ]
      omega
    · rw [hq4, signAbsSum_four] at hq_formula
      have hk2 : 2 ≤ k := by omega
      have hpow : (2 : ℤ) ^ (k + 2 - 4) = (2 : ℤ) ^ (k - 2) := by congr 1 <;> omega
      rw [hpow] at hq_formula
      refine ⟨k - 2, by omega, ?_⟩
      have hk_eq : k = (k - 2) + 2 := by omega
      conv_rhs => rw [hk_eq, pow_add]
      norm_num at hq_formula ⊢
      omega
    · rw [hq6, signAbsSum_six] at hq_formula
      have hk4 : 4 ≤ k := by omega
      have hpow : (2 : ℤ) ^ (k + 2 - 6) = (2 : ℤ) ^ (k - 4) := by congr 1 <;> omega
      rw [hpow] at hq_formula
      refine ⟨k - 4, by omega, ?_⟩
      have hk_eq : k = (k - 4) + 4 := by omega
      conv_rhs => rw [hk_eq, pow_add]
      norm_num at hq_formula ⊢
      omega

end Subsection8_2


section MainMinimalW

theorem minimalW_spectrum {n k : ℕ} {g : Cube n → ℤ}
    (hk : 0 < k) (hkn : k ≤ n) (hg : IsTrade k g) (hn : ∃ x, g x ≠ 0)
    (hlt : twiceVolume g < 2 * (2 : ℤ) ^ k)
    (hW : IsAffinePlane n k (oddSupport g)) :
    ∃ j : ℕ, j < k ∧ twiceVolume g = 2 * ((2 : ℤ) ^ k - (2 : ℤ) ^ j) := by
  by_cases hsplit : ∃ (u : Cube n) (a b : Cube n → ℤ),
      ((a = plus u g ∧ b = minus u g) ∨ (a = minus u g ∧ b = plus u g)) ∧
      OddPeriod u g ∧ twiceVolume a = (2 : ℤ) ^ k ∧ (∃ x, b x ≠ 0) ∧
      (support a ∩ oddSupport g).card < 2 ^ (k - 1)
  · obtain ⟨u, a, b, hab, hup, ha_min, hb_ne, hinter_lt⟩ := hsplit
    exact minimalW_subcase_lt_M hk hkn hg hlt hW hab hup ha_min hb_ne hinter_lt
  · push_neg at hsplit
    refine minimalW_subcase_eq_M hk hkn hg hn hlt hW ?_
    intro u a b hab hup ha_min hb_ne
    have hge : 2 ^ (k - 1) ≤ (support a ∩ oddSupport g).card :=
      hsplit u a b hab hup ha_min hb_ne
    have hle : (support a ∩ oddSupport g).card ≤ 2 ^ (k - 1) := by
      by_contra hgt
      push_neg at hgt
      have htr := split_is_trade hg hup
      have ha_tr : IsTrade k a := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact htr.1
        · exact htr.2
      have hb_tr : IsTrade k b := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact htr.2
        · exact htr.1
      have ha_ne : ∃ x, a x ≠ 0 := by
        by_contra hnone; push_neg at hnone
        have h0 : twiceVolume a = 0 := by unfold twiceVolume; simp [hnone]
        have hpos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
        omega
      have ha_plane := minimal_trade_support_plane ha_tr ha_ne ha_min
      have hne_inter : (support a ∩ oddSupport g).Nonempty :=
        Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hgt)
      obtain ⟨r, -, -, hr_plane⟩ := affine_plane_inter ha_plane hW hne_inter
      have hr_card := affine_plane_card hr_plane
      have hr_le : r ≤ k := by
        have h1 : (support a ∩ oddSupport g).card ≤ (support a).card := Finset.card_le_card Finset.inter_subset_left
        rw [hr_card, affine_plane_card ha_plane] at h1
        exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
      have hr_eq : r = k := by
        by_contra hne
        have : r ≤ k - 1 := by omega
        have : 2 ^ r ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) this
        omega
      have hAW_eq : support a = oddSupport g := by
        have hc1 : (support a ∩ oddSupport g).card = (support a).card := by
          rw [hr_card, hr_eq, affine_plane_card ha_plane]
        have hc2 : (support a ∩ oddSupport g).card = (oddSupport g).card := by
          rw [hr_card, hr_eq, affine_plane_card hW]
        have hsub1 : support a ⊆ oddSupport g := by
          have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc1.ge
          rw [← heq]
          exact Finset.inter_subset_right
        exact Finset.eq_of_subset_of_card_le hsub1 (by rw [affine_plane_card ha_plane, affine_plane_card hW])
      obtain ⟨_, _, _, _, ha_val, _, _⟩ := minimal_trade_exists_basis ha_tr ha_ne ha_min
      have hg_sum : ∀ x, g x = a x + b x := fun x => by
        have h1 := (split_reconstruction _ _ (hup x)).1
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1.symm
        · rw [add_comm]; exact h1.symm
      have hb_even : ∀ x, b x % 2 = 0 := by
        intro x
        have hmem : x ∈ support a ↔ x ∈ oddSupport g := by rw [hAW_eq]
        rw [mem_support, mem_oddSupport] at hmem
        have := hg_sum x
        rcases ha_val x with h0 | h1 | hm1 <;> omega
      let b2 : Cube n → ℤ := fun x => b x / 2
      have hb2_eq : ∀ x, b x = b2 x + b2 x := fun x => by have := hb_even x; dsimp [b2]; omega
      have hb2_tr : IsTrade k b2 := by
        intro S s hs
        have h' := hb_tr S s hs
        simp only [hb2_eq, Finset.sum_add_distrib] at h'
        omega
      obtain ⟨xb, hxb⟩ := hb_ne
      have hb2_ne : ∃ x, b2 x ≠ 0 := ⟨xb, by have := hb2_eq xb; omega⟩
      have hmin_b2 := trade_minimum hb2_tr hb2_ne
      have hvol_b_ge : 2 * (2 : ℤ) ^ k ≤ twiceVolume b := by
        have heq : twiceVolume b = twiceVolume b2 + twiceVolume b2 := by
          unfold twiceVolume; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hb2_eq x]; simp only [abs_eq_max_neg, max_def]; split_ifs <;> omega
        omega
      have hle_split := split_exact_norm_le hup
      have hE_nonneg : 0 ≤ ∑ x : Cube n, excess (g x) :=
        Finset.sum_nonneg fun x _ => by unfold excess ab; split_ifs <;> omega
      have hvol_g : twiceVolume g = (2 : ℤ) ^ k + 2 * ∑ x : Cube n, excess (g x) := by
        rw [twiceVolume_eq_odd_plus_excess, affine_plane_card hW]; push_cast; rfl
      have hsum_ab : twiceVolume a + twiceVolume b = twiceVolume (plus u g) + twiceVolume (minus u g) := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact add_comm _ _
      omega
    exact le_antisymm hle hge

end MainMinimalW

#print axioms minimalW_spectrum
#print axioms exists_inj_coords_of_submodule
#print axioms affine_plane_exists_inj_proj
#print axioms affine_plane_same_dir_eq_or_disjoint
#print axioms affine_plane_union_coset
#print axioms sign_sum_coeff_bound
#print axioms signAbsSum_step
#print axioms signAbsSum_mono
#print axioms signAbsSum_eq_binom
#print axioms signAbsSum_two
#print axioms signAbsSum_four
#print axioms signAbsSum_six
#print axioms signAbsSum_eight
#print axioms minimalW_subcase_lt_M
#print axioms walsh_deg1_proj_linear
#print axioms linear_form_sum_eq_signAbsSum
#print axioms minimalW_subcase_eq_M
end GapsVerification
