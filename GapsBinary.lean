module

public import MainTheorem
public import RMWeights

@[expose] public section

namespace GapsVerification

section
variable {n k : ℕ} {g : Cube n → ℤ}

theorem odd_weight_spectrum (hk : 0 < k) (hg : IsTrade k g) (hn : ∃ x, g x ≠ 0)
    (hlt : twiceVolume g < 2 * (2 : ℤ)^k) :
    ∃ j < k, ((oddSupport g).card : ℤ) = 2 * ((2:ℤ)^k - 2^j) := by
  have hkn := trade_dim_le hg hn
  obtain ⟨x,hx⟩ := odd_support_nonempty hg hn hlt
  have he : 0 ≤ ∑ x, excess (g x) :=
    Finset.sum_nonneg fun x _ => by unfold excess ab; split_ifs <;> omega
  have hv := twiceVolume_eq_odd_plus_excess g
  have hw : (oddSupport g).card < 2^(k+1) := by
    have hz : ((oddSupport g).card : ℤ) < (2:ℤ)^(k+1) := by rw [pow_succ]; omega
    exact_mod_cast hz
  obtain ⟨j,hj,e⟩ := rm_small_weight_even hk hkn ⟨x,mem_oddSupport.mpr hx⟩ (oddSupport_in_RM hg hkn) hw
  refine ⟨j,hj,?_⟩
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hj.le
  rw [e,Nat.cast_mul,Nat.cast_sub hle]; push_cast; rfl

theorem gaps_no_repeats (hk : 0 < k) (hg : IsTrade k g) (hn : ∃ x, g x ≠ 0)
    (hlt : twiceVolume g < 2 * (2 : ℤ)^k)
    (hs : ∀ x, g x = 0 ∨ g x = 1 ∨ g x = -1) :
    ∃ j < k, twiceVolume g = 2 * ((2:ℤ)^k - 2^j) := by
  obtain ⟨j,hj,e⟩ := odd_weight_spectrum hk hg hn hlt
  have he : (∑ x, excess (g x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rcases hs x with h|h|h <;> rw [h] <;> decide
  refine ⟨j,hj,?_⟩
  rw [twiceVolume_eq_odd_plus_excess,e,he]; ring

lemma gaps_split_nonminimal {j : ℕ} (hj : j+2 ≤ k) (hg : IsTrade k g)
    (hlt : twiceVolume g < 2 * (2 : ℤ)^k)
    (hw : ((oddSupport g).card : ℤ) = 2 * ((2:ℤ)^k - 2^j))
    (u : Cube n) (hop : OddPeriod u g)
    (hp : ∃ x, plus u g x ≠ 0) (hm : ∃ x, minus u g x ≠ 0) :
    ∃ i < k, twiceVolume g = 2 * ((2:ℤ)^k - 2^i) := by
  have hk : 0 < k := by omega
  have htr := split_is_trade hg hop
  have hvol := twiceVolume_eq_odd_plus_excess g
  have hsum := split_exact_norm_le hop
  have hle : 4 * (2:ℤ)^j ≤ 2^k := by
    have e : (2:ℤ)^(j+2) ≤ 2^k := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hj
    rw [pow_add] at e
    linarith
  have ha := first_gap hk htr.1 hp
  have hb := first_gap hk htr.2 hm
  have h₁ : twiceVolume (plus u g) = (2:ℤ)^k := by omega
  have h₂ : twiceVolume (minus u g) = (2:ℤ)^k := by omega
  obtain ⟨_,_,_,_,hpa,_,_⟩ := minimal_trade_exists_basis htr.1 hp h₁
  obtain ⟨_,_,_,_,hmb,_,_⟩ := minimal_trade_exists_basis htr.2 hm h₂
  have hA := minimal_trade_support_plane htr.1 hp h₁
  have hB := minimal_trade_support_plane htr.2 hm h₂
  have hw' : oddSupport g = symmDiff (support (plus u g)) (support (minus u g)) := by
    have e : (fun x => plus u g x + minus u g x) = g :=
      funext fun x => (split_reconstruction _ _ (hop x)).1
    exact (congrArg (@oddSupport n) e.symm).trans (oddSupport_add_of_minimal hpa hmb)
  have hc := symmDiff_card_eq (support (plus u g)) (support (minus u g))
  rw [←hw',affine_plane_card hA,affine_plane_card hB] at hc
  have he : (support (plus u g) ∩ support (minus u g)).card = 2^j := by
    zify at hc
    have : ((support (plus u g) ∩ support (minus u g)).card : ℤ) = 2^j := by omega
    exact_mod_cast this
  have hn : (support (plus u g) ∩ support (minus u g)).Nonempty :=
    Finset.card_pos.mp (by rw [he]; positivity)
  exact typeA_spectrum hk hg hlt (μ := k-j) (by omega) (by omega) hA hB hn
    (by rw [he, Nat.sub_sub_self (show j ≤ k by omega)]) hw'

theorem gaps_large_period {j : ℕ} (hj : j+2 ≤ k) (hg : IsTrade k g)
    (hlt : twiceVolume g < 2 * (2 : ℤ)^k)
    (hw : ((oddSupport g).card : ℤ) = 2 * ((2:ℤ)^k - 2^j))
    (H : Submodule (ZMod 2) (RMVec n)) (hd : j-1 ≤ Module.finrank (ZMod 2) H)
    (hp : ∀ u, toZMod u ∈ H → ∀ x, x ∈ oddSupport g ↔ flip u x ∈ oddSupport g) :
    ∃ i < k, twiceVolume g = 2 * ((2:ℤ)^k - 2^i) := by
  by_cases hs : ∃ u, toZMod u ∈ H ∧ (∃ x, plus u g x ≠ 0) ∧ (∃ x, minus u g x ≠ 0)
  · obtain ⟨u,hu,ha,hb⟩ := hs
    exact gaps_split_nonminimal hj hg hlt hw u (oddPeriod_of_oddSupport_period (hp u hu)) ha hb
  push Not at hs
  have hdvd := period_divisibility (g := g) H fun u hu =>
    ⟨oddPeriod_of_oddSupport_period (hp u hu), by
      by_cases h : ∃ x, plus u g x ≠ 0
      · exact Or.inr (hs u hu h)
      · push Not at h; exact Or.inl h⟩
  have he := (pow_dvd_pow (2:ℤ) hd).trans hdvd
  let E := ∑ x, excess (g x)
  have he0 : 0 ≤ E := Finset.sum_nonneg fun x _ => by unfold excess ab; split_ifs <;> omega
  have hvol : twiceVolume g = 2*((2:ℤ)^k-2^j) + 2*E :=
    (twiceVolume_eq_odd_plus_excess g).trans (by rw [hw])
  by_cases hz : E = 0
  · exact ⟨j,by omega,by omega⟩
  have hj0 : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega,pow_zero] at hvol
    omega
  have hpow : (2:ℤ)^j = 2^(j-1)*2 := by nth_rw 1 [show j=j-1+1 by omega]; rw [pow_succ]
  change (2:ℤ)^(j-1) ∣ E at he
  obtain ⟨m,he⟩ := he
  have hm : m = 1 := by
    have hpos : (0:ℤ) < 2^(j-1) := by positivity
    have low : 0 < m := pos_of_mul_pos_right (by omega : 0 < (2:ℤ)^(j-1) * m) hpos.le
    have high : m < 2 := (mul_lt_mul_iff_right₀ hpos).mp (by omega)
    omega
  rw [hm,mul_one] at he
  exact ⟨j-1,by omega,by omega⟩
end

-- AXIOMS
#print axioms odd_weight_spectrum
#print axioms gaps_no_repeats
#print axioms gaps_split_nonminimal
#print axioms gaps_large_period
end GapsVerification
