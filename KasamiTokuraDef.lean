module

public import ReedMuller

@[expose] public section

/-!
# Classical Kasami-Tokura Classification Statement (Stage A Interface)

This module states the classical Kasami-Tokura theorem for binary Reed-Muller
codes `RM (n - k) n` of weight `< 2^{k+1}`, in the form used in Section 4.1
of Blinkova (2026) (and Ghorbani-Kamali-Khosrovshahi-Krotov 2020, Lemma 13).

This file defines the explicit strengthened interface. Its type B branch
specifies the containing affine plane, exact weight, and full translation-period
subspace with the stated dimension; it does not itself specify the quadratic
representation. The theorem `kasami_tokura` in KTInduction proves this interface,
and `kasami_tokura_normal_form` in KTNormal gives the coordinate normal form.
The definition itself is not a proof or an added axiom.
-/

namespace GapsVerification

def KasamiTokuraStatement : Prop :=
  ∀ (n k : ℕ) (W : Finset (Cube n)),
    0 < k → k ≤ n →
    InRM (n - k) n W → W.Nonempty → W.card < 2 ^ (k + 1) →
    -- Case 1: Minimal weight (affine k-plane)
    IsAffinePlane n k W ∨
    -- Case 2: Type A (symmetric difference of two affine k-planes)
    (∃ (A B : Finset (Cube n)) (μ : ℕ),
      2 ≤ μ ∧ μ ≤ k ∧ μ ≤ n - k ∧
      IsAffinePlane n k A ∧ IsAffinePlane n k B ∧
      (A ∩ B).Nonempty ∧ (A ∩ B).card = 2 ^ (k - μ) ∧
      W = symmDiff A B) ∨
    -- Case 3: Type B (support in an affine (k+2)-plane, exact weight,
    -- and its full translation-period subspace of dimension k+2−2ν).
    -- The explicit quadratic representation is stated in kasami_tokura_normal_form.
    (2 ≤ n - k ∧ 4 ≤ k ∧
      ∃ (ν : ℕ) (P : Finset (Cube n))
        (H : Submodule (ZMod 2) (Fin n → ZMod 2)),
        3 ≤ ν ∧ 2 * ν ≤ k + 2 ∧
        IsAffinePlane n (k + 2) P ∧ W ⊆ P ∧
        W.card = 2 ^ (k + 1) - 2 ^ (k + 1 - ν) ∧
        submoduleFinrank n H = k + 2 - 2 * ν ∧
        (∀ u : Cube n, (∀ x : Cube n, x ∈ W ↔ flip u x ∈ W) ↔ toZMod u ∈ H))

end GapsVerification
