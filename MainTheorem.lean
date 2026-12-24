module

public import MinimalW
public import Reachability

@[expose] public section

namespace GapsVerification
open scoped BigOperators

section MainTheorem

theorem gaps_theorem_conditional (hKT : KasamiTokuraStatement) : GapsStatement := by
  intro n k g hk hg hn hlt
  have hkn : k ≤ n := trade_dim_le hg hn
  have hW_ne : (oddSupport g).Nonempty := by
    obtain ⟨x, hx⟩ := odd_support_nonempty hg hn hlt
    exact ⟨x, mem_oddSupport.mpr hx⟩
  have hW_rm : InRM (n - k) n (oddSupport g) := oddSupport_in_RM hg hkn
  have hE_nonneg : 0 ≤ ∑ x : Cube n, excess (g x) :=
    Finset.sum_nonneg fun x _ => by unfold excess ab; split_ifs <;> omega
  have hW_lt : (oddSupport g).card < 2 ^ (k + 1) := by
    have h1 := twiceVolume_eq_odd_plus_excess g
    have h2 : ((oddSupport g).card : ℤ) < (2 : ℤ) ^ (k + 1) := by
      rw [pow_succ]; omega
    exact_mod_cast h2
  rcases hKT n k (oddSupport g) hk hkn hW_rm hW_ne hW_lt with
    hMin | ⟨A, B, μ, hμ2, hμk, _, hA, hB, hAB_ne, hAB_card, hW_eq⟩ |
    ⟨h2nk, hk4, ν, P, H, hν3, h2ν, hP, hWP, hW_card, hH_dim, hH_per⟩
  · exact minimalW_spectrum hk hkn hg hn hlt hMin
  · exact typeA_spectrum hk hg hlt hμ2 hμk hA hB hAB_ne hAB_card hW_eq
  · have hkn2 : k + 2 ≤ n := by omega
    obtain ⟨I, hI_card, hI_inj⟩ := affine_plane_exists_inj_proj hP
    obtain ⟨_, hvol⟩ := typeB_spectrum hk4 hkn2 hg hlt hν3 h2ν hP hWP hW_card hI_card hI_inj hH_dim hH_per
    exact ⟨k - 4, by omega, hvol⟩

end MainTheorem

#print axioms gaps_theorem_conditional
end GapsVerification
