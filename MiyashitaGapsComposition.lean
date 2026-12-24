module

public import GapsLink
public import RMFinish

@[expose] public section

namespace Miyashita
theorem gaps_unconditional (m t V : ℕ)
    (ht : 1 ≤ t) (hV : 0 < V) (hsmall : V < 2^(t+1))
    (hs : StabilityChangeExists m t V) :
    ∃ j ≤ t, V = 2^(t+1) - 2^j :=
  gaps_cp43_transfer GapsVerification.gaps_theorem m t V ht hV hsmall hs
end Miyashita
