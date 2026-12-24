module

public import KTSharp

@[expose] public section
namespace GapsVerification

theorem rm_full_differences : RMFullDifferences := by
  intro n k j W _ hjk hk hm hw hd hpos
  exact kt_full_low_rank hjk hk hm hw (Nat.lt_of_succ_lt hd) hpos

theorem rm_thin_geometry : RMThinGeometry := rm_thin_induction rm_full_differences

theorem gaps_theorem : GapsStatement := gaps_from_full_differences rm_full_differences

-- AXIOMS
#print axioms rm_full_differences
#print axioms rm_thin_geometry
#print axioms gaps_theorem
end GapsVerification
