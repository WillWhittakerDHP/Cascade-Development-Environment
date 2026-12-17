import Research.Representatives.Core
import Research.Representatives.Examples
import Research.Representatives.DisjointUnion
import Research.Representatives.Pooling

/-! Axiom report for the main declarations of the Representatives library. -/

open Cascade.Research.Representatives

#print axioms decides_of_certifiedLe_jointUpTo
#print axioms decides_of_certified_joint
#print axioms decides_iff_sound_certifiedLe_self
#print axioms empty_family_boundary
#print axioms pairDirected_of_decides
#print axioms nonempty_of_decides
#print axioms jointList_of_pairDirected
#print axioms joint_of_pairDirected
#print axioms member_decides_iff
#print axioms exists_greatest_profile
#print axioms exists_member_decides_iff
#print axioms decides_insert_iff
#print axioms poss_of_decides
#print axioms poss_inter_iff
#print axioms member_decides_inter
#print axioms Nat.member_vs_constructed
#print axioms Nat.true_decides
#print axioms Nat.true_certifiedLe_one
#print axioms Subsets.continuation_not_determined
#print axioms DisjointUnion.union_certified
#print axioms DisjointUnion.exists_of_union'
#print axioms DisjointUnion.union_decides_iff'
#print axioms Pooling.edges_of_csteps
#print axioms Pooling.pool_exact_of_jointUpTo
#print axioms Pooling.union_exact_one'
#print axioms Pooling.union_exact_le'
#print axioms Pooling.pool_exact_of_directed
#print axioms Pooling.pool_exact_routeW_of_directed
#print axioms Pooling.same_walk_of_le_one
#print axioms Pooling.Through.pooled_walk
#print axioms Pooling.Through.no_member_has_pooled_walk
#print axioms Pooling.Through.member_walk
#print axioms Pooling.Through.endpoint_decided
#print axioms Pooling.Through.viaU_not_decided
