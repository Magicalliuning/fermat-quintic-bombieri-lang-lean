import Mathoverflow484861

/-!
# Formal audit of `Mathoverflow484861` (`B08`)
-/

example : Mathoverflow484861.FermatQuinticStatement :=
  Mathoverflow484861.fermat_quintic_ratPoints_not_dense

example : Mathoverflow484861.EqualSumsStatement :=
  Mathoverflow484861.fermat_quintic_ratPoints_not_dense.variants.equalSums

/--
info: 'Mathoverflow484861.fermat_quintic_ratPoints_not_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow484861.fermat_quintic_ratPoints_not_dense

/--
info: 'Mathoverflow484861.fermat_quintic_ratPoints_not_dense.variants.equalSums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow484861.fermat_quintic_ratPoints_not_dense.variants.equalSums
