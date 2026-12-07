import NexusPit
/-!
NX-097: full signatures of the three main theorems, with fully qualified names, and their axioms.
Run: `lake env lean verify/NX097/Signatures.lean`. It changes no source file.
-/
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option pp.proofs false

#check @NexusPit.Formula.representation_hardness_set
#check @NexusPit.Formula.pitStd_correct
#check @NexusPit.Formula.readK_iff_kStd

#print axioms NexusPit.Formula.representation_hardness_set
#print axioms NexusPit.Formula.pitStd_correct
#print axioms NexusPit.Formula.readK_iff_kStd

-- Definitions the statements depend on (the trusted base; read by hand)
#print NexusPit.Formula.pitStd
#print NexusPit.Formula.kStd
#print NexusPit.Formula.NK
#print NexusPit.Formula.NonzeroAtZero
#print NexusPit.Formula.ReadK
