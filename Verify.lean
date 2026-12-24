import Theorem12

/- Check that the final theorem has exactly the stated type without model parameters. -/
universe u
example : LongCycles.Theorem12.{u} := LongCycles.theorem12

#print LongCycles.Theorem12
#print LongCycles.Profile
#print LongCycles.Slopes
#print LongCycles.Both
#check LongCycles.theorem12

/-- info: 'LongCycles.theorem12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LongCycles.theorem12

#print axioms LongCycles.theorem12
