import Creance

/-! What the main theorems rest on: Lean's three standard axioms and nothing else. -/

/-- info: 'Creance.coin_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Creance.coin_forever

/-- info: 'Creance.line_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Creance.line_holds

/-- info: 'Creance.line_seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Creance.line_seen

/-- info: 'Creance.fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Creance.fresh
