import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_14291 : (let q3 : ZMod 3 → ZMod 3 → ZMod 3 := fun a b => a * a + a * b + b * b - 1;
∀ a b : ZMod 3,
  (a - b) * (a - b) = a * a + a * b + b * b ∧
  (q3 a b = 0 ↔ a ≠ b) ∧
  a * q3 a b = a * b * (a + b) ∧
  (a ≠ b → a * b * (a + b) = 0 ∧ (a - b) * (a - b) = 1)) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
