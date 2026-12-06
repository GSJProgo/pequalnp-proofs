import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_1928 : (∀ (ω ζ : ℂ), ω^2 + ω + 1 = 0 → IsPrimitiveRoot ζ 5 →
  let V := Fin 4 → Fin 5 → ℂ
  let a : Fin 4 → ℂ := ![0,1,ω,ω^2]
  let b : Fin 4 → ℂ := ![0,1,ω^2,ω]
  let mode := fun (v : Fin 4 → ℂ) (k : ℕ) (i : Fin 4) (j : Fin 5) =>
    v i * ζ^(k*j.val)
  let family := fun (A B C D : ℂ) (i : Fin 4) (j : Fin 5) =>
    A*mode a 1 i j + B*mode a 4 i j + C*mode b 2 i j + D*mode b 3 i j
  let X : V := family 1 0 1 1
  let Y : V := family 0 1 1 (-1)
  let level := fun (W : V) =>
    (∑ f ∈ (Finset.univ : Finset (Fin 4 → Fin 5)).filter Function.Injective,
      ∏ i : Fin 4, (1 + W i (f i))) = 120
  ∀ Z : V, (∀ i, ∑ j, Z i j = 0) → (∀ j, ∑ i, Z i j = 0) →
    ((∀ s t u : ℂ, level (fun i j => s*X i j + t*Y i j + u*Z i j)) ↔
      ∃ A B C D : ℂ, Z = family A B C D)) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
