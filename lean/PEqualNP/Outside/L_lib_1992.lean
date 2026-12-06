import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_1992 : (∀ (a : Fin 4 → ℂ) (v : Fin 5 → ℂ),
  a ≠ 0 → v ≠ 0 → a 0 = 0 → (∑ i, a i) = 0 → (∑ j, v j) = 0 →
  let X := fun (i : Fin 4) (j : Fin 5) => a i * v j
  let C := fun (j : Fin 5) =>
    ((Finset.univ : Finset (Fin 4 ↪ Fin 5)).filter (fun f => f 0 = j)).sum
      (fun f => (Finset.univ.erase (0 : Fin 4)).prod (fun i => X i (f i)))
  ((∑ i, ∑ j, (X i j)^2) = 0 ∧ (∑ i, ∑ j, (X i j)^3) = 0 ∧
    (∀ j k, C j = C k)) ↔
    (((Finset.univ : Finset (Fin 4)).filter (fun i => a i ≠ 0)).card = 2 ∧
      (∑ j, (v j)^2) = 0) ∨
    (((Finset.univ : Finset (Fin 5)).filter (fun j => v j ≠ 0)).card = 2 ∧
      (∑ i, (a i)^2) = 0)) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
