import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160334_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [5, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160334_aux

theorem PEqualNP.Outside.L_meta_160334 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18431205775385821184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_160334_aux.C0, PEqualNP.Outside.L_meta_160334_aux.fan, by decide, by decide +kernel⟩
