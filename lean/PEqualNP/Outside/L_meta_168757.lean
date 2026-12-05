import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168757_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [3]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168757_aux

theorem PEqualNP.Outside.L_meta_168757 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214294654207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168757_aux.C0, PEqualNP.Outside.L_meta_168757_aux.fan, by decide, by decide +kernel⟩
