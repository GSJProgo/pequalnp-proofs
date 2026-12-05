import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170926_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170926_aux

theorem PEqualNP.Outside.L_meta_170926 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708493806698495999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170926_aux.C0, PEqualNP.Outside.L_meta_170926_aux.fan, by decide, by decide +kernel⟩
