import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160136_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160136_aux

theorem PEqualNP.Outside.L_meta_160136 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818332748087210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_160136_aux.C0, PEqualNP.Outside.L_meta_160136_aux.fan, by decide, by decide +kernel⟩
