import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160546_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160546_aux

theorem PEqualNP.Outside.L_meta_160546 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223512776743292687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_160546_aux.C0, PEqualNP.Outside.L_meta_160546_aux.fan, by decide, by decide +kernel⟩
