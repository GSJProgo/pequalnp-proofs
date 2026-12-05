import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_162036_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_162036_aux

theorem PEqualNP.Outside.L_meta_162036 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14916769705674081027 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_162036_aux.C0, PEqualNP.Outside.L_meta_162036_aux.fan, by decide, by decide +kernel⟩
