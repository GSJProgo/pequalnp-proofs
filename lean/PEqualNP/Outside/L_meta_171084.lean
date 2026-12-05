import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171084_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [3, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171084_aux

theorem PEqualNP.Outside.L_meta_171084 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374965759903330304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_171084_aux.C0, PEqualNP.Outside.L_meta_171084_aux.fan, by decide, by decide +kernel⟩
