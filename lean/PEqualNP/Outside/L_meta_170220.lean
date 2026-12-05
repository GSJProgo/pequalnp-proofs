import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170220_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170220_aux

theorem PEqualNP.Outside.L_meta_170220 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18037191733333916410 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170220_aux.C0, PEqualNP.Outside.L_meta_170220_aux.fan, by decide, by decide +kernel⟩
