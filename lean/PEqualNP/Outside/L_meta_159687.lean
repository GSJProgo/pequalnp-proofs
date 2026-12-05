import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159687_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159687_aux

theorem PEqualNP.Outside.L_meta_159687 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16782945485985480703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_159687_aux.C0, PEqualNP.Outside.L_meta_159687_aux.fan, by decide, by decide +kernel⟩
