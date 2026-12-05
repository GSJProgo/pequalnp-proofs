import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170546_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170546_aux

theorem PEqualNP.Outside.L_meta_170546 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446656111431888895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_170546_aux.C0, PEqualNP.Outside.L_meta_170546_aux.fan, by decide, by decide +kernel⟩
