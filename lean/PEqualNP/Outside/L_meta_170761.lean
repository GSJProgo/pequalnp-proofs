import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170761_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170761_aux

theorem PEqualNP.Outside.L_meta_170761 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578661995559781123 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_170761_aux.C0, PEqualNP.Outside.L_meta_170761_aux.fan, by decide, by decide +kernel⟩
