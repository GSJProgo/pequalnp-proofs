import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170718_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170718_aux

theorem PEqualNP.Outside.L_meta_170718 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446731983376613120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170718_aux.C0, PEqualNP.Outside.L_meta_170718_aux.fan, by decide, by decide +kernel⟩
