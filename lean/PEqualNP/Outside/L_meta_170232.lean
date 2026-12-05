import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170232_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170232_aux

theorem PEqualNP.Outside.L_meta_170232 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578464414179262464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170232_aux.C0, PEqualNP.Outside.L_meta_170232_aux.fan, by decide, by decide +kernel⟩
