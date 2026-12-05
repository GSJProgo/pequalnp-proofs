import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170513_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170513_aux

theorem PEqualNP.Outside.L_meta_170513 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062513825508290720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_170513_aux.C0, PEqualNP.Outside.L_meta_170513_aux.fan, by decide, by decide +kernel⟩
