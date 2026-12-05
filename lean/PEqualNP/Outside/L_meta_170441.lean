import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170441_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170441_aux

theorem PEqualNP.Outside.L_meta_170441 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302683865476510208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170441_aux.C0, PEqualNP.Outside.L_meta_170441_aux.fan, by decide, by decide +kernel⟩
