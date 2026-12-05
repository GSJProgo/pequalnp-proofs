import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170499_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170499_aux

theorem PEqualNP.Outside.L_meta_170499 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419986363024732160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170499_aux.C0, PEqualNP.Outside.L_meta_170499_aux.fan, by decide, by decide +kernel⟩
