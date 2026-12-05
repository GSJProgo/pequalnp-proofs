import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170629_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170629_aux

theorem PEqualNP.Outside.L_meta_170629 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1530965758656380928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_170629_aux.C0, PEqualNP.Outside.L_meta_170629_aux.fan, by decide, by decide +kernel⟩
