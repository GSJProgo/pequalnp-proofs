import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_162355_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_162355_aux

theorem PEqualNP.Outside.L_meta_162355 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16711930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_162355_aux.C0, PEqualNP.Outside.L_meta_162355_aux.fan, by decide, by decide +kernel⟩
