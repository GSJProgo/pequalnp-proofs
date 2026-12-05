import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161717_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161717_aux

theorem PEqualNP.Outside.L_meta_161717 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15924971278165204309 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_161717_aux.C0, PEqualNP.Outside.L_meta_161717_aux.fan, by decide, by decide +kernel⟩
