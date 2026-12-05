import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159821_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159821_aux

theorem PEqualNP.Outside.L_meta_159821 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293603867500175199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_159821_aux.C0, PEqualNP.Outside.L_meta_159821_aux.fan, by decide, by decide +kernel⟩
