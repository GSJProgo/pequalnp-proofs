import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171126_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171126_aux

theorem PEqualNP.Outside.L_meta_171126 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336698825670650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_171126_aux.C0, PEqualNP.Outside.L_meta_171126_aux.fan, by decide, by decide +kernel⟩
