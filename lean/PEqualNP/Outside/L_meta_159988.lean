import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159988_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159988_aux

theorem PEqualNP.Outside.L_meta_159988 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170080266321920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_159988_aux.C0, PEqualNP.Outside.L_meta_159988_aux.fan, by decide, by decide +kernel⟩
