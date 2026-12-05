import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170133_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170133_aux

theorem PEqualNP.Outside.L_meta_170133 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3676063192402100223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_170133_aux.C0, PEqualNP.Outside.L_meta_170133_aux.fan, by decide, by decide +kernel⟩
