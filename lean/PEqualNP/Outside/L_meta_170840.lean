import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170840_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170840_aux

theorem PEqualNP.Outside.L_meta_170840 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5911065061692735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170840_aux.C0, PEqualNP.Outside.L_meta_170840_aux.fan, by decide, by decide +kernel⟩
