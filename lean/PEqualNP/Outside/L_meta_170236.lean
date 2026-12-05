import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170236_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170236_aux

theorem PEqualNP.Outside.L_meta_170236 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (508625283168796672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170236_aux.C0, PEqualNP.Outside.L_meta_170236_aux.fan, by decide, by decide +kernel⟩
