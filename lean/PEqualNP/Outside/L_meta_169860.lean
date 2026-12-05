import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169860_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169860_aux

theorem PEqualNP.Outside.L_meta_169860 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5832250511061971184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_169860_aux.C0, PEqualNP.Outside.L_meta_169860_aux.fan, by decide, by decide +kernel⟩
