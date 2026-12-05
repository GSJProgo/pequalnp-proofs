import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161349_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161349_aux

theorem PEqualNP.Outside.L_meta_161349 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084943862714859520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_161349_aux.C0, PEqualNP.Outside.L_meta_161349_aux.fan, by decide, by decide +kernel⟩
