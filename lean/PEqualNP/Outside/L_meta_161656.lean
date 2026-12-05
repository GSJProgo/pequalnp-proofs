import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161656_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161656_aux

theorem PEqualNP.Outside.L_meta_161656 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70932570317783244 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_161656_aux.C0, PEqualNP.Outside.L_meta_161656_aux.fan, by decide, by decide +kernel⟩
