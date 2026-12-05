import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170576_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [1, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170576_aux

theorem PEqualNP.Outside.L_meta_170576 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263505978427596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170576_aux.C0, PEqualNP.Outside.L_meta_170576_aux.fan, by decide, by decide +kernel⟩
