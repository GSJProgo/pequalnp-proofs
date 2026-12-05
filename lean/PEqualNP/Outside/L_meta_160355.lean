import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160355_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [0]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [1, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160355_aux

theorem PEqualNP.Outside.L_meta_160355 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919131752046005260 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_160355_aux.C0, PEqualNP.Outside.L_meta_160355_aux.fan, by decide, by decide +kernel⟩
