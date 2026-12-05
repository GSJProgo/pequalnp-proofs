import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170727_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [1]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [9, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170727_aux

theorem PEqualNP.Outside.L_meta_170727 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446669010566152320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_170727_aux.C0, PEqualNP.Outside.L_meta_170727_aux.fan, by decide, by decide +kernel⟩
