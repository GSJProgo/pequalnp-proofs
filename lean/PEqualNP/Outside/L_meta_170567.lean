import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170567_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170567_aux

theorem PEqualNP.Outside.L_meta_170567 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743270550667212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_170567_aux.C0, PEqualNP.Outside.L_meta_170567_aux.fan, by decide, by decide +kernel⟩
