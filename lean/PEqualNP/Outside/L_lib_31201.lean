import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31201_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 3], [2, 12], [0, 14], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [2, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 1]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 25).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 25) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 25) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 25 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 25 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have hv := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    rw [v.property.2] at hv
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨w, hw, hb, ht⟩ := hv
    exact ⟨⟨w, hb, ht⟩, sub v.val v.property.1 w hw⟩
  let seq : ℕ → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => Classical.choose (step v))
  refine ⟨fun i => (seq i).val, rfl, ?_, fun i => (seq i).property⟩
  intro i
  exact Classical.choose_spec (step (seq i))

def good (g : Graph) (a b : ℕ) : Bool :=
  a.testBit 7 && b.testBit 8 && closed g a && closed g b &&
    (List.range 25).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 25, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 25) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 25) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(11, [24,0,0,25,26,27,28,29,30,30,30,0,31,32,33,34,35,36,37,38,39,40,41,42,43]), (7, [18,0,19,20,21,22,23,0,0,0,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58]), (13, [0,69,0,70,71,72,73,69,74,74,74,74,74,0,74,74,74,74,74,74,74,74,74,74,74]), (13, [0,69,0,75,76,72,73,69,77,77,77,77,77,0,74,77,77,77,77,77,77,77,77,77,77]), (11, [24,0,0,25,26,27,28,29,30,30,30,0,31,32,2,3,35,36,37,38,39,40,41,78,79]), (7, [68,0,68,68,68,22,23,0,0,4,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94]), (1, [62,0,0,63,64,65,66,67,5,95,96,97,0,98,99,100,101,102,103,104,105,106,107,108,109]), (13, [0,69,0,118,119,72,73,69,120,120,120,120,74,0,120,120,120,120,120,120,120,120,120,120,120]), (13, [0,69,0,121,122,72,73,69,123,123,123,123,77,0,120,123,123,123,123,123,123,123,123,123,123]), (11, [24,0,0,25,26,27,28,29,30,30,30,0,117,32,7,8,35,36,37,38,39,40,41,78,79]), (7, [116,0,116,116,116,22,23,0,0,9,124,125,46,126,127,128,129,130,131,132,133,134,135,136,137]), (12, [110,111,0,112,113,114,115,111,10,138,139,140,0,0,141,142,143,144,145,146,147,148,149,150,151]), (24, [0,0,13,14,15,16,17,1,13,59,60,61,6,11,13,13,13,13,13,13,13,13,13,13,0])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(12419, 33538308), (12419, 33538332), (12419, 33538324), (12419, 33538404), (12419, 33538372), (249, 49414), (33538180, 13059), (33538204, 13059), (33538196, 13059), (224, 263), (192, 263), (3833, 49414), (3832, 263), (3824, 263), (3808, 263), (3776, 263), (3712, 263), (135, 3840), (16121, 49414), (12025, 49414), (33541760, 263), (33525376, 263), (69369, 49414), (397049, 49414), (265977, 49414), (1576697, 49414), (1052409, 49414), (6295289, 49414), (4198137, 49414), (25169536, 263), (16780928, 263), (33539204, 13059)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(33540228, 13059), (12537, 49414), (8441, 49414), (33538176, 263), (33521792, 263), (65785, 49414), (393465, 49414), (262393, 49414), (1573113, 49414), (1048825, 49414), (6291705, 49414), (4194553, 49414), (25165952, 263), (16777344, 263), (12419, 33539844), (12419, 33539332), (12419, 33540356), (131, 33542404), (138, 33542404), (178, 33542404), (162, 285), (194, 285), (130, 285), (157, 770), (12418, 285), (33554168, 263), (33554160, 263), (12450, 285), (12482, 285), (135, 33554176), (33537784, 263), (33537776, 263)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(135, 33537792), (25169657, 49414), (16781049, 49414), (1181, 770), (2205, 770), (4253, 770), (8349, 770), (16541, 770), (98461, 770), (65693, 770), (393373, 770), (262301, 770), (1573021, 770), (1048733, 770), (6291613, 770), (4194461, 770), (25165981, 770), (16777373, 770), (642, 285), (3202, 285), (2178, 285), (8323, 33542404), (49282, 285), (32898, 285), (196738, 285), (131202, 285), (786562, 285), (524418, 285), (3145858, 285), (2097282, 285), (12583042, 285), (8388738, 285)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(16777346, 285), (4227, 33546500), (4226, 285), (4234, 33546500), (4274, 33546500), (4258, 285), (4290, 285), (157, 4866), (135, 7936), (33550072, 263), (33550064, 263), (135, 33550080), (33533688, 263), (33533680, 263), (135, 33533696), (1181, 4866), (2205, 4866), (8349, 4866), (16541, 4866), (98461, 4866), (65693, 4866), (393373, 4866), (262301, 4866), (1573021, 4866), (1048733, 4866), (6291613, 4866), (4194461, 4866), (25165981, 4866), (16777373, 4866), (4738, 285), (7298, 285), (6274, 285)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(53378, 285), (36994, 285), (200834, 285), (135298, 285), (790658, 285), (528514, 285), (3149954, 285), (2101378, 285), (12587138, 285), (8392834, 285), (16781442, 285)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (25, [])
      decide (br.1 < 25 ∧ (g br.1).length < 3) &&
        (List.range 25).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 13
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 25) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 25, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 25, w ≠ v → w ∉ g v →
      (∀ u < 25, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra h
    have hsub : (m v).toFinset ⊆ (g v).toFinset := by
      intro z hz
      by_cases hzg : z ∈ g v
      · exact List.mem_toFinset.mpr hzg
      · exact (h ⟨z, List.mem_toFinset.mp hz, hzg⟩).elim
    have h1 := Finset.card_le_card hsub
    have h2 := List.toFinset_card_le (l := g v)
    have h3 := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst he
    dsimp only [extend] at hz
    simp only [↓reduceIte, List.mem_cons] at hz
    rcases hz with rfl | hzg
    · exact hw
    · exact sub u hu z hzg
  · dsimp only [extend] at hz
    simp only [he, ↓reduceIte] at hz
    exact sub u hu z hz

theorem check_sound (m : Graph)
    (deg : ∀ v < 25, (∀ w ∈ m v, w < 25 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 25, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  intro d
  induction d with
  | zero => intro _ _ _ h; simp [check] at h
  | succ d ih =>
    intro idx g sub hc
    unfold check at hc
    split at hc
    · dsimp only at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨hv, hl⟩, hall⟩
      refine step_branch deg _ hv g hl sub ?_
      intro w hw_lt hw_ne hw_not sub'
      have hw := hall w (List.mem_range.mpr hw_lt)
      rcases hw with (rfl | ⟨u, hu, heq⟩) | hc'
      · exact absurd rfl hw_ne
      · exact absurd (heq ▸ hu) hw_not
      · exact ih _ (extend g _ w) sub' hc'
    · exact good_sound sub hc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem hcert : check 7 12 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_31201_aux

theorem PEqualNP.Outside.L_lib_31201 : (let N : List (List ℕ) := [[1, 3], [2, 12], [0, 14], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [2, 13], [0, 2], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 1]]
∀ M : List (List ℕ), M.length = 25 →
  (∀ v : ℕ, v < 25 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 25 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_31201_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 7 12 PEqualNP.Outside.L_lib_31201_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_31201_aux.hcert
