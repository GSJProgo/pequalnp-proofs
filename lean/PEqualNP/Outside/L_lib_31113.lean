import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31113_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 3], [4, 5], [16, 17], [1, 2], [2, 5, 6], [0, 6, 7], [2, 7, 8], [0, 8, 9], [2, 9, 10], [0, 10, 11], [2, 11, 12], [0, 12, 13], [2, 13, 14], [0, 14, 15], [0, 2, 15], [0, 2], [0, 17, 18], [1, 18, 19], [0, 19, 20], [1, 20, 21], [0, 21, 22], [1, 22, 23], [0, 23, 24], [1, 24, 25], [0, 25, 26], [1, 26, 27], [0, 27, 28], [1, 28, 29], [0, 29, 30], [1, 30, 31], [0, 31, 32], [1, 32, 33], [0, 33, 34], [1, 34, 35], [0, 35, 36], [1, 36, 37], [0, 37, 38], [0, 1, 38], [0, 1]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 39).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 39) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 39, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 39) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 39 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 39 ∧ st.testBit v = true}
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
  a.testBit 23 && b.testBit 27 && closed g a && closed g b &&
    (List.range 39).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 39, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 23 ∧ q 0 = 27 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 23 < 39) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 27 < 39) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(38, [0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,26,26,26,26,26,26,26,26,26,26,0])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(8388659, 549680250884), (8388659, 549680250892), (8388643, 549680250900), (8410451, 549680294564), (8388659, 549680250948), (8388659, 549680251268), (8388659, 549680251140), (8388659, 549680252420), (8388659, 549680251908), (8388659, 549680257028), (8388659, 549680254980), (8388659, 549680275460), (8388659, 549680267268), (8388659, 549680283652), (8519702, 549680119808), (8454167, 549680185344), (8454167, 549680054272), (8454167, 549679792128), (8454167, 549679267840), (8454167, 549678219264), (8454167, 549676122112), (549613207552, 134283287), (8454167, 549671927808), (8454167, 549655150592), (8454167, 549688705024), (8454167, 549621596160)]

def leaves : List (List (ℕ × ℕ)) := [lf0]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 1 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (39, [])
      decide (br.1 < 39 ∧ (g br.1).length < 3) &&
        (List.range 39).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 1
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 39, (∀ w ∈ m v, w < 39 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 39) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 39, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 39, w ≠ v → w ∉ g v →
      (∀ u < 39, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 23 ∧ q 0 = 27 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 23 ∧ q 0 = 27 ∧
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
    (deg : ∀ v < 39, (∀ w ∈ m v, w < 39 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 39, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 23 ∧ q 0 = 27 ∧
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
theorem hcert : check 3 0 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_31113_aux

theorem PEqualNP.Outside.L_lib_31113 : (let N : List (List ℕ) := [[1, 3], [4, 5], [16, 17], [1, 2], [2, 5, 6], [0, 6, 7], [2, 7, 8], [0, 8, 9], [2, 9, 10], [0, 10, 11], [2, 11, 12], [0, 12, 13], [2, 13, 14], [0, 14, 15], [0, 2, 15], [0, 2], [0, 17, 18], [1, 18, 19], [0, 19, 20], [1, 20, 21], [0, 21, 22], [1, 22, 23], [0, 23, 24], [1, 24, 25], [0, 25, 26], [1, 26, 27], [0, 27, 28], [1, 28, 29], [0, 29, 30], [1, 30, 31], [0, 31, 32], [1, 32, 33], [0, 33, 34], [1, 34, 35], [0, 35, 36], [1, 36, 37], [0, 37, 38], [0, 1, 38], [0, 1]]
∀ M : List (List ℕ), M.length = 39 →
  (∀ v : ℕ, v < 39 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 23 ∧ q 0 = 27 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_31113_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 3 0 PEqualNP.Outside.L_lib_31113_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_31113_aux.hcert
