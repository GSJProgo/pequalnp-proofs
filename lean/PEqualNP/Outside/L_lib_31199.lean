import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31199_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 3], [2, 14], [0, 23], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 2], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [0, 2], [0, 24], [1, 25], [0, 26], [1, 27], [0, 1]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 28).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 28) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 28, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 28) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 28 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 28 ∧ st.testBit v = true}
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
  a.testBit 7 && b.testBit 16 && closed g a && closed g b &&
    (List.range 28).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 28, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 16 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 28) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 28) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(1, [23,0,0,24,25,26,27,28,29,30,31,32,33,34,0,35,36,37,38,39,40,41,42,43,44,45,46,47]), (0, [0,0,73,0,74,75,76,77,78,79,80,81,82,83,84,85,86,86,87,88,89,90,91,92,93,94,95,96]), (13, [110,0,0,111,112,112,112,113,112,112,112,112,112,0,114,115,112,112,112,112,112,112,112,116,117,118,119,120]), (6, [106,107,0,108,109,109,0,0,2,121,122,123,124,125,126,127,109,109,109,109,109,109,109,128,129,130,131,132]), (5, [102,0,103,104,105,0,0,3,133,134,135,136,137,138,139,140,105,105,105,105,105,105,105,141,142,143,144,145]), (4, [99,100,0,101,0,0,4,100,146,147,148,149,150,151,152,153,154,154,154,154,154,154,154,155,156,157,158,159]), (3, [97,0,98,0,0,5,160,161,162,163,164,165,166,167,168,169,97,97,170,171,172,173,174,175,176,177,178,179]), (22, [0,72,0,1,6,180,181,72,182,183,184,185,186,187,188,189,190,190,190,190,190,190,0,191,192,193,194,195]), (15, [0,60,61,62,63,64,65,60,66,67,68,69,70,71,60,0,0,7,196,197,198,199,200,201,202,203,204,205]), (14, [48,49,0,50,51,52,53,49,54,55,56,57,58,59,0,0,8,206,207,208,209,210,211,212,213,214,215,216]), (27, [0,0,11,12,13,14,15,16,17,18,19,20,21,22,0,9,11,217,218,219,220,221,222,11,11,11,11,0])]

def branches : List (List (ℕ × List ℕ)) := [br0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(49283, 260112388), (49283, 260112412), (49283, 260112404), (49283, 260112484), (49283, 260112452), (260047236, 245763), (49283, 260112644), (49283, 260113924), (49283, 260113412), (49283, 260118532), (49283, 260116484), (49283, 260120580), (131, 260128772), (138, 260128772), (178, 260128772), (162, 65565), (194, 65565), (130, 65565), (898, 65565), (642, 65565), (3202, 65565), (2178, 65565), (12418, 65565), (8322, 65565), (32899, 260128772), (260063620, 196611), (131203, 260128772), (786563, 260128772), (524419, 260128772), (3145859, 260128772), (2097283, 260128772), (4194435, 260128772)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(25165954, 65565), (16777346, 65565), (100663426, 65565), (67108994, 65565), (134217858, 65565), (16515, 260145156), (16514, 65565), (16522, 260145156), (16562, 260145156), (16546, 65565), (16578, 65565), (17282, 65565), (17026, 65565), (19586, 65565), (18562, 65565), (28802, 65565), (24706, 65565), (49282, 65565), (260080004, 212995), (260080028, 212995), (260080020, 212995), (49314, 65565), (49346, 65565), (50050, 65565), (49794, 65565), (52354, 65565), (51330, 65565), (61570, 65565), (57474, 65565), (8306818, 65565), (8306826, 65541), (8306826, 65557)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(8306826, 65637), (8306826, 65605), (389, 8339466), (8306826, 65797), (8306826, 67077), (8306826, 66565), (8306826, 71685), (8306826, 69637), (8306826, 73733), (25165958, 212993), (25165958, 229377), (25165958, 196609), (25165958, 983041), (25165958, 720897), (25165958, 3342337), (25165958, 2293761), (25165958, 4390913), (8306826, 8454149), (8306826, 50397189), (25165958, 33751041), (25165958, 201523201), (25165958, 134414337), (25165958, 196617), (8306866, 65549), (25165958, 196633), (8306834, 65645), (135, 8323096), (25165958, 196665), (8306898, 65581), (135, 8323128), (135, 8323120), (25165958, 196729)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(429, 8339538), (135, 8323192), (135, 8323184), (25165958, 212857), (135, 8339320), (135, 8339312), (16256, 65543), (135, 8355696), (135, 8372080), (135, 268418928), (135, 260030320), (135, 243253104), (135, 209698672), (135, 142589808), (429, 8340050), (429, 8342610), (429, 8341586), (429, 8351826), (429, 8347730), (135, 8339568), (135, 8355952), (135, 268402800), (135, 260014192), (135, 243236976), (135, 209682544), (135, 142573680), (8306898, 65837), (8306898, 67117), (8306898, 66605), (8306898, 71725), (8306898, 69677), (8306898, 73773)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(135, 8339504), (135, 8355888), (135, 268402736), (135, 260014128), (135, 243236912), (135, 209682480), (135, 142573616), (8307602, 65645), (8307346, 65645), (8309906, 65645), (8308882, 65645), (8319122, 65645), (8315026, 65645), (135, 8339472), (135, 8355856), (135, 8323088), (135, 268402704), (135, 260014096), (135, 243236880), (135, 209682448), (135, 142573584), (8306866, 65613), (397, 8339506), (8306866, 65805), (8306866, 67085), (8306866, 66573), (8306866, 71693), (8306866, 69645), (8306866, 73741), (25165958, 213001), (25165958, 229385), (25165958, 983049)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(25165958, 720905), (25165958, 3342345), (25165958, 2293769), (25165958, 4390921), (8306866, 8454157), (8306866, 50397197), (25165958, 33751049), (25165958, 201523209), (25165958, 134414345), (8306850, 65565), (8306882, 65565), (8307586, 65565), (8307330, 65565), (8309890, 65565), (8308866, 65565), (8319106, 65565), (8315010, 65565), (135, 8339456), (135, 8355840), (135, 8323072), (135, 268402688), (135, 260014080), (135, 243236864), (135, 209682432), (135, 142573568), (260342148, 212995), (261652868, 212995), (261128580, 212995), (266371460, 212995), (264274308, 212995), (25215106, 65565), (16826498, 65565)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf6 : List (ℕ × ℕ) := [(100712578, 65565), (67158146, 65565), (134267010, 65565), (147587, 260145156), (802947, 260145156), (540803, 260145156), (3162243, 260145156), (2113667, 260145156), (4210819, 260145156), (25182338, 65565), (16793730, 65565), (100679810, 65565), (67125378, 65565), (134234242, 65565), (49283, 260505604), (49283, 260374532), (49283, 261685252), (49283, 261160964), (49283, 266403844), (49283, 264306692)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5, lf6]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (28, [])
      decide (br.1 < 28 ∧ (g br.1).length < 3) &&
        (List.range 28).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 11
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 28, (∀ w ∈ m v, w < 28 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 28) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 28, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 28, w ≠ v → w ∉ g v →
      (∀ u < 28, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 16 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 16 ∧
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
    (deg : ∀ v < 28, (∀ w ∈ m v, w < 28 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 28, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 16 ∧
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
theorem hcert : check 11 10 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_31199_aux

theorem PEqualNP.Outside.L_lib_31199 : (let N : List (List ℕ) := [[1, 3], [2, 14], [0, 23], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 2], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [0, 2], [0, 24], [1, 25], [0, 26], [1, 27], [0, 1]]
∀ M : List (List ℕ), M.length = 28 →
  (∀ v : ℕ, v < 28 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 28 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_31199_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 11 10 PEqualNP.Outside.L_lib_31199_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_31199_aux.hcert
