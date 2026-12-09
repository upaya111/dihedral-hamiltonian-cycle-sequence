/-
  DihedralSeq/MoveSequence.lean
  Section 7: The self-describing walk P(N) on Cay(D₃, {s, R}), its 6-state 18-uniform
  pure morphism, the binary move sequence m = W(x), its minimal 12-state MSD-first
  18-DFAO, regular 18-adic Toeplitz periodicity of both P and m, exact mod-6
  synchronization length 24, exact critical exponent ce(m) = 13/3, and Theorem 7.1
  (m is not purely morphic: no non-trivial morphism fixes m).
-/
import DihedralSeq.CriticalExponent
import DihedralSeq.Toeplitz

namespace DihedralSeq

/-! ### Moves, Move Sequence m = W(x), and Self-Describing Walk P(N) -/

inductive Move where
  | s : Move
  | R : Move
  deriving DecidableEq, Repr

def Move.all : List Move := [.s, .R]

def moveCol (d : Nat) (a : Sym) : Move :=
  match a, d % 6 with
  | .s1, 0 => .s | .s1, 1 => .s | .s1, 2 => .R | .s1, 3 => .s | .s1, 4 => .s | .s1, _ => .R
  | .s2, 0 => .s | .s2, 1 => .R | .s2, 2 => .s | .s2, 3 => .s | .s2, 4 => .R | .s2, _ => .s
  | .s3, 0 => .R | .s3, 1 => .s | .s3, 2 => .s | .s3, 3 => .R | .s3, 4 => .s | .s3, _ => .s

theorem moveCol_injective {a b : Sym} (h : ∀ d < 6, moveCol d a = moveCol d b) : a = b := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  cases a <;> cases b <;> simp [moveCol] at h0 h1 <;> rfl

/-- The binary move sequence m = W(x). -/
def moveSeq (n : Nat) : Move :=
  moveCol (n % 6) (seq (n / 6))

theorem moveSeq_6 (q d : Nat) (hd : d < 6) : moveSeq (6 * q + d) = moveCol d (seq q) := by
  unfold moveSeq
  have hdiv : (6 * q + d) / 6 = q := by omega
  have hmod : (6 * q + d) % 6 = d := by omega
  rw [hdiv, hmod]

/-- Fast concrete evaluator for `moveSeq n` when `n < 1944`. -/
def moveSeqSmall (n : Nat) : Move :=
  moveCol (n % 6) (seqSmall (n / 6))

theorem moveSeq_eq_small (n : Nat) (hn : n < 1944) : moveSeq n = moveSeqSmall n := by
  unfold moveSeq moveSeqSmall
  rw [seq_eq_seqSmall (n / 6) (by omega)]

def moveWindow (i L : Nat) : List Move :=
  (List.range L).map (fun t => moveSeq (i + t))

theorem moveWindow_length (i L : Nat) : (moveWindow i L).length = L := by
  simp [moveWindow]

def applyMove : Move → Perm3 → Perm3
  | .s => rot3
  | .R => rev3

/-- The permutation sequence P(N) = x[3N .. 3N+2] ∈ S₃. -/
def permSeq (N : Nat) : Perm3 :=
  (seq (3 * N), seq (3 * N + 1), seq (3 * N + 2))

def permTriple (r : Nat) (a : Sym) : Perm3 :=
  (col (3 * (r % 6)) a, col (3 * (r % 6) + 1) a, col (3 * (r % 6) + 2) a)

theorem permSeq_6 (q r : Nat) (hr : r < 6) : permSeq (6 * q + r) = permTriple r (seq q) := by
  unfold permSeq permTriple
  have e0 : 3 * (6 * q + r) = 18 * q + 3 * r := by omega
  have hrm : r % 6 = r := Nat.mod_eq_of_lt hr
  rw [e0, Nat.add_assoc, Nat.add_assoc, hrm,
      seq_18 _ _ (by omega), seq_18 _ _ (by omega), seq_18 _ _ (by omega)]

/-- **Self-describing walk:** For every N ≥ 0, P(N + 1) is obtained from P(N) by applying move m(N). -/
theorem permSeq_walk (N : Nat) : permSeq (N + 1) = applyMove (moveSeq N) (permSeq N) := by
  let q := N / 6
  let r := N % 6
  have hN : N = 6 * q + r := (Nat.div_add_mod N 6).symm
  have hr : r < 6 := Nat.mod_lt N (by omega)
  have hm : moveSeq N = moveCol r (seq q) := by rw [hN]; exact moveSeq_6 q r hr
  have hp : permSeq N = permTriple r (seq q) := by rw [hN]; exact permSeq_6 q r hr
  rw [hm, hp]
  by_cases hr5 : r < 5
  · have hN1 : N + 1 = 6 * q + (r + 1) := by omega
    rw [hN1, permSeq_6 q (r + 1) (by omega)]
    have hchk : forAllNat 5 (fun r => forAllSym (fun a =>
        permTriple (r + 1) a == applyMove (moveCol r a) (permTriple r a))) = true := by decide
    exact beq_iff_eq.mp (forAllSym_spec (forAllNat_spec hchk r hr5) (seq q))
  · have hr_eq : r = 5 := by omega
    rw [hr_eq]
    have hN1 : N + 1 = 6 * (q + 1) + 0 := by omega
    rw [hN1, permSeq_6 (q + 1) 0 (by omega)]
    have h0 : permTriple 0 (seq (q + 1)) = idPerm3 := by
      cases seq (q + 1) <;> rfl
    rw [h0]
    have hchk : forAllSym (fun a =>
        idPerm3 == applyMove (moveCol 5 a) (permTriple 5 a)) = true := by decide
    exact beq_iff_eq.mp (forAllSym_spec hchk (seq q))

/-! ### 6-State 18-Uniform Pure Morphism for P and 12-State Minimal 18-DFAO for m -/

def permEntry (k : Nat) (p : Perm3) : Sym :=
  match k with
  | 0 => p.1
  | 1 => p.2.1
  | _ => p.2.2

/-- 18-uniform morphism column map on S₃: digit d selects entry d/6 and triple d%6. -/
def permCol (d : Nat) (p : Perm3) : Perm3 :=
  permTriple (d % 6) (permEntry (d / 6) p)

theorem permSeq_18 (q d : Nat) (hd : d < 18) :
    permSeq (18 * q + d) = permCol d (permSeq q) := by
  have heq : 18 * q + d = 6 * (3 * q + d / 6) + d % 6 := by omega
  rw [heq, permSeq_6 (3 * q + d / 6) (d % 6) (Nat.mod_lt d (by omega))]
  unfold permCol permSeq permEntry
  have hq : d / 6 = 0 ∨ d / 6 = 1 ∨ d / 6 = 2 := by omega
  rcases hq with h0 | h1 | h2
  · simp [h0]
  · simp [h1]
  · simp [h2]

theorem moveSeq_18 (q d : Nat) (hd : d < 18) :
    moveSeq (18 * q + d) = moveCol (d % 6) (permEntry (d / 6) (permSeq q)) := by
  have heq : 18 * q + d = 6 * (3 * q + d / 6) + d % 6 := by omega
  rw [heq, moveSeq_6 (3 * q + d / 6) (d % 6) (Nat.mod_lt d (by omega))]
  unfold permSeq permEntry
  have hq : d / 6 = 0 ∨ d / 6 = 1 ∨ d / 6 = 2 := by omega
  rcases hq with h0 | h1 | h2
  · simp [h0]
  · simp [h1]
  · simp [h2]

/-- The 12-state MSD-first 18-DFAO for `moveSeq`: states are `(p, o) ∈ S₃ × {s, R}`. -/
abbrev MoveState := Perm3 × Move

def allMoveStates : List MoveState :=
  allPerm3.flatMap (fun p => Move.all.map (fun o => (p, o)))

def moveDFAOInit : MoveState := (idPerm3, .s)

def moveDFAOTrans (st : MoveState) (d : Nat) : MoveState :=
  (permCol d st.1, moveCol (d % 6) (permEntry (d / 6) st.1))

def evalMoveDFAO (digits : List Nat) (st : MoveState) : MoveState :=
  digits.foldl moveDFAOTrans st

theorem allMoveStates_count : allMoveStates.length = 12 ∧ allMoveStates.Nodup := by
  decide

theorem moveDFAO_init_zero : moveDFAOTrans moveDFAOInit 0 = moveDFAOInit := by
  decide

/-- The 12-state MSD-first 18-DFAO computes `(permSeq n, moveSeq n)` for EVERY n ≥ 0. -/
theorem evalMoveDFAO_spec (n : Nat) :
    evalMoveDFAO (digits18 n) moveDFAOInit = (permSeq n, moveSeq n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      simp [digits18, evalMoveDFAO, moveDFAOInit, permSeq, idPerm3, moveSeq, moveCol, seq_0, seq_1, seq_2]
    | succ m =>
      unfold digits18 evalMoveDFAO
      rw [List.foldl_append]
      have hlt : (m + 1) / 18 < m + 1 := Nat.div_lt_self (by omega) (by omega)
      have hih := ih ((m + 1) / 18) hlt
      unfold evalMoveDFAO at hih
      rw [hih]
      simp only [List.foldl_cons, List.foldl_nil, moveDFAOTrans]
      have heq : m + 1 = 18 * ((m + 1) / 18) + (m + 1) % 18 := (Nat.div_add_mod (m + 1) 18).symm
      have hmod : (m + 1) % 18 < 18 := Nat.mod_lt (m + 1) (by omega)
      refine Prod.ext ?_ ?_
      · conv => rhs; rw [heq]
        exact (permSeq_18 _ _ hmod).symm
      · conv => rhs; rw [heq]
        exact (moveSeq_18 _ _ hmod).symm

theorem evalMoveDFAO_output (n : Nat) :
    (evalMoveDFAO (digits18 n) moveDFAOInit).2 = moveSeq n := by
  rw [evalMoveDFAO_spec]

/-- All 12 states of the 18-DFAO are reachable (in fact, in a single digit from the start state),
    and every two distinct states are distinguishable by a suffix of length ≤ 1. -/
theorem moveDFAO_minimal :
    (∀ st ∈ allMoveStates, ∃ d < 18, moveDFAOTrans moveDFAOInit d = st) ∧
    (∀ st1 ∈ allMoveStates, ∀ st2 ∈ allMoveStates, st1 ≠ st2 →
      st1.2 ≠ st2.2 ∨ ∃ d < 18, (moveDFAOTrans st1 d).2 ≠ (moveDFAOTrans st2 d).2) := by
  have hreach : allMoveStates.all (fun st =>
      (List.range 18).any (fun d => moveDFAOTrans moveDFAOInit d == st)) = true := by decide
  have hdist : allMoveStates.all (fun st1 => allMoveStates.all (fun st2 =>
      st1 == st2 || st1.2 != st2.2 ||
      (List.range 18).any (fun d => (moveDFAOTrans st1 d).2 != (moveDFAOTrans st2 d).2))) = true := by
    decide
  constructor
  · intro st hst
    have h := List.all_eq_true.mp hreach st hst
    rw [List.any_eq_true] at h
    obtain ⟨d, hd, heq⟩ := h
    exact ⟨d, List.mem_range.mp hd, beq_iff_eq.mp heq⟩
  · intro st1 h1 st2 h2 hne
    have h := List.all_eq_true.mp (List.all_eq_true.mp hdist st1 h1) st2 h2
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases h with (heq | hdiff) | hany
    · exact False.elim (hne heq)
    · exact Or.inl hdiff
    · rw [List.any_eq_true] at hany
      obtain ⟨d, hd, hne2⟩ := hany
      exact Or.inr ⟨d, List.mem_range.mp hd, bne_iff_ne.mp hne2⟩

/-- **Universal Myhill–Nerode Lower Bound (Exact 12-State Minimality):**
    ANY MSD-first 18-DFAO `(Q, q₀, δ, out)` computing `moveSeq` on `digits18 n` must have at
    least 12 distinct states: any list `states : List Q` covering all reachable states from `q₀`
    satisfies `states.length ≥ 12`. -/
theorem moveDFAO_universal_lower_bound {Q : Type} (q₀ : Q) (δ : Q → Nat → Q) (out : Q → Move)
    (hspec : ∀ n, out ((digits18 n).foldl δ q₀) = moveSeq n)
    (states : List Q) (hcov : ∀ n, (digits18 n).foldl δ q₀ ∈ states) :
    states.length ≥ 12 := by
  -- For any n > 0 and d < 18, digits18 (18 * n + d) = digits18 n ++ [d]
  have hdig_step : ∀ n d, n > 0 → d < 18 → digits18 (18 * n + d) = digits18 n ++ [d] := by
    intro n d hn hd
    have hpos : 18 * n + d = (18 * n + d - 1) + 1 := by omega
    conv => lhs; rw [hpos]; unfold digits18
    have hdiv : ((18 * n + d - 1) + 1) / 18 = n := by omega
    have hmod : ((18 * n + d - 1) + 1) % 18 = d := by omega
    rw [hdiv, hmod]
  have hdig_small : ∀ d, 1 ≤ d → d < 18 → digits18 d = [d] := by
    intro d hd1 hd18
    have hpos : d = (d - 1) + 1 := by omega
    conv => lhs; rw [hpos]; unfold digits18
    have hdiv : ((d - 1) + 1) / 18 = 0 := by omega
    have hmod : ((d - 1) + 1) % 18 = d := by omega
    rw [hdiv, hmod]
    simp [digits18]
  -- 12 concrete single-digit witnesses d ∈ {1..17} reaching all 12 distinct states of `moveDFAO`
  let wits : List Nat := [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15]
  have hwits_len : wits.length = 12 := by decide
  have hwits_ok : ∀ n ∈ wits, 1 ≤ n ∧ n < 18 := by
    intro n hn
    simp only [wits, List.mem_cons, List.not_mem_nil, or_false] at hn
    omega
  have hwits_pos : ∀ n ∈ wits, n > 0 := by
    intro n hn; have := hwits_ok n hn; omega
  let evalWit (d : Nat) : MoveState := moveDFAOTrans moveDFAOInit d
  have hevalWit : ∀ n ∈ wits, evalMoveDFAO (digits18 n) moveDFAOInit = evalWit n := by
    intro n hn
    have ⟨h1, h18⟩ := hwits_ok n hn
    simp [evalWit, evalMoveDFAO, hdig_small n h1 h18]
  have hwits_states_nd : (wits.map evalWit).Nodup := by decide
  have hwits_mem : ∀ n ∈ wits, evalWit n ∈ allMoveStates := by
    have hchk : wits.all (fun n => allMoveStates.contains (evalWit n)) = true := by decide
    intro n hn
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hchk n hn)
  -- Distinct witnesses in `wits` map to distinct states in Q
  have hinj : ∀ a ∈ wits, ∀ b ∈ wits,
      (digits18 a).foldl δ q₀ = (digits18 b).foldl δ q₀ → evalWit a = evalWit b := by
    intro a ha b hb heqQ
    apply Classical.byContradiction
    intro hne
    have hdist := moveDFAO_minimal.2 _ (hwits_mem a ha) _ (hwits_mem b hb) hne
    have hea : evalMoveDFAO (digits18 a) moveDFAOInit = evalWit a := hevalWit a ha
    have heb : evalMoveDFAO (digits18 b) moveDFAOInit = evalWit b := hevalWit b hb
    rcases hdist with hdiff0 | ⟨d, hd, hdiff1⟩
    · have ha0 : (evalWit a).2 = moveSeq a := by rw [← hea]; exact evalMoveDFAO_output a
      have hb0 : (evalWit b).2 = moveSeq b := by rw [← heb]; exact evalMoveDFAO_output b
      rw [ha0, hb0, ← hspec a, ← hspec b, heqQ] at hdiff0
      exact hdiff0 rfl
    · have hda := hdig_step a d (hwits_pos a ha) hd
      have hdb := hdig_step b d (hwits_pos b hb) hd
      have ha1 : (moveDFAOTrans (evalWit a) d).2 = moveSeq (18 * a + d) := by
        have h := evalMoveDFAO_output (18 * a + d)
        rw [hda] at h; rw [← hea]; simpa [evalMoveDFAO, List.foldl_append] using h
      have hb1 : (moveDFAOTrans (evalWit b) d).2 = moveSeq (18 * b + d) := by
        have h := evalMoveDFAO_output (18 * b + d)
        rw [hdb] at h; rw [← heb]; simpa [evalMoveDFAO, List.foldl_append] using h
      have hqa : moveSeq (18 * a + d) = out (δ ((digits18 a).foldl δ q₀) d) := by
        rw [← hspec (18 * a + d), hda, List.foldl_append]; rfl
      have hqb : moveSeq (18 * b + d) = out (δ ((digits18 b).foldl δ q₀) d) := by
        rw [← hspec (18 * b + d), hdb, List.foldl_append]; rfl
      rw [ha1, hb1, hqa, hqb, heqQ] at hdiff1
      exact hdiff1 rfl
  -- Hence `wits.map (fun n => (digits18 n).foldl δ q₀)` is a Nodup list of length 12 inside `states`
  have hmapped_nd : (wits.map (fun n => (digits18 n).foldl δ q₀)).Nodup := by
    have haux : ∀ (l : List Nat), (∀ x ∈ l, x ∈ wits) →
        (l.map evalWit).Nodup →
        (l.map (fun n => (digits18 n).foldl δ q₀)).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons x xs ih =>
        intro hsub hnd
        rw [List.map_cons, List.nodup_cons] at hnd ⊢
        refine ⟨?_, ih (fun y hy => hsub y (List.mem_cons_of_mem x hy)) hnd.2⟩
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨y, hy, heq⟩ := hmem
        have hst := hinj y (hsub y (List.mem_cons_of_mem x hy)) x (hsub x List.mem_cons_self) heq
        exact hnd.1 (List.mem_map.mpr ⟨y, hy, hst⟩)
    exact haux wits (fun _ h => h) hwits_states_nd
  letI : DecidableEq Q := fun a b => Classical.propDecidable (a = b)
  have hsub_len : ∀ (l₁ l₂ : List Q), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
    intro l₁
    induction l₁ with
    | nil => intro _ _ _; simp
    | cons x xs ih =>
      intro l₂ hnd hsub
      rw [List.nodup_cons] at hnd
      have hx : x ∈ l₂ := hsub x List.mem_cons_self
      have hsub' : ∀ y ∈ xs, y ∈ l₂.erase x := by
        intro y hy
        have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
      have hle := ih (l₂.erase x) hnd.2 hsub'
      rw [List.length_erase_of_mem hx] at hle
      have hpos : 0 < l₂.length := List.length_pos_of_mem hx
      simp only [List.length_cons]
      omega
  have hlen := hsub_len (wits.map (fun n => (digits18 n).foldl δ q₀)) states hmapped_nd (by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨n, _, rfl⟩ := hx
    exact hcov n)
  rw [List.length_map, hwits_len] at hlen
  exact hlen

/-! ### Regular 18-adic Toeplitz Structure for P and m -/

theorem permSeq_col0 (q : Nat) : permSeq (18 * q) = idPerm3 := by
  have h := permSeq_18 q 0 (by omega)
  simp only [Nat.add_zero] at h
  rw [h]
  unfold permCol permTriple permEntry
  cases (permSeq q).1 <;> rfl

/-- 18-adic Toeplitz periodicity of `permSeq`: every n < 18^k has period 18^(k+1). -/
theorem permSeq_toeplitz (k n q : Nat) (hn : n < 18 ^ k) :
    permSeq (n + 18 ^ (k + 1) * q) = permSeq n := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simp only [Nat.zero_add, Nat.pow_one, permSeq_col0]
    have h0 := permSeq_col0 0
    simpa using h0.symm
  | succ k ih =>
    have hdiv_lt : n / 18 < 18 ^ k := by
      have hpow : 18 ^ (k + 1) = 18 ^ k * 18 := Nat.pow_succ 18 k
      omega
    have hmod_lt : n % 18 < 18 := Nat.mod_lt n (by omega)
    have hpow2 : 18 ^ (k + 2) = 18 * 18 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : n + 18 ^ (k + 2) * q = 18 * (n / 18 + 18 ^ (k + 1) * q) + n % 18 := by
      rw [hpow2, Nat.mul_assoc]; omega
    have h2 : n = 18 * (n / 18) + n % 18 := (Nat.div_add_mod n 18).symm
    rw [h1, permSeq_18 _ _ hmod_lt, ih (n / 18) hdiv_lt]
    conv => rhs; rw [h2]
    exact (permSeq_18 _ _ hmod_lt).symm

/-- Strengthened 18-adic Toeplitz lemma for `seq`: holds for all m < 3 * 18^k (since cols 0,1,2 are constant). -/
theorem seq_toeplitz_const3 (k m q : Nat) (hm : m < 3 * 18 ^ k) :
    seq (m + 18 ^ (k + 1) * q) = seq m := by
  induction k generalizing m with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.pow_one] at hm ⊢
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simpa [seq_0] using seq_col0 q
    · rw [Nat.add_comm]; simpa [seq_1] using seq_col1 q
    · rw [Nat.add_comm]; simpa [seq_2] using seq_col2 q
  | succ k ih =>
    have hpow1 : 18 ^ (k + 1) = 18 ^ k * 18 := Nat.pow_succ 18 k
    have hdiv_lt : m / 18 < 3 * 18 ^ k := by omega
    have hmod_lt : m % 18 < 18 := Nat.mod_lt m (by omega)
    have hpow2 : 18 ^ (k + 2) = 18 * 18 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : m + 18 ^ (k + 2) * q = 18 * (m / 18 + 18 ^ (k + 1) * q) + m % 18 := by
      rw [hpow2, Nat.mul_assoc]; omega
    have h2 : m = 18 * (m / 18) + m % 18 := (Nat.div_add_mod m 18).symm
    rw [h1, seq_18 _ _ hmod_lt, ih (m / 18) hdiv_lt]
    conv => rhs; rw [h2]
    exact (seq_18 _ _ hmod_lt).symm

/-- 18-adic Toeplitz periodicity of `moveSeq`: for all k ≥ 1 and n < 18^k,
    `moveSeq (n + 18^(k+1) * q) = moveSeq n`. -/
theorem moveSeq_toeplitz (k n q : Nat) (hk : k ≥ 1) (hn : n < 18 ^ k) :
    moveSeq (n + 18 ^ (k + 1) * q) = moveSeq n := by
  unfold moveSeq
  have hpowk1 : 18 ^ (k + 1) * q = 6 * (18 ^ k * (3 * q)) := by
    rw [Nat.pow_succ]
    calc 18 ^ k * 18 * q = 18 ^ k * (6 * 3 * q) := by rw [Nat.mul_assoc]
      _ = 18 ^ k * (6 * (3 * q)) := by rw [Nat.mul_assoc 6]
      _ = 6 * (18 ^ k * (3 * q)) := by rw [← Nat.mul_assoc, Nat.mul_comm (18 ^ k) 6, Nat.mul_assoc]
  have hmod : (n + 18 ^ (k + 1) * q) % 6 = n % 6 := by
    rw [hpowk1]; omega
  rw [hmod]
  congr 1
  have hpowk : 18 ^ k = 18 * 18 ^ (k - 1) := by
    have e : k = (k - 1) + 1 := by omega
    conv => lhs; rw [e]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hdiv : (n + 18 ^ (k + 1) * q) / 6 = n / 6 + 18 ^ k * (3 * q) := by
    rw [hpowk1]; omega
  rw [hdiv]
  have hm_lt : n / 6 < 3 * 18 ^ (k - 1) := by
    rw [hpowk] at hn; omega
  have hstep := seq_toeplitz_const3 (k - 1) (n / 6) (3 * q) hm_lt
  have he : k - 1 + 1 = k := by omega
  rw [he] at hstep
  exact hstep

private theorem filter_range_div6 (M : Nat) (p : Nat → Bool) :
    ((List.range (6 * M)).filter (fun r => p (r / 6))).length =
    6 * ((List.range M).filter p).length := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hr : List.range (6 * (m + 1)) =
        List.range (6 * m) ++ [6 * m, 6 * m + 1, 6 * m + 2, 6 * m + 3, 6 * m + 4, 6 * m + 5] := by
      have e : 6 * (m + 1) = 6 * m + 6 := by omega
      rw [e, List.range_add]
      simp [List.range_succ]
    rw [hr, List.filter_append, List.length_append, ih, List.range_succ, List.filter_append,
        List.length_append]
    have d0 : (6 * m) / 6 = m := by omega
    have d1 : (6 * m + 1) / 6 = m := by omega
    have d2 : (6 * m + 2) / 6 = m := by omega
    have d3 : (6 * m + 3) / 6 = m := by omega
    have d4 : (6 * m + 4) / 6 = m := by omega
    have d5 : (6 * m + 5) / 6 = m := by omega
    simp only [List.filter_cons, List.filter_nil, d0, d1, d2, d3, d4, d5]
    cases p m <;> simp <;> omega

private theorem filter_range_mod_mul (c N : Nat) (p : Nat → Bool) :
    ((List.range (c * N)).filter (fun s => p (s % N))).length =
    c * ((List.range N).filter p).length := by
  induction c with
  | zero => simp
  | succ m ih =>
    have e : (m + 1) * N = m * N + N := by rw [Nat.succ_mul]
    rw [e, List.range_add, List.filter_append, List.length_append, ih]
    have hmap : ((List.range N).map (m * N + ·)).filter (fun s => p (s % N)) =
        ((List.range N).filter (fun r => p (r % N))).map (m * N + ·) := by
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro r _
      have hmod : (m * N + r) % N = r % N := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
      simp [hmod]
    have hmod_lt : (List.range N).filter (fun r => p (r % N)) = (List.range N).filter p := by
      apply List.filter_congr
      intro r hr
      rw [Nat.mod_eq_of_lt (List.mem_range.mp hr)]
    rw [hmap, List.length_map, hmod_lt, Nat.succ_mul]

/-- **Toeplitz Regularity of `permSeq` and `moveSeq`:**
    For every `a > 0` and `b`, there is a period `18^K` and an explicit list `bad` of at most
    `a/b`-fraction unfixed residues mod `18^K` (`b * bad.length < a * 18^K`) such that EVERY
    residue `r < 18^K` outside `bad` is simultaneously constant mod `18^K` for BOTH `permSeq`
    and `moveSeq`. Thus both `P` and `m` are regular 18-adic Toeplitz sequences (unfixed density → 0). -/
theorem permSeq_moveSeq_toeplitz_regular (a b : Nat) (ha : a > 0) :
    ∃ K : Nat, ∃ bad : List Nat,
      (∀ r < 18 ^ K, r ∉ bad →
        (∀ q, permSeq (r + 18 ^ K * q) = permSeq r) ∧
        (∀ q, moveSeq (r + 18 ^ K * q) = moveSeq r)) ∧
      b * bad.length < a * 18 ^ K := by
  obtain ⟨k, hk⟩ := toeplitz_regular a b ha
  let bad : List Nat :=
    (List.range (18 ^ (k + 1))).filter (fun r => mapImgSet (kerMap k ((r / 6) % 18 ^ k)) != none)
  refine ⟨k + 1, bad, ?_, ?_⟩
  · intro r hr hnotbad
    have hnone : mapImgSet (kerMap k ((r / 6) % 18 ^ k)) = none := by
      apply Classical.byContradiction
      intro hne
      have hne_b : (mapImgSet (kerMap k ((r / 6) % 18 ^ k)) != none) = true := bne_iff_ne.mpr hne
      exact hnotbad (List.mem_filter.mpr ⟨List.mem_range.mpr hr, hne_b⟩)
    have hpow_pos : 0 < 18 ^ k := Nat.pow_pos (by omega)
    have hconst : ∀ q₁ q₂,
        seq (18 ^ k * q₁ + (r / 6) % 18 ^ k) = seq (18 ^ k * q₂ + (r / 6) % 18 ^ k) :=
      (isConst_seq_iff_mapImgSet_none k ((r / 6) % 18 ^ k) (Nat.mod_lt _ hpow_pos)).mpr hnone
    have hseq_eq : ∀ q, seq ((r + 18 ^ (k + 1) * q) / 6) = seq (r / 6) := by
      intro q
      have hpow : 18 ^ (k + 1) * q = 6 * (18 ^ k * (3 * q)) := by
        rw [Nat.pow_succ]
        calc 18 ^ k * 18 * q = 18 ^ k * (6 * 3 * q) := by rw [Nat.mul_assoc]
          _ = 18 ^ k * (6 * (3 * q)) := by rw [Nat.mul_assoc 6]
          _ = 6 * (18 ^ k * (3 * q)) := by rw [← Nat.mul_assoc, Nat.mul_comm (18 ^ k) 6, Nat.mul_assoc]
      have hdiv : (r + 18 ^ (k + 1) * q) / 6 = r / 6 + 18 ^ k * (3 * q) := by
        rw [hpow]; omega
      rw [hdiv]
      have hdm : r / 6 = 18 ^ k * ((r / 6) / 18 ^ k) + (r / 6) % 18 ^ k :=
        (Nat.div_add_mod (r / 6) (18 ^ k)).symm
      have h1 : r / 6 + 18 ^ k * (3 * q) = 18 ^ k * ((r / 6) / 18 ^ k + 3 * q) + (r / 6) % 18 ^ k := by
        rw [Nat.mul_add]; omega
      rw [h1]
      conv => rhs; rw [hdm]
      exact hconst ((r / 6) / 18 ^ k + 3 * q) ((r / 6) / 18 ^ k)
    have hmod_eq : ∀ q, (r + 18 ^ (k + 1) * q) % 6 = r % 6 := by
      intro q
      have hpow : 18 ^ (k + 1) * q = 6 * (18 ^ k * (3 * q)) := by
        rw [Nat.pow_succ]
        calc 18 ^ k * 18 * q = 18 ^ k * (6 * 3 * q) := by rw [Nat.mul_assoc]
          _ = 18 ^ k * (6 * (3 * q)) := by rw [Nat.mul_assoc 6]
          _ = 6 * (18 ^ k * (3 * q)) := by rw [← Nat.mul_assoc, Nat.mul_comm (18 ^ k) 6, Nat.mul_assoc]
      rw [hpow]; omega
    constructor
    · intro q
      have hlt1 : (r + 18 ^ (k + 1) * q) % 6 < 6 := Nat.mod_lt _ (by omega)
      have hlt2 : r % 6 < 6 := Nat.mod_lt _ (by omega)
      have e1 : r + 18 ^ (k + 1) * q = 6 * ((r + 18 ^ (k + 1) * q) / 6) + (r + 18 ^ (k + 1) * q) % 6 :=
        (Nat.div_add_mod _ 6).symm
      have e2 : r = 6 * (r / 6) + r % 6 := (Nat.div_add_mod _ 6).symm
      conv => lhs; rw [e1]
      conv => rhs; rw [e2]
      rw [permSeq_6 _ _ hlt1, permSeq_6 _ _ hlt2, hmod_eq q, hseq_eq q]
    · intro q
      unfold moveSeq
      rw [hmod_eq q, hseq_eq q]
  · have hlen : bad.length = 18 * unfixedCount k := by
      have h18 : 18 ^ (k + 1) = 6 * (3 * 18 ^ k) := by
        rw [Nat.pow_succ]
        calc 18 ^ k * 18 = 18 * 18 ^ k := Nat.mul_comm _ _
          _ = 6 * (3 * 18 ^ k) := by rw [← Nat.mul_assoc]
      have hdiv := filter_range_div6 (3 * 18 ^ k) (fun s => mapImgSet (kerMap k (s % 18 ^ k)) != none)
      have hmod := filter_range_mod_mul 3 (18 ^ k) (fun r => mapImgSet (kerMap k r) != none)
      have hbad : bad.length = 18 * ((List.range (18 ^ k)).filter (fun r => mapImgSet (kerMap k r) != none)).length := by
        change ((List.range (18 ^ (k + 1))).filter _).length = _
        rw [h18, hdiv, hmod, ← Nat.mul_assoc]
      rw [hbad, ← unfixedCount_eq_nonconst_residues k]
    rw [hlen, Nat.pow_succ]
    have hmul : b * (18 * unfixedCount k) = 18 * (b * unfixedCount k) := by
      rw [← Nat.mul_assoc, Nat.mul_comm b 18, Nat.mul_assoc]
    have hmul2 : a * (18 ^ k * 18) = 18 * (a * 18 ^ k) := by
      rw [Nat.mul_comm (18 ^ k) 18, ← Nat.mul_assoc, Nat.mul_comm a 18, Nat.mul_assoc]
    rw [hmul, hmul2]
    exact Nat.mul_lt_mul_of_pos_left hk (by omega)

/-! ### Exact Mod-6 Synchronization Length 24 for `moveSeq` -/

/-- Exact 5-factor oracle (compiled by Lean to a depth-5 decision tree). -/
def isF5 : Sym → Sym → Sym → Sym → Sym → Bool
  | .s1, .s1, .s2, .s3, .s2 => true | .s1, .s1, .s2, .s3, .s3 => true | .s1, .s1, .s3, .s2, .s3 => true
  | .s1, .s2, .s1, .s2, .s3 => true | .s1, .s2, .s1, .s3, .s1 => true | .s1, .s2, .s1, .s3, .s3 => true
  | .s1, .s2, .s2, .s1, .s3 => true | .s1, .s2, .s3, .s2, .s3 => true | .s1, .s2, .s3, .s3, .s2 => true
  | .s1, .s3, .s1, .s2, .s1 => true | .s1, .s3, .s1, .s2, .s2 => true | .s1, .s3, .s1, .s3, .s2 => true
  | .s1, .s3, .s2, .s2, .s3 => true | .s1, .s3, .s2, .s3, .s2 => true | .s1, .s3, .s3, .s1, .s2 => true
  | .s2, .s1, .s1, .s2, .s3 => true | .s2, .s1, .s2, .s1, .s3 => true | .s2, .s1, .s2, .s3, .s2 => true
  | .s2, .s1, .s2, .s3, .s3 => true | .s2, .s1, .s3, .s1, .s3 => true | .s2, .s1, .s3, .s3, .s1 => true
  | .s2, .s2, .s1, .s3, .s1 => true | .s2, .s2, .s3, .s1, .s3 => true | .s2, .s3, .s1, .s1, .s3 => true
  | .s2, .s3, .s1, .s3, .s1 => true | .s2, .s3, .s2, .s1, .s1 => true | .s2, .s3, .s2, .s1, .s2 => true
  | .s2, .s3, .s2, .s3, .s1 => true | .s2, .s3, .s3, .s2, .s1 => true | .s3, .s1, .s1, .s3, .s2 => true
  | .s3, .s1, .s2, .s1, .s2 => true | .s3, .s1, .s2, .s2, .s1 => true | .s3, .s1, .s3, .s1, .s2 => true
  | .s3, .s1, .s3, .s2, .s2 => true | .s3, .s1, .s3, .s2, .s3 => true | .s3, .s2, .s1, .s1, .s2 => true
  | .s3, .s2, .s1, .s2, .s1 => true | .s3, .s2, .s2, .s3, .s1 => true | .s3, .s2, .s3, .s1, .s1 => true
  | .s3, .s2, .s3, .s1, .s3 => true | .s3, .s2, .s3, .s2, .s1 => true | .s3, .s3, .s1, .s2, .s1 => true
  | .s3, .s3, .s2, .s1, .s2 => true | _, _, _, _, _ => false

def isF4 : Sym → Sym → Sym → Sym → Bool
  | .s1, .s1, .s2, .s3 => true | .s1, .s1, .s3, .s2 => true | .s1, .s2, .s1, .s2 => true
  | .s1, .s2, .s1, .s3 => true | .s1, .s2, .s2, .s1 => true | .s1, .s2, .s3, .s2 => true
  | .s1, .s2, .s3, .s3 => true | .s1, .s3, .s1, .s2 => true | .s1, .s3, .s1, .s3 => true
  | .s1, .s3, .s2, .s2 => true | .s1, .s3, .s2, .s3 => true | .s1, .s3, .s3, .s1 => true
  | .s2, .s1, .s1, .s2 => true | .s2, .s1, .s2, .s1 => true | .s2, .s1, .s2, .s3 => true
  | .s2, .s1, .s3, .s1 => true | .s2, .s1, .s3, .s3 => true | .s2, .s2, .s1, .s3 => true
  | .s2, .s2, .s3, .s1 => true | .s2, .s3, .s1, .s1 => true | .s2, .s3, .s1, .s3 => true
  | .s2, .s3, .s2, .s1 => true | .s2, .s3, .s2, .s3 => true | .s2, .s3, .s3, .s2 => true
  | .s3, .s1, .s1, .s3 => true | .s3, .s1, .s2, .s1 => true | .s3, .s1, .s2, .s2 => true
  | .s3, .s1, .s3, .s1 => true | .s3, .s1, .s3, .s2 => true | .s3, .s2, .s1, .s1 => true
  | .s3, .s2, .s1, .s2 => true | .s3, .s2, .s2, .s3 => true | .s3, .s2, .s3, .s1 => true
  | .s3, .s2, .s3, .s2 => true | .s3, .s3, .s1, .s2 => true | .s3, .s3, .s2, .s1 => true
  | _, _, _, _ => false

/-- Decode a length-6 block of moves back to its Sym, if valid. -/
def decodeMoveBlock (f : Nat → Move) (off : Nat) : Option Sym :=
  match f off, f (off + 1), f (off + 2), f (off + 3), f (off + 4), f (off + 5) with
  | .s, .s, .R, .s, .s, .R => some .s1
  | .s, .R, .s, .s, .R, .s => some .s2
  | .R, .s, .s, .R, .s, .s => some .s3
  | _, _, _, _, _, _ => none

/-- Check whether residue `s ∈ {0..5}` is compatible with the 24-move window `f 0 .. f 23`. -/
def compatMod6 (f : Nat → Move) (s : Nat) : Bool :=
  if s == 0 then
    match decodeMoveBlock f 0, decodeMoveBlock f 6, decodeMoveBlock f 12, decodeMoveBlock f 18 with
    | some b0, some b1, some b2, some b3 => isF4 b0 b1 b2 b3
    | _, _, _, _ => false
  else
    match decodeMoveBlock f (6 - s), decodeMoveBlock f (12 - s), decodeMoveBlock f (18 - s) with
    | some b1, some b2, some b3 =>
      let preOk (b0 : Sym) : Bool :=
        forAllNat (6 - s) (fun t => moveCol (s + t) b0 == f t)
      let sufOk (b4 : Sym) : Bool :=
        forAllNat s (fun t => moveCol t b4 == f (24 - s + t))
      Sym.all.any (fun b0 => preOk b0 && Sym.all.any (fun b4 => sufOk b4 && isF5 b0 b1 b2 b3 b4))
    | _, _, _ => false

/-- Deterministic mod-6 position decoder on length-24 factors of `moveSeq`. -/
def decodeMod6 (f : Nat → Move) : Nat :=
  if compatMod6 f 0 then 0
  else if compatMod6 f 1 then 1
  else if compatMod6 f 2 then 2
  else if compatMod6 f 3 then 3
  else if compatMod6 f 4 then 4
  else 5

/-- Fast access to a move window inside two 18-blocks of `seq`. -/
def moveCol2 (a b : Sym) (r s t : Nat) : Move :=
  moveCol ((s + t) % 6) (col2 a b (r + (s + t) / 6))

theorem moveSeq_add_eq_moveCol2 (i t : Nat) (ht : t < 30) :
    moveSeq (i + t) =
      moveCol2 (seq ((i / 6) / 18)) (seq ((i / 6) / 18 + 1)) ((i / 6) % 18) (i % 6) t := by
  unfold moveSeq moveCol2
  have hmod : (i + t) % 6 = (i % 6 + t) % 6 := by omega
  have hdiv : (i + t) / 6 = i / 6 + (i % 6 + t) / 6 := by omega
  rw [hmod, hdiv]
  congr 1
  exact seq_twoBlock_add (i / 6) ((i % 6 + t) / 6) (by omega)

/-- Exhaustive kernel check: `decodeMod6` recovers the exact residue `s` on every 24-move factor. -/
theorem decodeMod6_exact_check :
    forAllSym (fun a => forAllSym (fun b =>
      forAllNat 18 (fun r => forAllNat 6 (fun s =>
        decodeMod6 (fun t => moveCol2 a b r s t) == s)))) = true := by
  decide

theorem decodeMod6_congr {f g : Nat → Move} (h : ∀ t < 24, f t = g t) :
    decodeMod6 f = decodeMod6 g := by
  have hblock : ∀ off ≤ 18, decodeMoveBlock f off = decodeMoveBlock g off := by
    intro off hoff
    unfold decodeMoveBlock
    rw [h off (by omega), h (off + 1) (by omega), h (off + 2) (by omega),
        h (off + 3) (by omega), h (off + 4) (by omega), h (off + 5) (by omega)]
  have hcomp : ∀ s < 6, compatMod6 f s = compatMod6 g s := by
    intro s hs
    unfold compatMod6
    by_cases hs0 : s = 0
    · subst hs0
      simp only [beq_self_eq_true, ↓reduceIte, hblock 0 (by omega), hblock 6 (by omega),
        hblock 12 (by omega), hblock 18 (by omega)]
    · have hb : (s == 0) = false := beq_false_of_ne hs0
      simp only [hb, Bool.false_eq_true, ↓reduceIte,
        hblock (6 - s) (by omega), hblock (12 - s) (by omega), hblock (18 - s) (by omega)]
      have hpre : ∀ b0 m, m ≤ 6 - s →
          forAllNat m (fun t => moveCol (s + t) b0 == f t) =
          forAllNat m (fun t => moveCol (s + t) b0 == g t) := by
        intro b0 m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          simp only [forAllNat, ih (by omega), h m (by omega)]
      have hsuf : ∀ b4 m, m ≤ s →
          forAllNat m (fun t => moveCol t b4 == f (24 - s + t)) =
          forAllNat m (fun t => moveCol t b4 == g (24 - s + t)) := by
        intro b4 m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          simp only [forAllNat, ih (by omega), h (24 - s + m) (by omega)]
      cases decodeMoveBlock g (6 - s) <;> cases decodeMoveBlock g (12 - s) <;>
        cases decodeMoveBlock g (18 - s) <;> simp only [Sym.all, List.any_cons, List.any_nil]
      all_goals
        simp only [hpre _ (6 - s) (Nat.le_refl _), hsuf _ s (Nat.le_refl _)]
  unfold decodeMod6
  rw [hcomp 0 (by omega), hcomp 1 (by omega), hcomp 2 (by omega),
      hcomp 3 (by omega), hcomp 4 (by omega)]

theorem decodeMod6_moveSeq (i : Nat) : decodeMod6 (fun t => moveSeq (i + t)) = i % 6 := by
  have h1 := decodeMod6_congr (f := fun t => moveSeq (i + t))
    (g := fun t => moveCol2 (seq ((i / 6) / 18)) (seq ((i / 6) / 18 + 1)) ((i / 6) % 18) (i % 6) t)
    (fun t ht => moveSeq_add_eq_moveCol2 i t (by omega))
  rw [h1]
  have h2 := forAllNat_spec (forAllNat_spec (forAllSym_spec (forAllSym_spec decodeMod6_exact_check
    (seq ((i / 6) / 18))) (seq ((i / 6) / 18 + 1))) ((i / 6) % 18) (Nat.mod_lt _ (by omega)))
    (i % 6) (Nat.mod_lt _ (by omega))
  exact beq_iff_eq.mp h2

/-- **Exact Mod-6 Synchronization Length 24:** any two equal length-24 factors of `moveSeq`
    start at the same position mod 6. -/
theorem moveSeq_sync_24 {i j : Nat}
    (heq : ∀ t < 24, moveSeq (i + t) = moveSeq (j + t)) : i % 6 = j % 6 := by
  rw [← decodeMod6_moveSeq i, ← decodeMod6_moveSeq j]
  exact decodeMod6_congr heq

/-- Length 23 is not enough: positions 276 (≡ 0 mod 6) and 97 (≡ 1 mod 6) share a 23-move factor. -/
theorem moveSeq_sync_23_not_enough :
    (∀ t < 23, moveSeq (276 + t) = moveSeq (97 + t)) ∧ 276 % 6 ≠ 97 % 6 := by
  refine ⟨?_, by omega⟩
  intro t ht
  rw [moveSeq_eq_small (276 + t) (by omega), moveSeq_eq_small (97 + t) (by omega)]
  have hchk : forAllNat 23 (fun t => moveSeqSmall (276 + t) == moveSeqSmall (97 + t)) = true := by
    decide
  exact beq_iff_eq.mp (forAllNat_spec hchk t ht)

/-! ### Exact Critical Exponent of `moveSeq`: ce(m) = 13/3 -/

/-- For 1 ≤ p ≤ 5, no repetition of period p exceeds exponent 13/3 (checked on 5-blocks). -/
theorem moveSeq_small_p_bound :
    forAllSym (fun a => forAllSym (fun b =>
      forAllNat 18 (fun r => forAllNat 6 (fun s =>
        forAllNat 5 (fun pm1 =>
          let p := pm1 + 1
          let rlim := (10 * p) / 3 + 1
          !(forAllNat rlim (fun t => moveCol2 a b r s t == moveCol2 a b r s (p + t)))))))) = true := by
  decide

/-- **Upper Bound ce(m) ≤ 13/3:** For EVERY i, p ≥ 1, r, if `moveSeq[i..i+r-1] = moveSeq[i+p..i+p+r-1]`,
    then `3 * (p + r) ≤ 13 * p`. -/
theorem moveSeq_critical_exponent_upper {i p r : Nat} (hp : p > 0)
    (hrep : ∀ t < r, moveSeq (i + t) = moveSeq (i + p + t)) :
    3 * (p + r) ≤ 13 * p := by
  by_cases hdiv : 6 ∣ p
  · -- Case 1: p = 6 * p' (p' ≥ 1) → descend to `critical_exponent_upper` on `seq`!
    obtain ⟨p', rfl⟩ := hdiv
    have hp' : p' > 0 := by omega
    by_cases hr11 : r ≤ 11
    · omega
    · -- Full 6-blocks inside [i, i + r): from j0 = (i + 5) / 6 to j1 = (i + r) / 6
      let j0 := (i + 5) / 6
      let j1 := (i + r) / 6
      have hj01 : j0 ≤ j1 := by omega
      have hseq_rep : IsRep j0 p' (j1 - j0) := by
        intro t ht
        apply moveCol_injective
        intro d hd
        have hpos : 6 * (j0 + t) + d = i + (6 * (j0 + t) + d - i) := by omega
        have hpos2 : 6 * (j0 + p' + t) + d = i + 6 * p' + (6 * (j0 + t) + d - i) := by omega
        have hlt : 6 * (j0 + t) + d - i < r := by omega
        have hm := hrep (6 * (j0 + t) + d - i) hlt
        rw [← hpos, ← hpos2, moveSeq_6 _ d hd, moveSeq_6 _ d hd] at hm
        exact hm
      have hce := critical_exponent_upper hp' hseq_rep
      -- 102 * (p' + (j1 - j0)) < 239 * p' => 102 * (j1 - j0) < 137 * p'
      -- And r ≤ 6 * (j1 - j0) + 10 => 102 * r ≤ 612 * (j1 - j0) + 1020 < 822 * p' + 1020 ≤ 1842 * p' < 2040 * p'
      omega
  · -- Case 2: 6 ∤ p
    by_cases hp6 : p ≥ 7
    · -- Sync length 24 gives r ≤ 23, and 3 * (p + 23) = 3p + 69 < 13p for p ≥ 7!
      have hr23 : r ≤ 23 := by
        by_cases hge : r ≥ 24
        · have hsync := moveSeq_sync_24 (i := i) (j := i + p) (fun t ht => hrep t (by omega))
          have : 6 ∣ p := by omega
          exact False.elim (hdiv this)
        · omega
      omega
    · -- 1 ≤ p ≤ 5 (since p > 0, p < 7, and 6 ∤ p!)
      have hp5 : p ≤ 5 := by
        have : p ≠ 6 := fun h => hdiv ⟨1, by omega⟩
        omega
      let rlim := (10 * p) / 3 + 1
      have hnot : r < rlim := by
        by_cases hge : r ≥ rlim
        · exfalso
          have h := forAllNat_spec (forAllNat_spec (forAllNat_spec
            (forAllSym_spec (forAllSym_spec moveSeq_small_p_bound
              (seq ((i / 6) / 18))) (seq ((i / 6) / 18 + 1)))
            ((i / 6) % 18) (Nat.mod_lt _ (by omega)))
            (i % 6) (Nat.mod_lt _ (by omega)))
            (p - 1) (by omega)
          have hpm1 : p - 1 + 1 = p := by omega
          simp only [hpm1] at h
          have hall : forAllNat rlim (fun t =>
              moveCol2 (seq ((i / 6) / 18)) (seq ((i / 6) / 18 + 1)) ((i / 6) % 18) (i % 6) t ==
              moveCol2 (seq ((i / 6) / 18)) (seq ((i / 6) / 18 + 1)) ((i / 6) % 18) (i % 6) (p + t)) = true := by
            suffices ∀ m ≤ rlim, forAllNat m (fun t =>
                moveCol2 (seq ((i / 6) / 18)) (seq ((i / 6) / 18 + 1)) ((i / 6) % 18) (i % 6) t ==
                moveCol2 (seq ((i / 6) / 18)) (seq ((i / 6) / 18 + 1)) ((i / 6) % 18) (i % 6) (p + t)) = true from
              this rlim (Nat.le_refl _)
            intro m hm
            induction m with
            | zero => rfl
            | succ m ih =>
              simp only [forAllNat, Bool.and_eq_true, beq_iff_eq]
              refine ⟨ih (by omega), ?_⟩
              rw [← moveSeq_add_eq_moveCol2 i m (by omega),
                  ← moveSeq_add_eq_moveCol2 i (p + m) (by omega)]
              have heq : i + (p + m) = i + p + m := by omega
              rw [heq]
              exact hrep m (by omega)
          dsimp only [rlim] at hall
          simp [hall] at h
        · omega
      omega

/-- **Attainment of ce(m) = 13/3:** at index 102 (`W(1)W(1)W(2)` = `ssRssRssRssRs`),
    period 3 repeats for run 10, giving length 13 and exponent 13/3. -/
theorem moveSeq_critical_exponent_attained :
    (∀ t < 10, moveSeq (102 + t) = moveSeq (102 + 3 + t)) ∧ 3 * (3 + 10) = 13 * 3 := by
  refine ⟨?_, by omega⟩
  intro t ht
  rw [moveSeq_eq_small (102 + t) (by omega), moveSeq_eq_small (102 + 3 + t) (by omega)]
  have hchk : forAllNat 10 (fun t => moveSeqSmall (102 + t) == moveSeqSmall (102 + 3 + t)) = true := by
    decide
  exact beq_iff_eq.mp (forAllNat_spec hchk t ht)

/-! ### Theorem 7.1: `moveSeq` is NOT Purely Morphic -/

/-- `seq` has NO prefix squares of any positive length L ≥ 1. -/
theorem no_prefix_square_seq (L : Nat) (hL : L ≥ 1) :
    ¬ (∀ t < L, seq t = seq (L + t)) := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro hsq
    by_cases h18 : 18 ∣ L
    · obtain ⟨L', rfl⟩ := h18
      have hL' : L' ≥ 1 := by omega
      apply ih L' (by omega) hL'
      intro t ht
      apply col_injective
      intro d hd
      have h := hsq (18 * t + d) (by omega)
      have heq : 18 * L' + (18 * t + d) = 18 * (L' + t) + d := by omega
      rw [heq, seq_18 t d hd, seq_18 (L' + t) d hd] at h
      exact h
    · by_cases hge7 : L ≥ 7
      · have hsync := sync_length_7 (i := 0) (j := L) (fun t ht => by
          simpa using hsq t (by omega))
        exact h18 ⟨L / 18, by omega⟩
      · -- 1 ≤ L ≤ 6: checked directly on seq[0..11]
        have hchk : forAllNat 6 (fun lm1 =>
            let l := lm1 + 1
            !(forAllNat l (fun t => seqSmall t == seqSmall (l + t)))) = true := by decide
        have h := forAllNat_spec hchk (L - 1) (by omega)
        have hlm1 : L - 1 + 1 = L := by omega
        simp only [hlm1] at h
        have hall : forAllNat L (fun t => seqSmall t == seqSmall (L + t)) = true := by
          suffices ∀ m ≤ L, forAllNat m (fun t => seqSmall t == seqSmall (L + t)) = true from
            this L (Nat.le_refl L)
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            simp only [forAllNat, Bool.and_eq_true, beq_iff_eq]
            refine ⟨ihm (by omega), ?_⟩
            rw [← seq_eq_seqSmall m (by omega), ← seq_eq_seqSmall (L + m) (by omega)]
            exact hsq m (by omega)
        simp [hall] at h

/-- The ONLY positive prefix squares of `moveSeq` have lengths L = 1 (`ss`) and L = 3 (`ssRssR`). -/
theorem moveSeq_prefix_squares {L : Nat} (hL : L ≥ 1)
    (hsq : ∀ t < L, moveSeq t = moveSeq (L + t)) : L = 1 ∨ L = 3 := by
  by_cases h6 : 6 ∣ L
  · obtain ⟨L', rfl⟩ := h6
    exfalso
    apply no_prefix_square_seq L' (by omega)
    intro t ht
    apply moveCol_injective
    intro d hd
    have h := hsq (6 * t + d) (by omega)
    have heq : 6 * L' + (6 * t + d) = 6 * (L' + t) + d := by omega
    rw [heq, moveSeq_6 t d hd, moveSeq_6 (L' + t) d hd] at h
    exact h
  · have hlt24 : L < 24 := by
      by_cases hge : L ≥ 24
      · have hsync := moveSeq_sync_24 (i := 0) (j := L) (fun t ht => by
          simpa using hsq t (by omega))
        exact False.elim (h6 ⟨L / 6, by omega⟩)
      · omega
    have hchk : forAllNat 23 (fun lm1 =>
        let l := lm1 + 1
        l == 1 || l == 3 || !(forAllNat l (fun t => moveSeqSmall t == moveSeqSmall (l + t)))) = true := by
      decide
    have h := forAllNat_spec hchk (L - 1) (by omega)
    have hlm1 : L - 1 + 1 = L := by omega
    simp only [hlm1] at h
    have hall : forAllNat L (fun t => moveSeqSmall t == moveSeqSmall (L + t)) = true := by
      suffices ∀ m ≤ L, forAllNat m (fun t => moveSeqSmall t == moveSeqSmall (L + t)) = true from
        this L (Nat.le_refl L)
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [forAllNat, Bool.and_eq_true, beq_iff_eq]
        refine ⟨ihm (by omega), ?_⟩
        rw [← moveSeq_eq_small m (by omega), ← moveSeq_eq_small (L + m) (by omega)]
        exact hsq m (by omega)
    simp only [hall, Bool.not_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
    exact h

/-- A morphism `h : Move → List Move` fixes `moveSeq` if for every prefix `m[0..N-1]`,
    its morphic image `h(m[0..N-1])` is a prefix of `moveSeq`. -/
def applyMoveMorph (h : Move → List Move) (w : List Move) : List Move :=
  w.flatMap h

def FixesMoveSeq (h : Move → List Move) : Prop :=
  ∀ N : Nat, ∀ t (ht : t < (applyMoveMorph h (moveWindow 0 N)).length),
    (applyMoveMorph h (moveWindow 0 N))[t] = moveSeq t

/-- Helper: concrete evaluation of `moveWindow 0 N` for small `N`. -/
theorem moveWindow_eq_small (N : Nat) (hN : N < 1944) :
    moveWindow 0 N = (List.range N).map moveSeqSmall := by
  unfold moveWindow
  apply List.map_congr_left
  intro t ht
  rw [Nat.zero_add]
  exact moveSeq_eq_small t (by have := List.mem_range.mp ht; omega)

/-- O(N) check whether a list of moves differs from `moveSeqSmall` starting at `idx`. -/
def listDiffsFrom (idx : Nat) : List Move → Bool
  | [] => false
  | x :: xs => (x != moveSeqSmall idx) || listDiffsFrom (idx + 1) xs

theorem listDiffsFrom_spec : ∀ (l : List Move) (idx : Nat),
    listDiffsFrom idx l = true → ∃ t, ∃ (ht : t < l.length), l[t] ≠ moveSeqSmall (idx + t) := by
  intro l
  induction l with
  | nil => intro idx h; simp [listDiffsFrom] at h
  | cons x xs ih =>
    intro idx h
    simp only [listDiffsFrom, Bool.or_eq_true, bne_iff_ne] at h
    rcases h with hne | hrest
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using hne⟩
    · obtain ⟨t, ht, hne⟩ := ih (idx + 1) hrest
      refine ⟨t + 1, Nat.succ_lt_succ ht, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hne

/-- Helper: concrete check that a morphism with `h .s = wS` and `h .R = moveWindow pR L`
    cannot fix `moveSeq` on prefix length 15. -/
def morphFailsOn15 (wS : List Move) (pR L : Nat) : Bool :=
  let wR := (List.range L).map (fun t => moveSeqSmall (pR + t))
  let h : Move → List Move := fun m => match m with | .s => wS | .R => wR
  let img := ((List.range 15).map moveSeqSmall).flatMap h
  listDiffsFrom 0 img

theorem morphFails_hS_len1 :
    forAllNat 24 (fun L => L == 1 || morphFailsOn15 [.s] 2 L) = true := by
  decide

theorem morphFails_hS_len3 :
    forAllNat 24 (fun L => morphFailsOn15 [.s, .s, .R] 6 L) = true := by
  decide

/-- Helper: extracting an occurrence of `h .R` from `applyMoveMorph h (moveWindow 0 N)`. -/
theorem fixes_eq_prefix (h : Move → List Move) (hfix : FixesMoveSeq h)
    {N : Nat} {pre mid suf : List Move}
    (himg : applyMoveMorph h (moveWindow 0 N) = pre ++ mid ++ suf) :
    ∀ t (ht : t < mid.length), mid[t] = moveSeq (pre.length + t) := by
  intro t ht
  have hlt : pre.length + t < (applyMoveMorph h (moveWindow 0 N)).length := by
    rw [himg, List.length_append, List.length_append]; omega
  have hget := hfix N (pre.length + t) hlt
  simp only [himg, List.append_assoc, List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem_append_left ht] at hget
  exact hget

/-- **Theorem 7.1 (`moveSeq` is NOT Purely Morphic):**
    No non-empty, non-identity morphism `h : {s, R}* → {s, R}*` (even erasing on one letter)
    fixes the move sequence `moveSeq`. -/
theorem moveSeq_not_purely_morphic (h : Move → List Move)
    (hnonempty : h .s ≠ [] ∨ h .R ≠ [])
    (hnontriv : h .s ≠ [.s] ∨ h .R ≠ [.R]) :
    ¬ FixesMoveSeq h := by
  intro hfix
  have hm2 : moveWindow 0 2 = [.s, .s] := by rw [moveWindow_eq_small 2 (by omega)]; decide
  have hm8 : moveWindow 0 8 = [.s, .s, .R, .s, .s, .R, .s, .R] := by
    rw [moveWindow_eq_small 8 (by omega)]; decide
  have hm12 : moveWindow 0 12 = [.s, .s, .R, .s, .s, .R, .s, .R, .s, .s, .R, .s] := by
    rw [moveWindow_eq_small 12 (by omega)]; decide
  -- Helper: from `morphFailsOn15 wS pR L = true` and `h .s = wS`, `h .R = moveWindow pR L`, derive False
  have hfail_elim : ∀ (wS : List Move) (pR L : Nat),
      pR + L < 1944 → 15 * (wS.length + L) < 1944 →
      h .s = wS → h .R = (List.range L).map (fun t => moveSeqSmall (pR + t)) →
      morphFailsOn15 wS pR L = true → False := by
    intro wS pR L _ hbound hS hR hfail
    unfold morphFailsOn15 at hfail
    obtain ⟨t, ht_lt, hne⟩ := listDiffsFrom_spec _ 0 hfail
    simp only [Nat.zero_add] at hne
    have hfn : h = (fun m => match m with | .s => wS | .R => (List.range L).map (fun t => moveSeqSmall (pR + t))) := by
      funext m; cases m <;> assumption
    have hmw15 : moveWindow 0 15 = (List.range 15).map moveSeqSmall := moveWindow_eq_small 15 (by omega)
    have himg_eq : applyMoveMorph h (moveWindow 0 15) =
        ((List.range 15).map moveSeqSmall).flatMap (fun m => match m with
          | .s => wS | .R => (List.range L).map (fun t => moveSeqSmall (pR + t))) := by
      unfold applyMoveMorph; rw [hmw15, hfn]
    have ht_lt' : t < (applyMoveMorph h (moveWindow 0 15)).length := by rw [himg_eq]; exact ht_lt
    have hfix15 := hfix 15 t ht_lt'
    have hlen_bound : (applyMoveMorph h (moveWindow 0 15)).length ≤ 15 * (wS.length + L) := by
      rw [himg_eq]
      have hsub : ∀ (l : List Move),
          (l.flatMap (fun m => match m with
            | .s => wS | .R => (List.range L).map (fun t => moveSeqSmall (pR + t)))).length ≤
          l.length * (wS.length + L) := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          cases x
          · dsimp only; omega
          · simp only [List.length_map, List.length_range]; omega
      have h15 := hsub ((List.range 15).map moveSeqSmall)
      simp only [List.length_map, List.length_range] at h15
      exact h15
    have ht_small : t < 1944 := by omega
    rw [moveSeq_eq_small t ht_small] at hfix15
    apply hne
    simpa [himg_eq] using hfix15
  -- Case split on `(h .s).length`
  by_cases hs0 : h .s = []
  · -- Case 1: h .s = [], so h .R ≠ []
    have hRne : h .R ≠ [] := hnonempty.resolve_left (fun h => h hs0)
    have hRlen : (h .R).length ≥ 1 := List.length_pos_iff.mpr hRne
    -- h(moveWindow 0 12) = h .R ++ h .R ++ h .R ++ h .R
    have himg12 : applyMoveMorph h (moveWindow 0 12) = h .R ++ h .R ++ h .R ++ h .R := by
      unfold applyMoveMorph; rw [hm12]; simp [hs0, List.append_assoc]
    have hsq : ∀ t < (h .R).length, moveSeq t = moveSeq ((h .R).length + t) := by
      intro t ht
      have h1 := fixes_eq_prefix h hfix (pre := []) (mid := h .R) (suf := h .R ++ h .R ++ h .R)
        (by rw [himg12]; simp [List.append_assoc]) t ht
      have h2 := fixes_eq_prefix h hfix (pre := h .R) (mid := h .R) (suf := h .R ++ h .R)
        (by rw [himg12]; simp [List.append_assoc]) t ht
      simp at h1; rw [← h1, h2]
    rcases moveSeq_prefix_squares hRlen hsq with hlen1 | hlen3
    · have hR_eq : h .R = [.s] := by
        have h1 := fixes_eq_prefix h hfix (pre := []) (mid := h .R) (suf := h .R ++ h .R ++ h .R)
          (by rw [himg12]; simp [List.append_assoc])
        apply List.ext_getElem (by rw [hlen1]; rfl)
        intro t ht1 _
        have ht0 : t = 0 := by omega
        subst ht0
        have hget := h1 0 ht1
        simp only [List.length_nil, Nat.zero_add] at hget
        rw [hget, moveSeq_eq_small 0 (by omega)]
        simp only [List.getElem_cons_zero]; decide
      have h3 := hfix 12 2 (by rw [himg12, hR_eq]; decide)
      simp only [himg12, hR_eq] at h3
      have hm2v : moveSeq 2 = .R := by rw [moveSeq_eq_small 2 (by omega)]; decide
      rw [hm2v] at h3; cases h3
    · have hR_eq : h .R = [.s, .s, .R] := by
        have h1 := fixes_eq_prefix h hfix (pre := []) (mid := h .R) (suf := h .R ++ h .R ++ h .R)
          (by rw [himg12]; simp [List.append_assoc])
        apply List.ext_getElem (by rw [hlen3]; rfl)
        intro t ht1 _
        have hget := h1 t ht1
        simp only [List.length_nil, Nat.zero_add] at hget
        rw [hget, moveSeq_eq_small t (by omega)]
        have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;> decide
      have h7 := hfix 12 7 (by rw [himg12, hR_eq]; decide)
      simp only [himg12, hR_eq] at h7
      have hm7v : moveSeq 7 = .R := by rw [moveSeq_eq_small 7 (by omega)]; decide
      rw [hm7v] at h7; cases h7
  · -- Case 2: h .s ≠ [] → h .s ++ h .s is a prefix square!
    have hSlen : (h .s).length ≥ 1 := List.length_pos_iff.mpr hs0
    have himg2 : applyMoveMorph h (moveWindow 0 2) = h .s ++ h .s := by
      unfold applyMoveMorph; rw [hm2]; simp
    have hsq : ∀ t < (h .s).length, moveSeq t = moveSeq ((h .s).length + t) := by
      intro t ht
      have h1 := fixes_eq_prefix h hfix (pre := []) (mid := h .s) (suf := h .s)
        (by rw [himg2]; simp) t ht
      have h2 := fixes_eq_prefix h hfix (pre := h .s) (mid := h .s) (suf := [])
        (by rw [himg2]; simp) t ht
      simp at h1; rw [← h1, h2]
    rcases moveSeq_prefix_squares hSlen hsq with hlen1 | hlen3
    · -- Subcase 2a: |h .s| = 1 ⇒ h .s = [.s]
      have hS_eq : h .s = [.s] := by
        have h1 := fixes_eq_prefix h hfix (pre := []) (mid := h .s) (suf := h .s)
          (by rw [himg2]; simp)
        apply List.ext_getElem (by rw [hlen1]; rfl)
        intro t ht1 _
        have ht0 : t = 0 := by omega
        subst ht0
        have hget := h1 0 ht1
        simp only [List.length_nil, Nat.zero_add] at hget
        rw [hget, moveSeq_eq_small 0 (by omega)]
        simp only [List.getElem_cons_zero]; decide
      have hR_ne : h .R ≠ [.R] := hnontriv.resolve_left (fun h => h hS_eq)
      -- Expand h(moveWindow 0 8) = [s, s] ++ h R ++ [s, s] ++ h R ++ [s] ++ h R
      have himg8 : applyMoveMorph h (moveWindow 0 8) =
          [.s, .s] ++ h .R ++ [.s, .s] ++ h .R ++ [.s] ++ h .R := by
        unfold applyMoveMorph; rw [hm8]; simp [hS_eq, List.append_assoc]
      let L := (h .R).length
      have hocc1 : ∀ t (ht : t < L), (h .R)[t] = moveSeq (2 + t) := by
        intro t ht
        have := fixes_eq_prefix h hfix (pre := [.s, .s]) (mid := h .R)
          (suf := [.s, .s] ++ h .R ++ [.s] ++ h .R)
          (by rw [himg8]; simp [List.append_assoc]) t ht
        simpa using this
      have hocc2 : ∀ t (ht : t < L), (h .R)[t] = moveSeq (4 + L + t) := by
        intro t ht
        have := fixes_eq_prefix h hfix (pre := [.s, .s] ++ h .R ++ [.s, .s]) (mid := h .R)
          (suf := [.s] ++ h .R)
          (by rw [himg8]; simp [List.append_assoc]) t ht
        simpa [L, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      have hocc3 : ∀ t (ht : t < L), (h .R)[t] = moveSeq (5 + 2 * L + t) := by
        intro t ht
        have := fixes_eq_prefix h hfix (pre := [.s, .s] ++ h .R ++ [.s, .s] ++ h .R ++ [.s])
          (mid := h .R) (suf := [])
          (by rw [himg8]; simp [List.append_assoc]) t ht
        have hlen_pre : ([Move.s, Move.s] ++ h .R ++ [Move.s, Move.s] ++ h .R ++ [Move.s]).length = 5 + 2 * L := by
          simp [L]; omega
        rw [hlen_pre] at this
        exact this
      have hL_lt24 : L < 24 := by
        by_cases hge : L ≥ 24
        · have hs12 := moveSeq_sync_24 (i := 2) (j := 4 + L) (fun t ht => by
            rw [← hocc1 t (by omega), hocc2 t (by omega)])
          have hs13 := moveSeq_sync_24 (i := 2) (j := 5 + 2 * L) (fun t ht => by
            rw [← hocc1 t (by omega), hocc3 t (by omega)])
          omega
        · omega
      have hL_ne1 : L ≠ 1 := by
        intro hL1
        apply hR_ne
        apply List.ext_getElem (by rw [show (h .R).length = L from rfl, hL1]; rfl)
        intro t ht1 _
        have ht0 : t = 0 := by omega
        subst ht0
        rw [hocc1 0 ht1, moveSeq_eq_small 2 (by omega)]
        simp only [List.getElem_cons_zero]; decide
      have hR_eq : h .R = (List.range L).map (fun t => moveSeqSmall (2 + t)) := by
        apply List.ext_getElem (by simp [L])
        intro t ht1 _
        simp only [List.getElem_map, List.getElem_range]
        rw [hocc1 t ht1, moveSeq_eq_small (2 + t) (by omega)]
      have hchk := forAllNat_spec morphFails_hS_len1 L hL_lt24
      simp only [Bool.or_eq_true, beq_iff_eq] at hchk
      have hfail : morphFailsOn15 [.s] 2 L = true := hchk.resolve_left hL_ne1
      exact hfail_elim [.s] 2 L (by omega) (by simp; omega) hS_eq hR_eq hfail
    · -- Subcase 2b: |h .s| = 3 ⇒ h .s = [.s, .s, .R]
      have hS_eq : h .s = [.s, .s, .R] := by
        have h1 := fixes_eq_prefix h hfix (pre := []) (mid := h .s) (suf := h .s)
          (by rw [himg2]; simp)
        apply List.ext_getElem (by rw [hlen3]; rfl)
        intro t ht1 _
        have hget := h1 t ht1
        simp only [List.length_nil, Nat.zero_add] at hget
        rw [hget, moveSeq_eq_small t (by omega)]
        have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;> decide
      have himg8 : applyMoveMorph h (moveWindow 0 8) =
          [.s, .s, .R, .s, .s, .R] ++ h .R ++ [.s, .s, .R, .s, .s, .R] ++ h .R ++ [.s, .s, .R] ++ h .R := by
        unfold applyMoveMorph; rw [hm8]; simp [hS_eq, List.append_assoc]
      let L := (h .R).length
      have hocc1 : ∀ t (ht : t < L), (h .R)[t] = moveSeq (6 + t) := by
        intro t ht
        have := fixes_eq_prefix h hfix (pre := [.s, .s, .R, .s, .s, .R]) (mid := h .R)
          (suf := [.s, .s, .R, .s, .s, .R] ++ h .R ++ [.s, .s, .R] ++ h .R)
          (by rw [himg8]; simp [List.append_assoc]) t ht
        simpa using this
      have hocc2 : ∀ t (ht : t < L), (h .R)[t] = moveSeq (12 + L + t) := by
        intro t ht
        have := fixes_eq_prefix h hfix
          (pre := [.s, .s, .R, .s, .s, .R] ++ h .R ++ [.s, .s, .R, .s, .s, .R]) (mid := h .R)
          (suf := [.s, .s, .R] ++ h .R)
          (by rw [himg8]; simp [List.append_assoc]) t ht
        have hlen_pre : ([Move.s, Move.s, Move.R, Move.s, Move.s, Move.R] ++ h .R ++
            [Move.s, Move.s, Move.R, Move.s, Move.s, Move.R]).length = 12 + L := by
          simp [L]; omega
        rw [hlen_pre] at this
        exact this
      have hocc3 : ∀ t (ht : t < L), (h .R)[t] = moveSeq (15 + 2 * L + t) := by
        intro t ht
        have := fixes_eq_prefix h hfix
          (pre := [.s, .s, .R, .s, .s, .R] ++ h .R ++ [.s, .s, .R, .s, .s, .R] ++ h .R ++ [.s, .s, .R])
          (mid := h .R) (suf := [])
          (by rw [himg8]; simp [List.append_assoc]) t ht
        have hlen_pre : ([Move.s, Move.s, Move.R, Move.s, Move.s, Move.R] ++ h .R ++
            [Move.s, Move.s, Move.R, Move.s, Move.s, Move.R] ++ h .R ++ [Move.s, Move.s, Move.R]).length = 15 + 2 * L := by
          simp [L]; omega
        rw [hlen_pre] at this
        exact this
      have hL_lt24 : L < 24 := by
        by_cases hge : L ≥ 24
        · have hs12 := moveSeq_sync_24 (i := 6) (j := 12 + L) (fun t ht => by
            rw [← hocc1 t (by omega), hocc2 t (by omega)])
          have hs13 := moveSeq_sync_24 (i := 6) (j := 15 + 2 * L) (fun t ht => by
            rw [← hocc1 t (by omega), hocc3 t (by omega)])
          omega
        · omega
      have hR_eq : h .R = (List.range L).map (fun t => moveSeqSmall (6 + t)) := by
        apply List.ext_getElem (by simp [L])
        intro t ht1 _
        simp only [List.getElem_map, List.getElem_range]
        rw [hocc1 t ht1, moveSeq_eq_small (6 + t) (by omega)]
      have hfail := forAllNat_spec morphFails_hS_len3 L hL_lt24
      exact hfail_elim [.s, .s, .R] 6 L (by omega) (by simp; omega) hS_eq hR_eq hfail

end DihedralSeq
