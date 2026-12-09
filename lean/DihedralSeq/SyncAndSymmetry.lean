/-
  DihedralSeq/SyncAndSymmetry.lean
  Exact 2-factors & 3-factors, '123'-uniqueness, exact mod-18 synchronization length 7,
  universal aperiodicity proof (Theorem 3.1), antimorphic involution symmetry Θ
  (Theorem 3.2), and complete palindromic classification: max odd length 3, max even
  length 36, exact total count 108 (Theorem 3.3).
-/
import DihedralSeq.Basic

namespace DihedralSeq

/-! ### Multi-block window access helpers -/

def col2 (a b : Sym) (k : Nat) : Sym :=
  if k < 18 then col k a else col (k - 18) b

def col3 (a b c : Sym) (k : Nat) : Sym :=
  if k < 18 then col k a
  else if k < 36 then col (k - 18) b
  else col (k - 36) c

/-- Three blocks plus index 54 (which is column 0 of the 4th block, always constant `1`!). -/
def col3plus (a b c : Sym) (k : Nat) : Sym :=
  if k < 54 then col3 a b c k else .s1

def col4 (a b c d : Sym) (k : Nat) : Sym :=
  if k < 18 then col k a
  else if k < 36 then col (k - 18) b
  else if k < 54 then col (k - 36) c
  else col (k - 54) d

theorem seq_twoBlock (q k : Nat) (hk : k < 36) :
    seq (18 * q + k) = col2 (seq q) (seq (q + 1)) k := by
  unfold col2
  by_cases h18 : k < 18
  · simp [h18, seq_18 q k h18]
  · simp only [h18, ↓reduceIte]
    have heq : 18 * q + k = 18 * (q + 1) + (k - 18) := by omega
    rw [heq, seq_18 (q + 1) (k - 18) (by omega)]

theorem seq_twoBlock_add (i t : Nat) (ht : t ≤ 18) :
    seq (i + t) = col2 (seq (i / 18)) (seq (i / 18 + 1)) (i % 18 + t) := by
  have h := seq_twoBlock (i / 18) (i % 18 + t) (by omega)
  have heq : 18 * (i / 18) + (i % 18 + t) = i + t := by omega
  rw [heq] at h
  exact h

theorem seq_twoBlock_self (i : Nat) :
    seq i = col2 (seq (i / 18)) (seq (i / 18 + 1)) (i % 18) := by
  simpa using seq_twoBlock_add i 0 (by omega)

theorem seq_threeBlock (q k : Nat) (hk : k < 54) :
    seq (18 * q + k) = col3 (seq q) (seq (q + 1)) (seq (q + 2)) k := by
  unfold col3
  by_cases h18 : k < 18
  · simp [h18, seq_18 q k h18]
  · by_cases h36 : k < 36
    · simp only [h18, h36, ↓reduceIte]
      have heq : 18 * q + k = 18 * (q + 1) + (k - 18) := by omega
      rw [heq, seq_18 (q + 1) (k - 18) (by omega)]
    · simp only [h18, h36, ↓reduceIte]
      have heq : 18 * q + k = 18 * (q + 2) + (k - 36) := by omega
      rw [heq, seq_18 (q + 2) (k - 36) (by omega)]

theorem seq_threeBlockPlus (q k : Nat) (hk : k < 55) :
    seq (18 * q + k) = col3plus (seq q) (seq (q + 1)) (seq (q + 2)) k := by
  unfold col3plus
  by_cases h54 : k < 54
  · simp [h54, seq_threeBlock q k h54]
  · have hk54 : k = 54 := by omega
    subst hk54
    simp only [Nat.lt_irrefl, ↓reduceIte]
    have heq : 18 * q + 54 = 18 * (q + 3) := by omega
    rw [heq, seq_col0]

theorem seq_fourBlock (q k : Nat) (hk : k < 72) :
    seq (18 * q + k) = col4 (seq q) (seq (q + 1)) (seq (q + 2)) (seq (q + 3)) k := by
  unfold col4
  by_cases h18 : k < 18
  · simp [h18, seq_18 q k h18]
  · by_cases h36 : k < 36
    · simp only [h18, h36, ↓reduceIte]
      have heq : 18 * q + k = 18 * (q + 1) + (k - 18) := by omega
      rw [heq, seq_18 (q + 1) (k - 18) (by omega)]
    · by_cases h54 : k < 54
      · simp only [h18, h36, h54, ↓reduceIte]
        have heq : 18 * q + k = 18 * (q + 2) + (k - 36) := by omega
        rw [heq, seq_18 (q + 2) (k - 36) (by omega)]
      · simp only [h18, h36, h54, ↓reduceIte]
        have heq : 18 * q + k = 18 * (q + 3) + (k - 54) := by omega
        rw [heq, seq_18 (q + 3) (k - 54) (by omega)]

/-- Fast concrete evaluator for `seq n` when `n < 324`. -/
def seqSmall (n : Nat) : Sym :=
  col (n % 18) (col (n / 18) .s1)

theorem seq_eq_seqSmall (n : Nat) (hn : n < 324) : seq n = seqSmall n := by
  unfold seqSmall
  rw [seq_div_mod n, seq_div_mod (n / 18)]
  have hq : n / 18 / 18 = 0 := by omega
  rw [hq, seq_0]
  have hm : n / 18 % 18 = n / 18 := by omega
  rw [hm]

/-! ### Exact 2-factors (all 9 pairs) and exact 3-factors (all 24 non-constant triples) -/

def pairWitness : Sym → Sym → Nat
  | .s1, .s1 => 17
  | .s1, .s2 => 0
  | .s1, .s3 => 12
  | .s2, .s1 => 9
  | .s2, .s2 => 8
  | .s2, .s3 => 1
  | .s3, .s1 => 4
  | .s3, .s2 => 2
  | .s3, .s3 => 32

theorem pairWitness_ok (a b : Sym) :
    seq (pairWitness a b) = a ∧ seq (pairWitness a b + 1) = b := by
  have hchk : forAllSym (fun a => forAllSym (fun b =>
      let i := pairWitness a b
      (i + 1 < 324) && (seqSmall i == a) && (seqSmall (i + 1) == b))) = true := by decide
  have h := forAllSym_spec (forAllSym_spec hchk a) b
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [seq_eq_seqSmall _ (by omega), seq_eq_seqSmall _ h.1.1]
  exact ⟨h.1.2, h.2⟩

theorem all_pairs_occur (a b : Sym) : ∃ i, seq i = a ∧ seq (i + 1) = b :=
  ⟨pairWitness a b, pairWitness_ok a b⟩

/-- Forbidden 3-factors: three identical consecutive letters never occur in x. -/
theorem no_triple_same (i : Nat) : ¬ (seq i = seq (i + 1) ∧ seq (i + 1) = seq (i + 2)) := by
  intro ⟨h1, h2⟩
  have hchk : forAllSym (fun a => forAllSym (fun b => forAllNat 18 (fun r =>
      !(col2 a b r == col2 a b (r + 1) && col2 a b (r + 1) == col2 a b (r + 2))))) = true := by
    decide
  have h := forAllNat_spec (forAllSym_spec (forAllSym_spec hchk (seq (i / 18))) (seq (i / 18 + 1)))
    (i % 18) (Nat.mod_lt i (by omega))
  rw [seq_twoBlock_self i, seq_twoBlock_add i 1 (by omega)] at h1
  rw [seq_twoBlock_add i 1 (by omega), seq_twoBlock_add i 2 (by omega)] at h2
  simp [h1, h2] at h

def isNonConstTriple (a b c : Sym) : Bool :=
  !(a == b && b == c)

theorem isNonConstTriple_seq (i : Nat) :
    isNonConstTriple (seq i) (seq (i + 1)) (seq (i + 2)) = true := by
  unfold isNonConstTriple
  have h := no_triple_same i
  cases h1 : seq i == seq (i + 1) <;> cases h2 : seq (i + 1) == seq (i + 2) <;> simp_all

/-- Every non-constant triple (a, b, c) occurs in x (inside the first 324 terms). -/
theorem all_nonconst_triples_occur (a b c : Sym) (hnc : isNonConstTriple a b c = true) :
    ∃ i < 322, seq i = a ∧ seq (i + 1) = b ∧ seq (i + 2) = c := by
  have hchk : forAllSym (fun a => forAllSym (fun b => forAllSym (fun c =>
      !isNonConstTriple a b c ||
      existsNat 18 (fun q => existsNat 18 (fun r =>
        let idx := 18 * q + r
        (idx + 2 < 324) &&
        (seqSmall idx == a) && (seqSmall (idx + 1) == b) && (seqSmall (idx + 2) == c)))))) = true := by
    decide
  have h := forAllSym_spec (forAllSym_spec (forAllSym_spec hchk a) b) c
  simp only [hnc, Bool.not_true, Bool.false_or] at h
  obtain ⟨q, hq, hinner⟩ := existsNat_spec h
  obtain ⟨r, hr, hmatch⟩ := existsNat_spec hinner
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmatch
  refine ⟨18 * q + r, by omega, ?_, ?_, ?_⟩
  · rw [seq_eq_seqSmall _ (by omega)]; exact hmatch.1.1.2
  · rw [seq_eq_seqSmall _ (by omega)]; exact hmatch.1.2
  · rw [seq_eq_seqSmall _ (by omega)]; exact hmatch.2

/-! ### Uniqueness of `123` and exact synchronization length L = 7 -/

/-- `123` occurs at index i in x if and only if 18 ∣ i. -/
theorem occurs_123_iff (i : Nat) :
    (seq i = .s1 ∧ seq (i + 1) = .s2 ∧ seq (i + 2) = .s3) ↔ i % 18 = 0 := by
  constructor
  · intro ⟨h0, h1, h2⟩
    have hchk : forAllSym (fun a => forAllSym (fun b => forAllNat 18 (fun r =>
        !(col2 a b r == .s1 && col2 a b (r + 1) == .s2 && col2 a b (r + 2) == .s3) ||
        (r == 0)))) = true := by decide
    have h := forAllNat_spec (forAllSym_spec (forAllSym_spec hchk (seq (i / 18))) (seq (i / 18 + 1)))
      (i % 18) (Nat.mod_lt i (by omega))
    rw [seq_twoBlock_self i] at h0
    rw [seq_twoBlock_add i 1 (by omega)] at h1
    rw [seq_twoBlock_add i 2 (by omega)] at h2
    simp [h0, h1, h2] at h
    exact h
  · intro hmod
    have e0 : i = 18 * (i / 18) := by omega
    have e1 : i + 1 = 18 * (i / 18) + 1 := by omega
    have e2 : i + 2 = 18 * (i / 18) + 2 := by omega
    exact ⟨by rw [e0]; exact seq_col0 _, by rw [e1]; exact seq_col1 _, by rw [e2]; exact seq_col2 _⟩

def sync7PairOk (a1 b1 a2 b2 : Sym) (r1 r2 : Nat) : Bool :=
  (r1 == r2) ||
  !(col2 a1 b1 r1 == col2 a2 b2 r2 &&
    col2 a1 b1 (r1 + 1) == col2 a2 b2 (r2 + 1) &&
    col2 a1 b1 (r1 + 2) == col2 a2 b2 (r2 + 2) &&
    col2 a1 b1 (r1 + 3) == col2 a2 b2 (r2 + 3) &&
    col2 a1 b1 (r1 + 4) == col2 a2 b2 (r2 + 4) &&
    col2 a1 b1 (r1 + 5) == col2 a2 b2 (r2 + 5) &&
    col2 a1 b1 (r1 + 6) == col2 a2 b2 (r2 + 6))

theorem sync7_bool :
    forAllSym (fun a1 => forAllSym (fun b1 =>
      forAllSym (fun a2 => forAllSym (fun b2 =>
        forAllNat 18 (fun r1 => forAllNat 18 (fun r2 =>
          sync7PairOk a1 b1 a2 b2 r1 r2)))))) = true := by
  decide

/-- Exact mod-18 synchronization at length 7. -/
theorem sync_length_7 {i j : Nat} (h : ∀ t < 7, seq (i + t) = seq (j + t)) :
    i % 18 = j % 18 := by
  have hok := forAllNat_spec
    (forAllNat_spec
      (forAllSym_spec (forAllSym_spec (forAllSym_spec (forAllSym_spec sync7_bool
        (seq (i / 18))) (seq (i / 18 + 1))) (seq (j / 18))) (seq (j / 18 + 1)))
      (i % 18) (Nat.mod_lt i (by omega)))
    (j % 18) (Nat.mod_lt j (by omega))
  have hm : ∀ t < 7,
      col2 (seq (i / 18)) (seq (i / 18 + 1)) (i % 18 + t) =
      col2 (seq (j / 18)) (seq (j / 18 + 1)) (j % 18 + t) := by
    intro t ht
    have ei : i + t = 18 * (i / 18) + (i % 18 + t) := by omega
    have ej : j + t = 18 * (j / 18) + (j % 18 + t) := by omega
    have hst := h t ht
    rw [ei, ej, seq_twoBlock _ _ (by omega), seq_twoBlock _ _ (by omega)] at hst
    exact hst
  have h0 := hm 0 (by omega)
  have h1 := hm 1 (by omega)
  have h2 := hm 2 (by omega)
  have h3 := hm 3 (by omega)
  have h4 := hm 4 (by omega)
  have h5 := hm 5 (by omega)
  have h6 := hm 6 (by omega)
  unfold sync7PairOk at hok
  simp only [Nat.add_zero] at h0
  simp [h0, h1, h2, h3, h4, h5, h6] at hok
  exact hok

/-- Minimality of synchronization length 7 (`231312` occurs at 3 and 48 ≡ 12 mod 18). -/
theorem sync_length_6_not_enough :
    ∃ i j, (∀ t < 6, seq (i + t) = seq (j + t)) ∧ i % 18 ≠ j % 18 := by
  refine ⟨3, 48, ?_, by omega⟩
  intro t ht
  rw [seq_eq_seqSmall (3 + t) (by omega), seq_eq_seqSmall (48 + t) (by omega)]
  have hchk : forAllNat 6 (fun t => seqSmall (3 + t) == seqSmall (48 + t)) = true := by decide
  exact beq_iff_eq.mp (forAllNat_spec hchk t ht)

/-! ### Theorem 3.1: Aperiodicity -/

theorem not_eventually_periodic (p : Nat) (hp : p > 0) (N : Nat) :
    ¬ ∀ n ≥ N, seq (n + p) = seq n := by
  induction p using Nat.strongRecOn generalizing N with
  | ind p ih =>
    intro hper
    let q0 := N / 18 + 1
    have h0 := hper (18 * q0) (by omega)
    have h1 := hper (18 * q0 + 1) (by omega)
    have h2 := hper (18 * q0 + 2) (by omega)
    rw [seq_col0] at h0; rw [seq_col1] at h1; rw [seq_col2] at h2
    have h123 : seq (18 * q0 + p) = .s1 ∧ seq (18 * q0 + p + 1) = .s2 ∧
        seq (18 * q0 + p + 2) = .s3 := by
      refine ⟨h0, ?_, ?_⟩
      · have : 18 * q0 + p + 1 = 18 * q0 + 1 + p := by omega
        rw [this]; exact h1
      · have : 18 * q0 + p + 2 = 18 * q0 + 2 + p := by omega
        rw [this]; exact h2
    have hmod := (occurs_123_iff (18 * q0 + p)).mp h123
    have hdvd : p % 18 = 0 := by omega
    have hp'pos : p / 18 > 0 := by omega
    have hp'lt : p / 18 < p := Nat.div_lt_self hp (by omega)
    apply ih (p / 18) hp'lt hp'pos (N / 18 + 1)
    intro q hq
    apply col_injective
    intro r hr
    have hstep := hper (18 * q + r) (by omega)
    have hadd : 18 * q + r + p = 18 * (q + p / 18) + r := by omega
    rw [hadd, seq_18 (q + p / 18) r hr, seq_18 q r hr] at hstep
    exact hstep

/-! ### Theorem 3.2: Hidden Antimorphic Involution Symmetry Θ -/

/-- The antimorphic involution Θ(w) = R(w)^rev (reverse and swap 1 ↔ 3). -/
def theta (w : List Sym) : List Sym :=
  (w.map Sym.flip).reverse

theorem theta_length (w : List Sym) : (theta w).length = w.length := by
  simp [theta]

theorem theta_append (u v : List Sym) : theta (u ++ v) = theta v ++ theta u := by
  simp [theta, List.map_append, List.reverse_append]

theorem theta_123 : theta [.s1, .s2, .s3] = [.s1, .s2, .s3] := by decide

theorem theta_phiBlock_123 (a : Sym) :
    theta (phiBlock a ++ [.s1, .s2, .s3]) = phiBlock a.flip ++ [.s1, .s2, .s3] := by
  cases a <;> decide

theorem theta_phi_123 (w : List Sym) :
    theta (phi w ++ [.s1, .s2, .s3]) = phi (theta w) ++ [.s1, .s2, .s3] := by
  induction w with
  | nil => simp [phi, theta, Sym.flip]
  | cons a t ih =>
    have hcons : phi (a :: t) = phiBlock a ++ phi t := List.flatMap_cons
    rw [hcons, List.append_assoc, theta_append, ih]
    have hpb := theta_phiBlock_123 a
    rw [theta_append, theta_123] at hpb
    rw [List.append_assoc, hpb, ← List.append_assoc]
    have hth : theta (a :: t) = theta t ++ [a.flip] := by simp [theta]
    rw [hth, phi_append]
    have hsingle : phi [a.flip] = phiBlock a.flip := by simp [phi]
    rw [hsingle]

/-- Lifting occurrences through φ (and appending the guaranteed `123` prefix of the next block). -/
theorem occursAt_phi_123 {w : List Sym} {i : Nat} (h : OccursAt w i) :
    OccursAt (phi w ++ [.s1, .s2, .s3]) (18 * i) := by
  rw [occursAt_iff] at h ⊢
  intro t ht
  simp only [List.length_append, phi_length, List.length_cons, List.length_nil] at ht
  by_cases hlt : t < 18 * w.length
  · rw [List.getElem_append_left (by rw [phi_length]; exact hlt)]
    rw [phi_getElem]
    have hq : t / 18 < w.length := by omega
    have hstep := h (t / 18) hq
    have hidx : 18 * i + t = 18 * (i + t / 18) + t % 18 := by omega
    rw [hidx, seq_18 _ _ (Nat.mod_lt t (by omega)), hstep]
  · rw [List.getElem_append_right (by rw [phi_length]; omega)]
    have hrem : t - (phi w).length = 0 ∨ t - (phi w).length = 1 ∨ t - (phi w).length = 2 := by
      rw [phi_length]; omega
    rcases hrem with h0 | h1 | h2
    · have hidx : 18 * i + t = 18 * (i + w.length) := by rw [phi_length] at h0; omega
      simp only [h0, hidx, List.getElem_cons_zero]
      exact seq_col0 (i + w.length)
    · have hidx : 18 * i + t = 18 * (i + w.length) + 1 := by rw [phi_length] at h1; omega
      simp only [h1, hidx, List.getElem_cons_succ, List.getElem_cons_zero]
      exact seq_col1 (i + w.length)
    · have hidx : 18 * i + t = 18 * (i + w.length) + 2 := by rw [phi_length] at h2; omega
      simp only [h2, hidx, List.getElem_cons_succ, List.getElem_cons_zero]
      exact seq_col2 (i + w.length)

theorem occursAt_append_right {u v : List Sym} {i : Nat} (h : OccursAt (u ++ v) i) :
    OccursAt v (i + u.length) := by
  rw [occursAt_iff] at h ⊢
  intro t ht
  have h1 := h (u.length + t) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at h1
  have hsub : u.length + t - u.length = t := by omega
  simp only [hsub] at h1
  have hidx : i + (u.length + t) = i + u.length + t := by omega
  rw [← hidx]; exact h1

/-- If θ(w) is a factor of x, then so is θ(φ(w)). -/
theorem isFactor_theta_phi {w : List Sym} (h : IsFactor (theta w)) :
    IsFactor (theta (phi w)) := by
  obtain ⟨j, hj⟩ := h
  have hlifted := occursAt_phi_123 hj
  have hth := theta_phi_123 w
  rw [theta_append, theta_123] at hth
  rw [← hth] at hlifted
  exact ⟨18 * j + 3, occursAt_append_right hlifted⟩

/-- k-fold iteration of φ on a word. -/
def phiIter : Nat → List Sym → List Sym
  | 0, w => w
  | k + 1, w => phi (phiIter k w)

theorem phiIter_length (k : Nat) (w : List Sym) :
    (phiIter k w).length = 18 ^ k * w.length := by
  induction k with
  | zero => simp [phiIter]
  | succ k ih =>
    rw [phiIter, phi_length, ih, Nat.pow_succ, Nat.mul_comm (18 ^ k) 18, Nat.mul_assoc]

/-- The prefix of length 18^k of x equals φ^k([1]). -/
theorem occursAt_phiIter_s1 (k : Nat) : OccursAt (phiIter k [.s1]) 0 := by
  induction k with
  | zero =>
    rw [occursAt_iff]
    intro t ht
    have ht0 : t = 0 := by simp [phiIter] at ht; omega
    subst ht0; simpa [phiIter] using seq_0
  | succ k ih =>
    have h123 := occursAt_phi_123 ih
    rw [occursAt_iff] at h123 ⊢
    intro t ht
    have hlt : t < (phi (phiIter k [.s1])).length := ht
    have h1 := h123 t (by simp; omega)
    rw [List.getElem_append_left hlt] at h1
    simpa [phiIter] using h1

/-- For every k, θ(φ^k([1])) is a factor of x. -/
theorem isFactor_theta_phiIter_s1 (k : Nat) : IsFactor (theta (phiIter k [.s1])) := by
  induction k with
  | zero =>
    refine ⟨2, ?_⟩
    rw [occursAt_iff]
    intro t ht
    have ht0 : t = 0 := by simp [phiIter, theta] at ht; omega
    subst ht0
    simpa [phiIter, theta, Sym.flip] using seq_2
  | succ k ih =>
    exact isFactor_theta_phi ih

theorem nat_le_pow18 (n : Nat) : n ≤ 18 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 18 ^ n := Nat.one_le_pow n 18 (by omega)
    omega

/-- Theorem 3.2: The entire infinite factor language L(x) is Θ-invariant. -/
theorem theta_isFactor {w : List Sym} (hw : IsFactor w) : IsFactor (theta w) := by
  obtain ⟨i, hi⟩ := hw
  let k := i + w.length
  have hk : i + w.length ≤ 18 ^ k := nat_le_pow18 k
  have hpref := occursAt_phiIter_s1 k
  have hplen : (phiIter k [.s1]).length = 18 ^ k := by simp [phiIter_length]
  obtain ⟨j, hj⟩ := isFactor_theta_phiIter_s1 k
  refine ⟨j + (18 ^ k - (i + w.length)), ?_⟩
  rw [occursAt_iff] at hi hpref hj ⊢
  intro t ht
  rw [theta_length] at ht
  have hpos_lt : 18 ^ k - (i + w.length) + t < (theta (phiIter k [.s1])).length := by
    rw [theta_length, hplen]; omega
  have hj_eq := hj (18 ^ k - (i + w.length) + t) hpos_lt
  have hidx_eq : j + (18 ^ k - (i + w.length)) + t = j + (18 ^ k - (i + w.length) + t) := by omega
  rw [hidx_eq, hj_eq]
  have hmir_lt : i + (w.length - 1 - t) < (phiIter k [.s1]).length := by rw [hplen]; omega
  have hpref_eq := hpref (i + (w.length - 1 - t)) hmir_lt
  have hi_eq := hi (w.length - 1 - t) (by omega)
  simp only [Nat.zero_add] at hpref_eq
  have hsym : (phiIter k [.s1])[i + (w.length - 1 - t)]'hmir_lt = w[w.length - 1 - t]'(by omega) := by
    rw [← hpref_eq, hi_eq]
  simp only [theta, List.getElem_reverse, List.getElem_map, List.length_map]
  have hidx_mir : (phiIter k [.s1]).length - 1 - (18 ^ k - (i + w.length) + t) =
      i + (w.length - 1 - t) := by rw [hplen]; omega
  simp only [hidx_mir]
  exact congrArg Sym.flip hsym

/-- Θ is an involution on words. -/
theorem theta_theta (w : List Sym) : theta (theta w) = w := by
  simp only [theta, List.map_reverse, List.reverse_reverse, List.map_map]
  have hcomp : (Sym.flip ∘ Sym.flip) = id := by
    funext a; exact Sym.flip_flip a
  simp [hcomp]

/-- Exact bidirectional Θ-invariance of the factor language: `Θ(L(x)) = L(x)`. -/
theorem theta_isFactor_iff (w : List Sym) : IsFactor (theta w) ↔ IsFactor w :=
  ⟨fun h => by simpa [theta_theta] using theta_isFactor h, theta_isFactor⟩

/-! ### Theorem 3.3: Exact Palindrome Classification (max odd = 3, max even = 36, total = 108) -/

abbrev IsPalindrome (w : List Sym) : Prop :=
  w.reverse = w

theorem isPalindrome_iff (w : List Sym) :
    IsPalindrome w ↔ ∀ t (ht : t < w.length), w[w.length - 1 - t]'(by omega) = w[t] := by
  constructor
  · intro h t ht
    have hg := congrArg (fun l => l[t]?) h
    simp [ht] at hg
    exact hg
  · intro h
    apply List.ext_getElem
    · simp
    · intro t ht1 ht2
      simp only [List.getElem_reverse]
      exact h t ht2

/-- Block A = φ(1) is a palindrome of length 18. -/
theorem phiBlock_s1_palindrome : IsPalindrome (phiBlock .s1) := by decide

/-- `AA` is a palindromic factor of length 36 occurring at index 306 = 18 * 17. -/
theorem palindrome_36_occurs :
    IsFactor (phiBlock .s1 ++ phiBlock .s1) ∧ IsPalindrome (phiBlock .s1 ++ phiBlock .s1) := by
  constructor
  · refine ⟨18 * 17, ?_⟩
    have h17 : seq 17 = .s1 ∧ seq 18 = .s1 := pairWitness_ok .s1 .s1
    rw [occursAt_iff]
    intro t ht
    have ht36 : t < 36 := by simp [phiBlock_length] at ht; omega
    rw [seq_twoBlock 17 t ht36, h17.1, h17.2]
    unfold col2
    by_cases h18 : t < 18
    · rw [List.getElem_append_left (by rw [phiBlock_length]; exact h18)]
      simp [h18, phiBlock_getElem]
    · rw [List.getElem_append_right (by rw [phiBlock_length]; omega)]
      simp only [h18, ↓reduceIte, phiBlock_length]
      rw [phiBlock_getElem .s1 (t - 18) (by omega)]
  · decide

/-- Helper: central subword of a palindrome is also a palindrome. -/
theorem palindrome_center {w : List Sym} {i : Nat} (d : Nat)
    (hocc : OccursAt w i) (hpal : IsPalindrome w) (hd : 2 * d ≤ w.length) :
    ∀ t < w.length - 2 * d, seq (i + d + (w.length - 2 * d - 1 - t)) = seq (i + d + t) := by
  rw [occursAt_iff] at hocc
  rw [isPalindrome_iff] at hpal
  intro t ht
  have h1 := hocc (d + (w.length - 2 * d - 1 - t)) (by omega)
  have h2 := hocc (d + t) (by omega)
  have h3 := hpal (d + t) (by omega)
  have heq : w.length - 1 - (d + t) = d + (w.length - 2 * d - 1 - t) := by omega
  simp only [heq] at h3
  rw [Nat.add_assoc, h1, Nat.add_assoc, h2, h3]

/-- No odd palindrome of length ≥ 5 occurs in x. -/
theorem no_odd_palindrome_ge_5 {w : List Sym} (hw : IsFactor w) (hpal : IsPalindrome w)
    (hodd : w.length % 2 = 1) (hlen : w.length ≥ 5) : False := by
  obtain ⟨i, hi⟩ := hw
  let d := (w.length - 5) / 2
  have hcent := palindrome_center d hi hpal (by omega)
  have hlen5 : w.length - 2 * d = 5 := by omega
  rw [hlen5] at hcent
  let j := i + d
  have h04 : seq (j + 4) = seq j := by simpa [j] using hcent 0 (by omega)
  have h13 : seq (j + 3) = seq (j + 1) := by simpa [j] using hcent 1 (by omega)
  have hchk : forAllSym (fun a => forAllSym (fun b => forAllNat 18 (fun r =>
      !(col2 a b (r + 4) == col2 a b r && col2 a b (r + 3) == col2 a b (r + 1))))) = true := by
    decide
  have h := forAllNat_spec (forAllSym_spec (forAllSym_spec hchk (seq (j / 18))) (seq (j / 18 + 1)))
    (j % 18) (Nat.mod_lt j (by omega))
  rw [seq_twoBlock_add j 4 (by omega), seq_twoBlock_self j] at h04
  rw [seq_twoBlock_add j 3 (by omega), seq_twoBlock_add j 1 (by omega)] at h13
  simp [h04, h13] at h

/-- **Graph-Theoretic Odd-Palindrome Obstruction (Any Walk on `Cay(D₃, {rot, rev})`):**
    In *any* infinite walk `P : Nat → Perm3` on `Cay(D₃, {rot3, rev3})`, flattening the
    permutations into `y(3j + r) = P(j)_r` produces zero odd palindromes of length ≥ 5. -/
theorem no_odd_palindrome_ge_5_any_walk (P : Nat → Perm3)
    (hperm : ∀ j, isPerm3 (P j))
    (hstep : ∀ j, P (j + 1) = rot3 (P j) ∨ P (j + 1) = rev3 (P j)) :
    let y : Nat → Sym := fun n =>
      match n % 3 with
      | 0 => (P (n / 3)).1
      | 1 => (P (n / 3)).2.1
      | _ => (P (n / 3)).2.2
    ∀ i, ¬ (y (i + 4) = y i ∧ y (i + 3) = y (i + 1)) := by
  intro y i ⟨h04, h13⟩
  let j := i / 3
  let r := i % 3
  have hi : i = 3 * j + r := by omega
  have hr : r < 3 := Nat.mod_lt i (by omega)
  have hp0 := hperm j
  have hs0 := hstep j
  have hs1 := hstep (j + 1)
  have hy : ∀ k t, t < 3 → y (3 * k + t) =
      match t with | 0 => (P k).1 | 1 => (P k).2.1 | _ => (P k).2.2 := by
    intro k t ht
    change (match (3 * k + t) % 3 with
      | 0 => (P ((3 * k + t) / 3)).1
      | 1 => (P ((3 * k + t) / 3)).2.1
      | _ => (P ((3 * k + t) / 3)).2.2) = _
    have hdiv : (3 * k + t) / 3 = k := by omega
    have hmod : (3 * k + t) % 3 = t := by omega
    rw [hdiv, hmod]
  -- Reduce to the 3 residues r = 0, 1, 2
  have hcheck : ∀ (p0 p1 p2 : Perm3), isPerm3 p0 →
      (p1 = rot3 p0 ∨ p1 = rev3 p0) → (p2 = rot3 p1 ∨ p2 = rev3 p1) →
      (p1.2.1 = p0.1 → p1.1 = p0.2.1 → False) ∧
      (p1.2.2 = p0.2.1 → p1.2.1 = p0.2.2 → False) ∧
      (p2.1 = p0.2.2 → p1.2.2 = p1.1 → False) := by
    intro p0 p1 p2 hp h1 h2
    rcases p0 with ⟨a, b, c⟩
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      cases a <;> cases b <;> cases c <;> simp_all [isPerm3, rot3, rev3]
  have ⟨hc0, hc1, hc2⟩ := hcheck (P j) (P (j + 1)) (P (j + 2)) hp0 hs0 hs1
  match r with
  | 0 =>
    have e0 : i = 3 * j + 0 := by omega
    have e1 : i + 1 = 3 * j + 1 := by omega
    have e3 : i + 3 = 3 * (j + 1) + 0 := by omega
    have e4 : i + 4 = 3 * (j + 1) + 1 := by omega
    rw [e4, e0, hy j 0 (by omega), hy (j + 1) 1 (by omega)] at h04
    rw [e3, e1, hy j 1 (by omega), hy (j + 1) 0 (by omega)] at h13
    exact hc0 h04 h13
  | 1 =>
    have e0 : i = 3 * j + 1 := by omega
    have e1 : i + 1 = 3 * j + 2 := by omega
    have e3 : i + 3 = 3 * (j + 1) + 1 := by omega
    have e4 : i + 4 = 3 * (j + 1) + 2 := by omega
    rw [e4, e0, hy j 1 (by omega), hy (j + 1) 2 (by omega)] at h04
    rw [e3, e1, hy j 2 (by omega), hy (j + 1) 1 (by omega)] at h13
    exact hc1 h04 h13
  | 2 =>
    have e0 : i = 3 * j + 2 := by omega
    have e1 : i + 1 = 3 * (j + 1) + 0 := by omega
    have e3 : i + 3 = 3 * (j + 1) + 2 := by omega
    have e4 : i + 4 = 3 * (j + 2) + 0 := by omega
    rw [e4, e0, hy j 2 (by omega), hy (j + 2) 0 (by omega)] at h04
    rw [e3, e1, hy (j + 1) 0 (by omega), hy (j + 1) 2 (by omega)] at h13
    exact hc2 h04 h13
  | r' + 3 => omega

/-- Allocation-free palindrome predicate on `col3plus a b c` (covers all lengths ≤ 38 at r < 18!). -/
def isPalInCol3Plus (a b c : Sym) (r L : Nat) : Bool :=
  forAllNat (L / 2) (fun t => col3plus a b c (r + (L - 1 - t)) == col3plus a b c (r + t))

theorem no_pal38_bool :
    forAllSym (fun a => forAllSym (fun b => forAllSym (fun c =>
      !isNonConstTriple a b c ||
      forAllNat 18 (fun r => !isPalInCol3Plus a b c r 38)))) = true := by
  decide

/-- No palindrome of length ≥ 37 occurs in x. -/
theorem no_palindrome_ge_37 {w : List Sym} (hw : IsFactor w) (hpal : IsPalindrome w)
    (hlen : w.length ≥ 37) : False := by
  by_cases hodd : w.length % 2 = 1
  · exact no_odd_palindrome_ge_5 hw hpal hodd (by omega)
  · obtain ⟨i, hi⟩ := hw
    let d := (w.length - 38) / 2
    have hcent := palindrome_center d hi hpal (by omega)
    have hlen38 : w.length - 2 * d = 38 := by omega
    rw [hlen38] at hcent
    let j := i + d
    have hnc := isNonConstTriple_seq (j / 18)
    have h := forAllNat_spec
      (by
        have h1 := forAllSym_spec (forAllSym_spec (forAllSym_spec no_pal38_bool
          (seq (j / 18))) (seq (j / 18 + 1))) (seq (j / 18 + 2))
        simp only [hnc, Bool.not_true, Bool.false_or] at h1
        exact h1)
      (j % 18) (Nat.mod_lt j (by omega))
    have hpal38 : isPalInCol3Plus (seq (j / 18)) (seq (j / 18 + 1)) (seq (j / 18 + 2)) (j % 18) 38 = true := by
      unfold isPalInCol3Plus
      suffices ∀ m ≤ 19, forAllNat m (fun t =>
          col3plus (seq (j / 18)) (seq (j / 18 + 1)) (seq (j / 18 + 2)) (j % 18 + (37 - t)) ==
          col3plus (seq (j / 18)) (seq (j / 18 + 1)) (seq (j / 18 + 2)) (j % 18 + t)) = true from
        this 19 (Nat.le_refl 19)
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [forAllNat, Bool.and_eq_true, beq_iff_eq]
        refine ⟨ihm (by omega), ?_⟩
        have hc := hcent m (by omega)
        have hjmod : j % 18 < 18 := Nat.mod_lt j (by omega)
        have hsL : seq (j + (37 - m)) =
            col3plus (seq (j / 18)) (seq (j / 18 + 1)) (seq (j / 18 + 2)) (j % 18 + (37 - m)) := by
          have e : j + (37 - m) = 18 * (j / 18) + (j % 18 + (37 - m)) := by omega
          rw [e]; exact seq_threeBlockPlus _ _ (by omega)
        have hsR : seq (j + m) =
            col3plus (seq (j / 18)) (seq (j / 18 + 1)) (seq (j / 18 + 2)) (j % 18 + m) := by
          have e : j + m = 18 * (j / 18) + (j % 18 + m) := by omega
          rw [e]; exact seq_threeBlockPlus _ _ (by omega)
        have hc' : seq (j + (37 - m)) = seq (j + m) := hc
        rw [hsL, hsR] at hc'
        exact hc'
    simp [hpal38] at h

/-! ### Exact total count of palindromic factors = 108 -/

def winCol3 (a b c : Sym) (r L : Nat) : List Sym :=
  (List.range L).map (fun t => col3 a b c (r + t))

def isPalInCol3 (a b c : Sym) (r L : Nat) : Bool :=
  forAllNat (L / 2) (fun t => col3 a b c (r + (L - 1 - t)) == col3 a b c (r + t))

theorem isPalInCol3_iff (a b c : Sym) (r L : Nat) :
    isPalInCol3 a b c r L = true ↔ IsPalindrome (winCol3 a b c r L) := by
  rw [isPalindrome_iff]
  constructor
  · intro h t ht
    simp only [winCol3, List.length_map, List.length_range] at ht
    simp only [winCol3, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    by_cases hhalf : t < L / 2
    · exact beq_iff_eq.mp (forAllNat_spec h t hhalf)
    · by_cases hmid : L - 1 - t < L / 2
      · have hsym := beq_iff_eq.mp (forAllNat_spec h (L - 1 - t) hmid)
        have heq : L - 1 - (L - 1 - t) = t := by omega
        rw [heq] at hsym
        exact hsym.symm
      · have heq : L - 1 - t = t := by omega
        rw [heq]
  · intro h
    unfold isPalInCol3
    suffices ∀ m ≤ L / 2, forAllNat m (fun t =>
        col3 a b c (r + (L - 1 - t)) == col3 a b c (r + t)) = true from
      this (L / 2) (Nat.le_refl _)
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      simp only [forAllNat, Bool.and_eq_true, beq_iff_eq]
      refine ⟨ihm (by omega), ?_⟩
      have hm_lt : m < (winCol3 a b c r L).length := by simp [winCol3]; omega
      have hget := h m hm_lt
      simpa [winCol3] using hget

def insertUnique (x : List Sym) (acc : List (List Sym)) : List (List Sym) :=
  if acc.contains x then acc else x :: acc

def allNonConstTriples : List (Sym × Sym × Sym) :=
  Sym.all.flatMap fun a => Sym.all.flatMap fun b => Sym.all.filterMap fun c =>
    if isNonConstTriple a b c then some (a, b, c) else none

def addPalsAtTriple (L : Nat) (acc : List (List Sym)) (tr : Sym × Sym × Sym) : List (List Sym) :=
  (List.range 18).foldl (fun acc2 r =>
    if isPalInCol3 tr.1 tr.2.1 tr.2.2 r L then insertUnique (winCol3 tr.1 tr.2.1 tr.2.2 r L) acc2 else acc2) acc

def allPalindromesOfLen (L : Nat) : List (List Sym) :=
  allNonConstTriples.foldl (addPalsAtTriple L) []

def palLengths : List Nat :=
  [1, 2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]

def allPalindromes : List (List Sym) :=
  palLengths.flatMap allPalindromesOfLen

section PalCounts
set_option maxRecDepth 8000
theorem palCount_1  : (allPalindromesOfLen 1).length  = 3 := by decide
theorem palCount_2  : (allPalindromesOfLen 2).length  = 3 := by decide
theorem palCount_3  : (allPalindromesOfLen 3).length  = 6 := by decide
theorem palCount_4  : (allPalindromesOfLen 4).length  = 6 := by decide
theorem palCount_6  : (allPalindromesOfLen 6).length  = 6 := by decide
theorem palCount_8  : (allPalindromesOfLen 8).length  = 6 := by decide
theorem palCount_10 : (allPalindromesOfLen 10).length = 6 := by decide
theorem palCount_12 : (allPalindromesOfLen 12).length = 6 := by decide
theorem palCount_14 : (allPalindromesOfLen 14).length = 6 := by decide
theorem palCount_16 : (allPalindromesOfLen 16).length = 6 := by decide
theorem palCount_18 : (allPalindromesOfLen 18).length = 6 := by decide
theorem palCount_20 : (allPalindromesOfLen 20).length = 6 := by decide
theorem palCount_22 : (allPalindromesOfLen 22).length = 6 := by decide
theorem palCount_24 : (allPalindromesOfLen 24).length = 6 := by decide
theorem palCount_26 : (allPalindromesOfLen 26).length = 6 := by decide
theorem palCount_28 : (allPalindromesOfLen 28).length = 6 := by decide
theorem palCount_30 : (allPalindromesOfLen 30).length = 6 := by decide
theorem palCount_32 : (allPalindromesOfLen 32).length = 4 := by decide
theorem palCount_34 : (allPalindromesOfLen 34).length = 4 := by decide
theorem palCount_36 : (allPalindromesOfLen 36).length = 4 := by decide
end PalCounts

theorem allPalindromes_length : allPalindromes.length = 108 := by
  simp [allPalindromes, palLengths,
    palCount_1, palCount_2, palCount_3, palCount_4, palCount_6, palCount_8,
    palCount_10, palCount_12, palCount_14, palCount_16, palCount_18, palCount_20,
    palCount_22, palCount_24, palCount_26, palCount_28, palCount_30,
    palCount_32, palCount_34, palCount_36]

theorem insertUnique_mem_of_mem {x y : List Sym} {acc : List (List Sym)} (h : x ∈ acc) :
    x ∈ insertUnique y acc := by
  unfold insertUnique
  split
  · exact h
  · exact List.mem_cons_of_mem y h

theorem insertUnique_mem_self (x : List Sym) (acc : List (List Sym)) :
    x ∈ insertUnique x acc := by
  unfold insertUnique
  split
  · rename_i hc; exact List.contains_iff_mem.mp hc
  · exact List.mem_cons_self

theorem insertUnique_subset {x y : List Sym} {acc : List (List Sym)}
    (h : x ∈ insertUnique y acc) : x = y ∨ x ∈ acc := by
  unfold insertUnique at h
  split at h
  · exact Or.inr h
  · exact List.mem_cons.mp h

theorem insertUnique_nodup {x : List Sym} {acc : List (List Sym)} (h : acc.Nodup) :
    (insertUnique x acc).Nodup := by
  unfold insertUnique
  split
  · exact h
  · rename_i hnc
    rw [List.nodup_cons]
    refine ⟨?_, h⟩
    intro hmem
    exact hnc (List.contains_iff_mem.mpr hmem)

theorem addPalsAtTriple_nodup (L : Nat) (acc : List (List Sym)) (tr : Sym × Sym × Sym)
    (h : acc.Nodup) : (addPalsAtTriple L acc tr).Nodup := by
  unfold addPalsAtTriple
  have hinner : ∀ (rs : List Nat) (acc2 : List (List Sym)),
      acc2.Nodup →
      (rs.foldl (fun acc2 r =>
        if isPalInCol3 tr.1 tr.2.1 tr.2.2 r L then insertUnique (winCol3 tr.1 tr.2.1 tr.2.2 r L) acc2 else acc2) acc2).Nodup := by
    intro rs
    induction rs with
    | nil => intro acc2 h2; exact h2
    | cons r rs ih =>
      intro acc2 h2
      apply ih
      dsimp only
      split
      · exact insertUnique_nodup h2
      · exact h2
  exact hinner (List.range 18) acc h

theorem allPalindromesOfLen_nodup (L : Nat) : (allPalindromesOfLen L).Nodup := by
  unfold allPalindromesOfLen
  have houter : ∀ (ts : List (Sym × Sym × Sym)) (acc : List (List Sym)),
      acc.Nodup → (ts.foldl (addPalsAtTriple L) acc).Nodup := by
    intro ts
    induction ts with
    | nil => intro acc h; exact h
    | cons tr ts ih =>
      intro acc h
      exact ih _ (addPalsAtTriple_nodup L acc tr h)
  exact houter allNonConstTriples [] List.nodup_nil

theorem addPalsAtTriple_mem_length (L : Nat) (acc : List (List Sym)) (tr : Sym × Sym × Sym)
    (h : ∀ u ∈ acc, u.length = L) :
    ∀ u ∈ addPalsAtTriple L acc tr, u.length = L := by
  unfold addPalsAtTriple
  have hinner : ∀ (rs : List Nat) (acc2 : List (List Sym)),
      (∀ u ∈ acc2, u.length = L) →
      ∀ u ∈ rs.foldl (fun acc2 r =>
        if isPalInCol3 tr.1 tr.2.1 tr.2.2 r L then insertUnique (winCol3 tr.1 tr.2.1 tr.2.2 r L) acc2 else acc2) acc2,
      u.length = L := by
    intro rs
    induction rs with
    | nil => intro acc2 h2 u hu; exact h2 u hu
    | cons r rs ih =>
      intro acc2 h2 u hu
      apply ih _ _ u hu
      intro z hz
      dsimp only at hz
      split at hz
      · cases insertUnique_subset hz with
        | inl heq => subst heq; simp [winCol3]
        | inr hold => exact h2 z hold
      · exact h2 z hz
  exact hinner (List.range 18) acc h

theorem allPalindromesOfLen_mem_length {L : Nat} {w : List Sym}
    (hw : w ∈ allPalindromesOfLen L) : w.length = L := by
  unfold allPalindromesOfLen at hw
  have houter : ∀ (ts : List (Sym × Sym × Sym)) (acc : List (List Sym)),
      (∀ u ∈ acc, u.length = L) →
      ∀ u ∈ ts.foldl (addPalsAtTriple L) acc, u.length = L := by
    intro ts
    induction ts with
    | nil => intro acc h u hu; exact h u hu
    | cons tr ts ih =>
      intro acc h u hu
      exact ih _ (addPalsAtTriple_mem_length L acc tr h) u hu
  exact houter allNonConstTriples [] (fun _ h => by cases h) w hw

theorem allPalindromes_nodup : allPalindromes.Nodup := by
  unfold allPalindromes
  have hdisj : ∀ (ls : List Nat), ls.Nodup → (ls.flatMap allPalindromesOfLen).Nodup := by
    intro ls
    induction ls with
    | nil => intro _; simp
    | cons L ls ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨allPalindromesOfLen_nodup L, ih hnd.2, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rw [List.mem_flatMap] at hy
      obtain ⟨L', hL', hx'⟩ := hy
      have h1 := allPalindromesOfLen_mem_length hx
      have h2 := allPalindromesOfLen_mem_length hx'
      have hEq : L = L' := by omega
      subst hEq
      exact hnd.1 hL'
  exact hdisj palLengths (by decide)

theorem addPalsAtTriple_pres {L : Nat} {w : List Sym} {acc : List (List Sym)}
    (tr : Sym × Sym × Sym) (hw : w ∈ acc) : w ∈ addPalsAtTriple L acc tr := by
  unfold addPalsAtTriple
  have hinner : ∀ (rs : List Nat) (acc2 : List (List Sym)),
      w ∈ acc2 →
      w ∈ rs.foldl (fun acc2 r =>
        if isPalInCol3 tr.1 tr.2.1 tr.2.2 r L then insertUnique (winCol3 tr.1 tr.2.1 tr.2.2 r L) acc2 else acc2) acc2 := by
    intro rs
    induction rs with
    | nil => intro acc2 h; exact h
    | cons r rs ih =>
      intro acc2 h
      apply ih
      dsimp only
      split
      · exact insertUnique_mem_of_mem h
      · exact h
  exact hinner (List.range 18) acc hw

theorem addPalsAtTriple_add {L : Nat} {w : List Sym} {acc : List (List Sym)}
    (tr : Sym × Sym × Sym) (r0 : Nat) (hr0 : r0 < 18)
    (hw0 : winCol3 tr.1 tr.2.1 tr.2.2 r0 L = w) (hpal : IsPalindrome w) :
    w ∈ addPalsAtTriple L acc tr := by
  unfold addPalsAtTriple
  have hpres : ∀ (rs : List Nat) (acc2 : List (List Sym)),
      w ∈ acc2 →
      w ∈ rs.foldl (fun acc2 r =>
        if isPalInCol3 tr.1 tr.2.1 tr.2.2 r L then insertUnique (winCol3 tr.1 tr.2.1 tr.2.2 r L) acc2 else acc2) acc2 := by
    intro rs
    induction rs with
    | nil => intro acc2 h; exact h
    | cons r rs ih =>
      intro acc2 h
      apply ih
      dsimp only
      split
      · exact insertUnique_mem_of_mem h
      · exact h
  have hadd : ∀ (rs : List Nat) (acc2 : List (List Sym)),
      r0 ∈ rs →
      w ∈ rs.foldl (fun acc2 r =>
        if isPalInCol3 tr.1 tr.2.1 tr.2.2 r L then insertUnique (winCol3 tr.1 tr.2.1 tr.2.2 r L) acc2 else acc2) acc2 := by
    intro rs
    induction rs with
    | nil => intro _ hr; simp at hr
    | cons r rs ih =>
      intro acc2 hr
      cases List.mem_cons.mp hr with
      | inl heq =>
        rw [List.foldl_cons]
        apply hpres
        rw [← heq]
        have hpb : isPalInCol3 tr.1 tr.2.1 tr.2.2 r0 L = true :=
          (isPalInCol3_iff tr.1 tr.2.1 tr.2.2 r0 L).mpr (by rw [hw0]; exact hpal)
        rw [hpb, hw0]
        simp [insertUnique_mem_self]
      | inr htail => exact ih _ htail
  exact hadd (List.range 18) acc (List.mem_range.mpr hr0)

theorem mem_allPalindromes_of_factor {w : List Sym} (hw : IsFactor w) (hpal : IsPalindrome w)
    (hne : w ≠ []) : w ∈ allPalindromes := by
  have hle36 : w.length ≤ 36 :=
    if h : w.length ≤ 36 then h else False.elim (no_palindrome_ge_37 hw hpal (by omega))
  have hpos : 1 ≤ w.length := by
    cases w with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hmem_palLen : w.length ∈ palLengths := by
    by_cases hodd : w.length % 2 = 1
    · have hlt5 : w.length < 5 :=
        if h : w.length < 5 then h else False.elim (no_odd_palindrome_ge_5 hw hpal hodd (by omega))
      have : w.length = 1 ∨ w.length = 3 := by omega
      rcases this with h | h <;> simp [palLengths, h]
    · have : w.length = 2 ∨ w.length = 4 ∨ w.length = 6 ∨ w.length = 8 ∨
             w.length = 10 ∨ w.length = 12 ∨ w.length = 14 ∨ w.length = 16 ∨
             w.length = 18 ∨ w.length = 20 ∨ w.length = 22 ∨ w.length = 24 ∨
             w.length = 26 ∨ w.length = 28 ∨ w.length = 30 ∨ w.length = 32 ∨
             w.length = 34 ∨ w.length = 36 := by omega
      rcases this with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp [palLengths, h]
  obtain ⟨i, hi⟩ := hw
  have hwin : winCol3 (seq (i / 18)) (seq (i / 18 + 1)) (seq (i / 18 + 2)) (i % 18) w.length = w := by
    apply List.ext_getElem
    · simp [winCol3]
    · intro t ht1 ht2
      simp only [winCol3, List.getElem_map, List.getElem_range]
      rw [occursAt_iff] at hi
      have h1 := hi t ht2
      have heq : i + t = 18 * (i / 18) + (i % 18 + t) := by omega
      rw [heq, seq_threeBlock _ _ (by omega)] at h1
      exact h1
  have hmem_len : w ∈ allPalindromesOfLen w.length := by
    unfold allPalindromesOfLen
    let tr0 := (seq (i / 18), seq (i / 18 + 1), seq (i / 18 + 2))
    have htri : tr0 ∈ allNonConstTriples := by
      have hnc := isNonConstTriple_seq (i / 18)
      simp only [allNonConstTriples, List.mem_flatMap, List.mem_filterMap]
      refine ⟨tr0.1, Sym.mem_all _, tr0.2.1, Sym.mem_all _, tr0.2.2, Sym.mem_all _, ?_⟩
      simp [tr0, hnc]
    have houter_pres : ∀ (ts : List (Sym × Sym × Sym)) (acc : List (List Sym)),
        w ∈ acc → w ∈ ts.foldl (addPalsAtTriple w.length) acc := by
      intro ts
      induction ts with
      | nil => intro acc h; exact h
      | cons tr ts ih => intro acc h; exact ih _ (addPalsAtTriple_pres tr h)
    have houter_add : ∀ (ts : List (Sym × Sym × Sym)) (acc : List (List Sym)),
        tr0 ∈ ts → w ∈ ts.foldl (addPalsAtTriple w.length) acc := by
      intro ts
      induction ts with
      | nil => intro _ h; simp at h
      | cons tr ts ih =>
        intro acc h
        cases List.mem_cons.mp h with
        | inl heq =>
          rw [List.foldl_cons]
          apply houter_pres
          rw [← heq]
          exact addPalsAtTriple_add tr0 (i % 18) (Nat.mod_lt i (by omega)) hwin hpal
        | inr htail => exact ih _ htail
    exact houter_add allNonConstTriples [] htri
  unfold allPalindromes
  rw [List.mem_flatMap]
  exact ⟨w.length, hmem_palLen, hmem_len⟩

theorem allPalindromes_sound {w : List Sym} (hw : w ∈ allPalindromes) :
    IsFactor w ∧ IsPalindrome w ∧ w ≠ [] := by
  unfold allPalindromes at hw
  rw [List.mem_flatMap] at hw
  obtain ⟨L, hL, hw_len⟩ := hw
  have hL_bounds : 1 ≤ L ∧ L ≤ 36 := by
    simp only [palLengths, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  have hstep : ∀ (tr : Sym × Sym × Sym) (acc : List (List Sym)),
      isNonConstTriple tr.1 tr.2.1 tr.2.2 = true →
      (∀ u ∈ acc, (∃ a b c r, isNonConstTriple a b c = true ∧ r < 18 ∧ u = winCol3 a b c r L) ∧
        IsPalindrome u) →
      ∀ u ∈ addPalsAtTriple L acc tr,
      (∃ a b c r, isNonConstTriple a b c = true ∧ r < 18 ∧ u = winCol3 a b c r L) ∧
      IsPalindrome u := by
    intro tr acc htr_nc hacc
    unfold addPalsAtTriple
    have hinner : ∀ (rs : List Nat) (acc2 : List (List Sym)),
        (∀ v ∈ acc2, (∃ a b c r, isNonConstTriple a b c = true ∧ r < 18 ∧ v = winCol3 a b c r L) ∧
          IsPalindrome v) →
        (∀ r ∈ rs, r < 18) →
        ∀ v ∈ rs.foldl (fun acc2 r =>
          if isPalInCol3 tr.1 tr.2.1 tr.2.2 r L then insertUnique (winCol3 tr.1 tr.2.1 tr.2.2 r L) acc2 else acc2) acc2,
        (∃ a b c r, isNonConstTriple a b c = true ∧ r < 18 ∧ v = winCol3 a b c r L) ∧
        IsPalindrome v := by
      intro rs
      induction rs with
      | nil => intro acc2 h2 _ v hv; exact h2 v hv
      | cons r rs ihr =>
        intro acc2 h2 hrs v hv
        apply ihr _ _ (fun r' hr' => hrs r' (List.mem_cons_of_mem r hr')) v hv
        intro z hz
        dsimp only at hz
        split at hz
        · rename_i hpb
          cases insertUnique_subset hz with
          | inl hzeq =>
            subst hzeq
            exact ⟨⟨tr.1, tr.2.1, tr.2.2, r, htr_nc, hrs r List.mem_cons_self, rfl⟩,
              (isPalInCol3_iff tr.1 tr.2.1 tr.2.2 r L).mp hpb⟩
          | inr hzold => exact h2 z hzold
        · exact h2 z hz
    exact hinner (List.range 18) acc hacc (fun r hr => List.mem_range.mp hr)
  have hextract : ∀ (ts : List (Sym × Sym × Sym)) (acc : List (List Sym)),
      (∀ tr ∈ ts, isNonConstTriple tr.1 tr.2.1 tr.2.2 = true) →
      (∀ u ∈ acc, (∃ a b c r, isNonConstTriple a b c = true ∧ r < 18 ∧ u = winCol3 a b c r L) ∧
        IsPalindrome u) →
      ∀ u ∈ ts.foldl (addPalsAtTriple L) acc,
      (∃ a b c r, isNonConstTriple a b c = true ∧ r < 18 ∧ u = winCol3 a b c r L) ∧
      IsPalindrome u := by
    intro ts
    induction ts with
    | nil => intro acc _ hacc u hu; exact hacc u hu
    | cons tr ts ih =>
      intro acc hts hacc u hu
      exact ih _ (fun t ht => hts t (List.mem_cons_of_mem tr ht))
        (hstep tr acc (hts tr List.mem_cons_self) hacc) u hu
  have hall_nc : ∀ tr ∈ allNonConstTriples, isNonConstTriple tr.1 tr.2.1 tr.2.2 = true := by
    intro tr htr
    simp only [allNonConstTriples, List.mem_flatMap, List.mem_filterMap] at htr
    rcases htr with ⟨a, _, b, _, c, _, hif⟩
    split at hif
    · rename_i hnc; injection hif with heq; subst heq; exact hnc
    · cases hif
  obtain ⟨⟨a, b, c, r, hnc, hr, hw_eq⟩, hpal⟩ :=
    hextract allNonConstTriples [] hall_nc (fun _ h => by cases h) w hw_len
  obtain ⟨q, _, hq0, hq1, hq2⟩ := all_nonconst_triples_occur a b c hnc
  subst hw_eq
  refine ⟨⟨18 * q + r, ?_⟩, hpal, ?_⟩
  · rw [occursAt_iff]
    intro t ht
    simp only [winCol3, List.length_map, List.length_range] at ht
    simp only [winCol3, List.getElem_map, List.getElem_range]
    have heq : 18 * q + r + t = 18 * q + (r + t) := by omega
    rw [heq, seq_threeBlock q (r + t) (by omega), hq0, hq1, hq2]
  · intro hnil
    have hlen : (winCol3 a b c r L).length = L := by simp [winCol3]
    rw [hnil] at hlen; simp at hlen; omega

/-- Complete Theorem 3.3 summary: `allPalindromes` is a duplicate-free list of length 108
    containing *precisely* the nonempty palindromic factors of x. -/
theorem exact_palindromes_characterization :
    allPalindromes.length = 108 ∧ allPalindromes.Nodup ∧
    ∀ w, w ∈ allPalindromes ↔ (IsFactor w ∧ IsPalindrome w ∧ w ≠ []) :=
  ⟨allPalindromes_length, allPalindromes_nodup, fun _ =>
    ⟨allPalindromes_sound, fun ⟨hf, hp, hne⟩ => mem_allPalindromes_of_factor hf hp hne⟩⟩

/-! ### Free Product of Three Involutions `ℤ₂ * ℤ₂ * ℤ₂`: Trivial Reduction of Blocks A, B, C -/

/-- A word over `{1, 2, 3}` is freely reduced in `ℤ₂ * ℤ₂ * ℤ₂ = ⟨1, 2, 3 | 1² = 2² = 3² = 1⟩`
    iff it contains no two equal adjacent letters. -/
def IsReducedInvol : List Sym → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ b ∧ IsReducedInvol (b :: rest)

/-- Left-multiplication by a generator `a` on freely reduced words in `ℤ₂ * ℤ₂ * ℤ₂`. -/
def reduceInvolStep (a : Sym) : List Sym → List Sym
  | [] => [a]
  | b :: rest => if a == b then rest else a :: b :: rest

/-- Canonical normal form of a word in `ℤ₂ * ℤ₂ * ℤ₂` (canceling adjacent equal symbols). -/
def reduceInvol : List Sym → List Sym
  | [] => []
  | a :: rest => reduceInvolStep a (reduceInvol rest)

theorem reduceInvolStep_isReduced (a : Sym) {w : List Sym} (hw : IsReducedInvol w) :
    IsReducedInvol (reduceInvolStep a w) := by
  cases w with
  | nil => trivial
  | cons b rest =>
    unfold reduceInvolStep
    by_cases hab : a = b
    · subst hab
      simp only [beq_self_eq_true, ↓reduceIte]
      cases rest with
      | nil => trivial
      | cons c rest' => exact hw.2
    · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hab, hw⟩

theorem reduceInvolStep_invol (a : Sym) {w : List Sym} (hw : IsReducedInvol w) :
    reduceInvolStep a (reduceInvolStep a w) = w := by
  cases w with
  | nil => simp [reduceInvolStep]
  | cons b rest =>
    unfold reduceInvolStep
    by_cases hab : a = b
    · subst hab
      simp only [beq_self_eq_true, ↓reduceIte]
      cases rest with
      | nil => rfl
      | cons c rest' =>
        have hne : a ≠ c := hw.1
        simp [beq_false_of_ne hne]
    · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]

theorem reduceInvol_isReduced (u : List Sym) : IsReducedInvol (reduceInvol u) := by
  induction u with
  | nil => trivial
  | cons a rest ih => exact reduceInvolStep_isReduced a ih

theorem reduceInvol_append (u v : List Sym) :
    reduceInvol (u ++ v) = u.foldr reduceInvolStep (reduceInvol v) := by
  induction u with
  | nil => rfl
  | cons a rest ih => simp [reduceInvol, ih]

private theorem foldr_evenPal_cancel (u : List Sym) {w : List Sym} (hw : IsReducedInvol w) :
    (u ++ u.reverse).foldr reduceInvolStep w = w := by
  induction u generalizing w with
  | nil => rfl
  | cons a rest ih =>
    have hsplit : (a :: rest) ++ (a :: rest).reverse = a :: ((rest ++ rest.reverse) ++ [a]) := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hsplit, List.foldr_cons, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    rw [ih (reduceInvolStep_isReduced a hw), reduceInvolStep_invol a hw]

/-- Every block `A, B, C` acts trivially on reduced words in `ℤ₂ * ℤ₂ * ℤ₂`. -/
theorem phiBlock_foldr_reduceInvol (a : Sym) {w : List Sym} (hw : IsReducedInvol w) :
    (phiBlock a).foldr reduceInvolStep w = w := by
  cases a
  · have hA : phiBlock .s1 =
        ([Sym.s1, .s2, .s3, .s2, .s3, .s1, .s3, .s1, .s2] ++
         [Sym.s1, .s2, .s3, .s2, .s3, .s1, .s3, .s1, .s2].reverse) := by decide
    rw [hA]; exact foldr_evenPal_cancel _ hw
  · have hB : phiBlock .s2 =
        ([Sym.s1, .s2, .s3, .s2, .s3, .s1] ++ [Sym.s1, .s2, .s3, .s2, .s3, .s1].reverse) ++
        ([Sym.s2, .s1, .s3] ++ [Sym.s2, .s1, .s3].reverse) := by decide
    rw [hB, List.foldr_append, foldr_evenPal_cancel _ hw, foldr_evenPal_cancel _ hw]
  · let c1 := [Sym.s1, .s2, .s3]
    let c2 := [Sym.s2, .s1, .s3]
    let c3 := [Sym.s1, .s3, .s2]
    let p1 := c1 ++ c1.reverse
    let p3 := c3 ++ c3.reverse
    have hC : phiBlock .s3 = p1 ++ (c2 ++ (p3 ++ c2.reverse)) := by decide
    have hred : IsReducedInvol (c2.reverse.foldr reduceInvolStep w) := by
      simp only [c2, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.foldr_cons, List.foldr_nil]
      exact reduceInvolStep_isReduced _ (reduceInvolStep_isReduced _ (reduceInvolStep_isReduced _ hw))
    rw [hC, List.foldr_append, List.foldr_append, List.foldr_append]
    change p1.foldr reduceInvolStep (c2.foldr reduceInvolStep
      ((c3 ++ c3.reverse).foldr reduceInvolStep (c2.reverse.foldr reduceInvolStep w))) = w
    rw [foldr_evenPal_cancel c3 hred]
    have hc2 : c2.foldr reduceInvolStep (c2.reverse.foldr reduceInvolStep w) = w := by
      rw [← List.foldr_append]; exact foldr_evenPal_cancel c2 hw
    rw [hc2]
    exact foldr_evenPal_cancel c1 hw

/-- **Free-Product Reduction Theorem:**
    Every block `φ(a)`, every image `φ(u)`, and every `18k`-prefix of `x` reduces to the
    identity `[]` in the free product of three involutions `ℤ₂ * ℤ₂ * ℤ₂`! -/
theorem reduceInvol_phiBlock (a : Sym) : reduceInvol (phiBlock a) = [] := by
  have h := phiBlock_foldr_reduceInvol a (w := []) trivial
  rw [← List.append_nil (phiBlock a), reduceInvol_append]
  exact h

theorem reduceInvol_phi (u : List Sym) : reduceInvol (phi u) = [] := by
  induction u with
  | nil => rfl
  | cons a rest ih =>
    have hcons : phi (a :: rest) = phiBlock a ++ phi rest := List.flatMap_cons
    rw [hcons, reduceInvol_append, ih]
    exact phiBlock_foldr_reduceInvol a trivial

theorem reduceInvol_seq_prefix_mul18 (k : Nat) : reduceInvol (window 0 (18 * k)) = [] := by
  have hwin : window 0 (18 * k) = phi (window 0 k) := by
    apply List.ext_getElem (by simp [window, phi_length])
    intro i hi1 _
    simp only [window, List.length_map, List.length_range] at hi1
    rw [window_getElem 0 (18 * k) i hi1, phi_getElem (window 0 k) i (by rw [phi_length, window_length]; exact hi1),
        window_getElem 0 k (i / 18) (by omega)]
    simp only [Nat.zero_add]
    exact seq_div_mod i
  rw [hwin]
  exact reduceInvol_phi (window 0 k)

/-- **Universal Property in Any Group Generated by Three Involutions:**
    In ANY associative monoid/group `(G, mul, e)` and ANY three involutions `g(1), g(2), g(3)`
    (`g(a)² = e`), folding any block `A = φ(1)`, `B = φ(2)`, `C = φ(3)` acts as the identity. -/
theorem phiBlock_foldr_trivial_in_invol_group.{u} {G : Type u} (mul : G → G → G) (e : G)
    (hassoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hone_l : ∀ x, mul e x = x)
    (g : Sym → G) (hinvol : ∀ a, mul (g a) (g a) = e)
    (a : Sym) (x : G) :
    (phiBlock a).foldr (fun s acc => mul (g s) acc) x = x := by
  have heven : ∀ (u : List Sym) (y : G),
      (u ++ u.reverse).foldr (fun s acc => mul (g s) acc) y = y := by
    intro u
    induction u with
    | nil => intro y; rfl
    | cons s rest ih =>
      intro y
      have hsplit : (s :: rest) ++ (s :: rest).reverse = s :: ((rest ++ rest.reverse) ++ [s]) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hsplit, List.foldr_cons, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil]
      rw [ih (mul (g s) y), ← hassoc, hinvol s, hone_l]
  cases a
  · have hA : phiBlock .s1 =
        ([Sym.s1, .s2, .s3, .s2, .s3, .s1, .s3, .s1, .s2] ++
         [Sym.s1, .s2, .s3, .s2, .s3, .s1, .s3, .s1, .s2].reverse) := by decide
    rw [hA]; exact heven _ x
  · have hB : phiBlock .s2 =
        ([Sym.s1, .s2, .s3, .s2, .s3, .s1] ++ [Sym.s1, .s2, .s3, .s2, .s3, .s1].reverse) ++
        ([Sym.s2, .s1, .s3] ++ [Sym.s2, .s1, .s3].reverse) := by decide
    rw [hB, List.foldr_append, heven _ x, heven _ x]
  · let c1 := [Sym.s1, .s2, .s3]
    let c2 := [Sym.s2, .s1, .s3]
    let c3 := [Sym.s1, .s3, .s2]
    let p1 := c1 ++ c1.reverse
    let p3 := c3 ++ c3.reverse
    have hC : phiBlock .s3 = p1 ++ (c2 ++ (p3 ++ c2.reverse)) := by decide
    rw [hC, List.foldr_append, List.foldr_append, List.foldr_append]
    change p1.foldr (fun s acc => mul (g s) acc) (c2.foldr (fun s acc => mul (g s) acc)
      ((c3 ++ c3.reverse).foldr (fun s acc => mul (g s) acc) (c2.reverse.foldr (fun s acc => mul (g s) acc) x))) = x
    rw [heven c3 _]
    have hc2 : c2.foldr (fun s acc => mul (g s) acc) (c2.reverse.foldr (fun s acc => mul (g s) acc) x) = x := by
      rw [← List.foldr_append]; exact heven c2 x
    rw [hc2]
    exact heven c1 x

theorem phiBlock_trivial_in_invol_group.{u} {G : Type u} (mul : G → G → G) (e : G)
    (hassoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hone_l : ∀ x, mul e x = x)
    (g : Sym → G) (hinvol : ∀ a, mul (g a) (g a) = e)
    (a : Sym) :
    (phiBlock a).foldr (fun s acc => mul (g s) acc) e = e :=
  phiBlock_foldr_trivial_in_invol_group mul e hassoc hone_l g hinvol a e

theorem phi_trivial_in_invol_group.{u} {G : Type u} (mul : G → G → G) (e : G)
    (hassoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hone_l : ∀ x, mul e x = x)
    (g : Sym → G) (hinvol : ∀ a, mul (g a) (g a) = e)
    (w : List Sym) :
    (phi w).foldr (fun s acc => mul (g s) acc) e = e := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    have hcons : phi (a :: rest) = phiBlock a ++ phi rest := List.flatMap_cons
    rw [hcons, List.foldr_append, ih]
    exact phiBlock_foldr_trivial_in_invol_group mul e hassoc hone_l g hinvol a e

theorem seq_prefix_mul18_trivial_in_invol_group.{u} {G : Type u} (mul : G → G → G) (e : G)
    (hassoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hone_l : ∀ x, mul e x = x)
    (g : Sym → G) (hinvol : ∀ a, mul (g a) (g a) = e)
    (k : Nat) :
    (window 0 (18 * k)).foldr (fun s acc => mul (g s) acc) e = e := by
  have hwin : window 0 (18 * k) = phi (window 0 k) := by
    apply List.ext_getElem (by simp [window, phi_length])
    intro i hi1 _
    simp only [window, List.length_map, List.length_range] at hi1
    rw [window_getElem 0 (18 * k) i hi1, phi_getElem (window 0 k) i (by rw [phi_length, window_length]; exact hi1),
        window_getElem 0 k (i / 18) (by omega)]
    simp only [Nat.zero_add]
    exact seq_div_mod i
  rw [hwin]
  exact phi_trivial_in_invol_group mul e hassoc hone_l g hinvol (window 0 k)

end DihedralSeq
