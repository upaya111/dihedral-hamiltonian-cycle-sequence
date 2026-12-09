/-
  DihedralSeq/ComplexityAndAbelian.lean
  Formal proofs of Section 5:
  - Theorem 5.1: Bispecial collapse at L = 7, exact constructive bijection proving
    p(18k - 14 + r) = (18 - r) * p(k) + r * p(k + 1) for ALL k ≥ 8 and 0 ≤ r ≤ 18,
    and exact asymptotic complexity bounds liminf = 34/5, limsup = 3723/341.
  - Theorem 5.2: Full pairwise lag mixing (all 9 pairs occur at EVERY distance D ≥ 1).
  - Theorem 5.3: Exact Abelian complexity p_ab(n) for ALL n ≥ 1 (3 for n ∈ {1, 7},
    7 for 3 ∣ n, 6 otherwise), including anomalous 1-balance at n = 7.
  - Forbidden gap 4, exact prefix discrepancy 2/3, and exact stationary 2-factor
    frequencies (1/27 for doubles, 4/27 for distinct pairs).
-/
import DihedralSeq.SyncAndSymmetry

namespace DihedralSeq

/-! ### Theorem 5.2: Full Pairwise Lag Mixing (all 9 pairs at every distance D ≥ 1) -/

/-- For k = 0 and 1 ≤ s ≤ 17: every pair (a, b) arises either inside a single block φ(u)
    (at lag s, r + s < 18) or across a 2-block φ(u)φ(v) (at r < 18 ≤ r + s). -/
def lagStepZeroOk : Bool :=
  forAllNat 17 fun sm1 =>
    let s := sm1 + 1
    forAllSym fun a => forAllSym fun b =>
      existsNat 18 fun r =>
        if r + s < 18 then
          existsNat 3 fun u =>
            let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
            (col r su == a) && (col (r + s) su == b)
        else
          existsNat 3 fun u => existsNat 3 fun v =>
            let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
            let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
            (col r su == a) && (col (r + s - 18) sv == b)

/-- For k ≥ 1 and 0 ≤ s ≤ 17: assuming all 9 pairs occur at lags k and k + 1,
    every pair (a, b) is generated at lag 18 * k + s. -/
def lagStepPosOk : Bool :=
  forAllNat 18 fun s =>
    forAllSym fun a => forAllSym fun b =>
      existsNat 18 fun r =>
        existsNat 3 fun u => existsNat 3 fun v =>
          let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
          let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
          if r + s < 18 then
            (col r su == a) && (col (r + s) sv == b)
          else
            (col r su == a) && (col (r + s - 18) sv == b)

theorem lagStepZeroOk_true : lagStepZeroOk = true := by decide
theorem lagStepPosOk_true  : lagStepPosOk  = true := by decide

/-- Helper: every single letter occurs in `seq` (at indices 0, 1, 2). -/
theorem sym_occurs (u : Sym) : ∃ i, seq i = u := by
  cases u
  · exact ⟨0, seq_0⟩
  · exact ⟨1, seq_1⟩
  · exact ⟨2, seq_2⟩

/-- **Theorem 5.2 (Full Pairwise Lag Mixing):**
    For every distance D ≥ 1 and every ordered pair (a, b), there exists i with
    seq i = a and seq (i + D) = b. -/
theorem full_lag_mixing (D : Nat) (hD : D ≥ 1) (a b : Sym) :
    ∃ i, seq i = a ∧ seq (i + D) = b := by
  induction D using Nat.strongRecOn generalizing a b with
  | ind D ih =>
    let k := D / 18
    let s := D % 18
    have hD_eq : D = 18 * k + s := (Nat.div_add_mod D 18).symm
    have hs_lt : s < 18 := Nat.mod_lt D (by omega)
    by_cases hk0 : k = 0
    · have hs_pos : s ≥ 1 := by omega
      have hchk := forAllSym_spec (forAllSym_spec
        (forAllNat_spec lagStepZeroOk_true (s - 1) (by omega)) a) b
      have hs_eq : s - 1 + 1 = s := by omega
      simp only [hs_eq] at hchk
      obtain ⟨r, hr, hmatch⟩ := existsNat_spec hchk
      by_cases hrs : r + s < 18
      · simp only [hrs, ↓reduceIte] at hmatch
        obtain ⟨u, _, hcol⟩ := existsNat_spec hmatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hcol
        let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
        obtain ⟨q, hq⟩ := sym_occurs su
        refine ⟨18 * q + r, ?_, ?_⟩
        · rw [seq_18 q r hr, hq]; exact hcol.1
        · have e : 18 * q + r + D = 18 * q + (r + s) := by omega
          rw [e, seq_18 q (r + s) hrs, hq]; exact hcol.2
      · simp only [hrs, ↓reduceIte] at hmatch
        obtain ⟨u, _, hinner⟩ := existsNat_spec hmatch
        obtain ⟨v, _, hcol⟩ := existsNat_spec hinner
        simp only [Bool.and_eq_true, beq_iff_eq] at hcol
        let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
        let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
        obtain ⟨q, hq1, hq2⟩ := all_pairs_occur su sv
        refine ⟨18 * q + r, ?_, ?_⟩
        · rw [seq_18 q r hr, hq1]; exact hcol.1
        · have e : 18 * q + r + D = 18 * (q + 1) + (r + s - 18) := by omega
          rw [e, seq_18 (q + 1) (r + s - 18) (by omega), hq2]; exact hcol.2
    · have hk_pos : k ≥ 1 := by omega
      have hk_lt : k < D := by omega
      have hkp1_lt : k + 1 < D := by omega
      have hchk := forAllSym_spec (forAllSym_spec
        (forAllNat_spec lagStepPosOk_true s hs_lt) a) b
      obtain ⟨r, hr, h1⟩ := existsNat_spec hchk
      obtain ⟨u, _, h2⟩ := existsNat_spec h1
      obtain ⟨v, _, hcol⟩ := existsNat_spec h2
      let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
      let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
      by_cases hrs : r + s < 18
      · simp only [hrs, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcol
        obtain ⟨q, hq1, hq2⟩ := ih k hk_lt hk_pos su sv
        refine ⟨18 * q + r, ?_, ?_⟩
        · rw [seq_18 q r hr, hq1]; exact hcol.1
        · have e : 18 * q + r + D = 18 * (q + k) + (r + s) := by omega
          rw [e, seq_18 (q + k) (r + s) hrs, hq2]; exact hcol.2
      · simp only [hrs, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcol
        obtain ⟨q, hq1, hq2⟩ := ih (k + 1) hkp1_lt (by omega) su sv
        refine ⟨18 * q + r, ?_, ?_⟩
        · rw [seq_18 q r hr, hq1]; exact hcol.1
        · have e : 18 * q + r + D = 18 * (q + (k + 1)) + (r + s - 18) := by omega
          rw [e, seq_18 (q + (k + 1)) (r + s - 18) (by omega), hq2]; exact hcol.2

/-! ### Forbidden Gap 4 and Exact Prefix Discrepancy 2/3 -/

/-- No letter can recur after an exact gap of 4 (without occurring in between). -/
theorem no_gap_4 (i : Nat) (a : Sym) :
    ¬ (seq i = a ∧ seq (i + 1) ≠ a ∧ seq (i + 2) ≠ a ∧ seq (i + 3) ≠ a ∧ seq (i + 4) = a) := by
  intro ⟨h0, h1, h2, h3, h4⟩
  have hchk : forAllSym (fun x => forAllSym (fun y => forAllNat 18 (fun r => forAllSym (fun a =>
      !(col2 x y r == a && col2 x y (r + 1) != a && col2 x y (r + 2) != a &&
        col2 x y (r + 3) != a && col2 x y (r + 4) == a))))) = true := by decide
  have h := forAllSym_spec
    (forAllNat_spec (forAllSym_spec (forAllSym_spec hchk (seq (i / 18))) (seq (i / 18 + 1)))
      (i % 18) (Nat.mod_lt i (by omega))) a
  rw [seq_twoBlock_self i] at h0
  rw [seq_twoBlock_add i 1 (by omega)] at h1
  rw [seq_twoBlock_add i 2 (by omega)] at h2
  rw [seq_twoBlock_add i 3 (by omega)] at h3
  rw [seq_twoBlock_add i 4 (by omega)] at h4
  simp [h0, h1, h2, h3, h4] at h

/-- Complete return-gap characterization for every letter `a ∈ {1,2,3}`:
    (1) Between consecutive occurrences of `a`, the gap `g` lies strictly in `{1, 2, 3, 5}`
        (never 4 and never ≥ 6).
    (2) Every gap `g ∈ {1, 2, 3, 5}` is attained for every letter `a`. -/
theorem return_gap_set (a : Sym) :
    (∀ i, seq i = a →
      seq (i + 1) = a ∨ seq (i + 2) = a ∨ seq (i + 3) = a ∨ seq (i + 5) = a) ∧
    (∀ g ∈ ([1, 2, 3, 5] : List Nat),
      ∃ i, seq i = a ∧ (∀ t, 1 ≤ t → t < g → seq (i + t) ≠ a) ∧ seq (i + g) = a) := by
  constructor
  · intro i hi
    have hchk : forAllSym (fun x => forAllSym (fun y => forAllNat 18 (fun r => forAllSym (fun a =>
        !(col2 x y r == a) || col2 x y (r + 1) == a || col2 x y (r + 2) == a ||
        col2 x y (r + 3) == a || col2 x y (r + 5) == a)))) = true := by decide
    have h := forAllSym_spec
      (forAllNat_spec (forAllSym_spec (forAllSym_spec hchk (seq (i / 18))) (seq (i / 18 + 1)))
        (i % 18) (Nat.mod_lt i (by omega))) a
    rw [seq_twoBlock_self i] at hi
    rw [seq_twoBlock_add i 1 (by omega), seq_twoBlock_add i 2 (by omega),
        seq_twoBlock_add i 3 (by omega), seq_twoBlock_add i 5 (by omega)]
    simp [hi] at h
    rcases h with ((h1 | h2) | h3) | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h5))
  · intro g hg
    have hchk : forAllSym (fun a =>
        ([1, 2, 3, 5] : List Nat).all (fun g =>
          existsNat 60 (fun i =>
            seqSmall i == a &&
            forAllNat g (fun t => t == 0 || seqSmall (i + t) != a) &&
            seqSmall (i + g) == a))) = true := by decide
    have h1 := List.all_eq_true.mp (forAllSym_spec hchk a) g hg
    obtain ⟨i, hi60, hok⟩ := existsNat_spec h1
    have hg5 : g ≤ 5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      omega
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨h0, hmid⟩, hlast⟩ := hok
    refine ⟨i, ?_, ?_, ?_⟩
    · rw [seq_eq_seqSmall i (by omega)]; exact h0
    · intro t ht1 htg
      have hm := forAllNat_spec hmid t htg
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hm
      rcases hm with ht0 | hne
      · omega
      · rw [seq_eq_seqSmall (i + t) (by omega)]; exact hne
    · rw [seq_eq_seqSmall (i + g) (by omega)]; exact hlast

/-- Count of occurrences of letter `a` in `seq[i .. i + n - 1]`. -/
def countIn (i : Nat) : Nat → Sym → Nat
  | 0, _ => 0
  | n + 1, a => countIn i n a + if seq (i + n) = a then 1 else 0

theorem countIn_add (i m n : Nat) (a : Sym) :
    countIn i (m + n) a = countIn i m a + countIn (i + m) n a := by
  induction n with
  | zero => simp [countIn]
  | succ n ih =>
    have e1 : m + (n + 1) = (m + n) + 1 := by omega
    have e2 : i + (m + n) = i + m + n := by omega
    rw [e1, countIn, countIn, ih, e2]; omega

/-- Every aligned triple contains each letter a ∈ {1,2,3} exactly once. -/
theorem countIn_aligned_triple (j : Nat) (a : Sym) : countIn (3 * j) 3 a = 1 := by
  obtain ⟨h01, h12, h02⟩ := aligned_triple_perm j
  simp only [countIn, Nat.add_zero]
  cases ha : a <;> cases h0 : seq (3 * j) <;> cases h1 : seq (3 * j + 1) <;>
    cases h2 : seq (3 * j + 2) <;> simp_all

theorem countIn_aligned_triples (j m : Nat) (a : Sym) : countIn (3 * j) (3 * m) a = m := by
  induction m with
  | zero => simp [countIn]
  | succ m ih =>
    have e1 : 3 * (m + 1) = 3 * m + 3 := by omega
    have e2 : 3 * j + 3 * m = 3 * (j + m) := by omega
    rw [e1, countIn_add, ih, e2, countIn_aligned_triple]

/-- Exact prefix discrepancy bound: `|3 * #_a(x[0..N-1]) - N| ≤ 2` (i.e. `≤ 2/3`),
    and equality 2/3 is attained at N = 1, a = s1. -/
theorem prefix_discrepancy (N : Nat) (a : Sym) :
    3 * countIn 0 N a ≤ N + 2 ∧ N ≤ 3 * countIn 0 N a + 2 := by
  let q := N / 3
  let r := N % 3
  have hN : N = 3 * q + r := (Nat.div_add_mod N 3).symm
  have hr : r < 3 := Nat.mod_lt N (by omega)
  rw [hN, countIn_add, show 0 + 3 * q = 3 * q from Nat.zero_add _,
      show countIn 0 (3 * q) a = q from by simpa using countIn_aligned_triples 0 q a]
  have hrem_le : countIn (3 * q) r a ≤ min r 1 := by
    by_cases hr0 : r = 0
    · simp [hr0, countIn]
    · have hfull := countIn_aligned_triple q a
      have hsplit := countIn_add (3 * q) r (3 - r) a
      rw [show r + (3 - r) = 3 by omega] at hsplit
      omega
  omega

theorem prefix_discrepancy_attained : 3 * countIn 0 1 .s1 = 1 + 2 := by
  simp [countIn, seq_0]

/-! ### Theorem 5.3: Exact Abelian Complexity for ALL n ≥ 1 -/

abbrev Parikh := Nat × Nat × Nat

def parikhWin (i n : Nat) : Parikh :=
  (countIn i n .s1, countIn i n .s2, countIn i n .s3)

theorem parikhWin_sum (i n : Nat) :
    countIn i n .s1 + countIn i n .s2 + countIn i n .s3 = n := by
  induction n with
  | zero => simp [countIn]
  | succ n ih =>
    simp only [countIn]
    cases seq (i + n) <;> simp <;> omega

/-- Exact Parikh vector set for length n ≥ 1. -/
def expectedParikh (n : Nat) : List Parikh :=
  let q := n / 3
  match n % 3 with
  | 0 =>
    [(q, q, q),
     (q + 1, q - 1, q), (q + 1, q, q - 1),
     (q - 1, q + 1, q), (q, q + 1, q - 1),
     (q - 1, q, q + 1), (q, q - 1, q + 1)]
  | 1 =>
    if n == 1 || n == 7 then
      [(q + 1, q, q), (q, q + 1, q), (q, q, q + 1)]
    else
      [(q + 1, q, q), (q, q + 1, q), (q, q, q + 1),
       (q - 1, q + 1, q + 1), (q + 1, q - 1, q + 1), (q + 1, q + 1, q - 1)]
  | _ =>
    [(q, q + 1, q + 1), (q + 1, q, q + 1), (q + 1, q + 1, q),
     (q + 2, q, q), (q, q + 2, q), (q, q, q + 2)]

theorem expectedParikh_length (n : Nat) (hn : n ≥ 1) :
    (expectedParikh n).length =
      if n = 1 ∨ n = 7 then 3 else if n % 3 = 0 then 7 else 6 := by
  unfold expectedParikh
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · have hne17 : ¬ (n = 1 ∨ n = 7) := by omega
    simp [hm0, hne17]
  · simp only [hm1]
    by_cases h17 : n = 1 ∨ n = 7
    · rcases h17 with rfl | rfl <;> simp
    · have hb : (n == 1 || n == 7) = false := by
        cases h1 : (n == 1) <;> cases h7 : (n == 7) <;> simp_all
      simp [hb, h17]
  · have hne17 : ¬ (n = 1 ∨ n = 7) := by omega
    simp [hm2, hne17]

theorem expectedParikh_nodup (n : Nat) (hn : n ≥ 1) : (expectedParikh n).Nodup := by
  unfold expectedParikh
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · have hq : n / 3 ≥ 1 := by omega
    simp only [hm0, List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, and_true, Prod.mk.injEq]
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_⟩, ⟨?_,?_,?_⟩, ⟨?_,?_⟩, ?_⟩ <;> omega
  · simp only [hm1]
    by_cases h17 : (n == 1 || n == 7) = true
    · simp only [h17, ↓reduceIte, List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, and_true, Prod.mk.injEq]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
    · simp only [h17, Bool.false_eq_true, ↓reduceIte, List.nodup_cons, List.nodup_nil,
        List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true, Prod.mk.injEq]
      have hq : n / 3 ≥ 1 := by
        have : n ≠ 1 := by intro h; subst h; simp at h17
        omega
      refine ⟨⟨?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_⟩, ⟨?_,?_,?_⟩, ⟨?_,?_⟩, ?_⟩ <;> omega
  · simp only [hm2, List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, and_true, Prod.mk.injEq]
    refine ⟨⟨?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_⟩, ⟨?_,?_,?_⟩, ⟨?_,?_⟩, ?_⟩ <;> omega

/-- Anomalous 1-balance at n = 7: every length-7 factor has Parikh vector a permutation of (2, 2, 3). -/
theorem abelian_7_one_balanced (i : Nat) :
    parikhWin i 7 ∈ [(3, 2, 2), (2, 3, 2), (2, 2, 3)] := by
  have hchk : forAllSym (fun a => forAllSym (fun b => forAllNat 18 (fun r =>
      let cnt := fun s => ((List.range 7).filter (fun t => col2 a b (r + t) == s)).length
      let v := (cnt .s1, cnt .s2, cnt .s3)
      v == (3, 2, 2) || v == (2, 3, 2) || v == (2, 2, 3)))) = true := by decide
  have h := forAllNat_spec (forAllSym_spec (forAllSym_spec hchk (seq (i / 18))) (seq (i / 18 + 1)))
    (i % 18) (Nat.mod_lt i (by omega))
  have hcnt : ∀ s, countIn i 7 s = ((List.range 7).filter (fun t => col2 (seq (i / 18)) (seq (i / 18 + 1)) (i % 18 + t) == s)).length := by
    intro s
    suffices ∀ m ≤ 7, countIn i m s =
        ((List.range m).filter (fun t => col2 (seq (i / 18)) (seq (i / 18 + 1)) (i % 18 + t) == s)).length from
      this 7 (Nat.le_refl 7)
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [countIn, ih (by omega), List.range_succ, List.filter_append, List.length_append]
      rw [seq_twoBlock_add i m (by omega)]
      simp only [List.filter_cons, List.filter_nil]
      cases hEq : (col2 (seq (i / 18)) (seq (i / 18 + 1)) (i % 18 + m) == s)
      · have hne : col2 (seq (i / 18)) (seq (i / 18 + 1)) (i % 18 + m) ≠ s := beq_eq_false_iff_ne.mp hEq
        simp [hne]
      · have heq : col2 (seq (i / 18)) (seq (i / 18 + 1)) (i % 18 + m) = s := beq_iff_eq.mp hEq
        simp [heq]
  unfold parikhWin
  rw [hcnt .s1, hcnt .s2, hcnt .s3]
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h <;> simp [h]

/-- Upper bound: every length-n Parikh vector lies in `expectedParikh n`. -/
theorem parikhWin_mem_expected (i n : Nat) (hn : n ≥ 1) :
    parikhWin i n ∈ expectedParikh n := by
  by_cases hn7 : n = 7
  · subst hn7; simpa [expectedParikh] using abelian_7_one_balanced i
  · let q := n / 3
    have hsum := parikhWin_sum i n
    let j1 := (i + 2) / 3
    let j2 := (i + n) / 3
    have hbound : ∀ a,
        (j2 - j1) ≤ countIn i n a ∧
        countIn i n a ≤ (if i < 3 * j1 then 1 else 0) + (j2 - j1) + (if 3 * j2 < i + n then 1 else 0) := by
      intro a
      by_cases hj : j1 ≤ j2
      · have heq1 : n = (3 * j1 - i) + (3 * (j2 - j1) + (i + n - 3 * j2)) := by omega
        have hsp1 : countIn i n a =
            countIn i (3 * j1 - i) a + countIn (3 * j1) (3 * (j2 - j1)) a +
            countIn (3 * j2) (i + n - 3 * j2) a := by
          conv => lhs; rw [heq1]
          rw [countIn_add, countIn_add]
          have e1 : i + (3 * j1 - i) = 3 * j1 := by omega
          have e2 : 3 * j1 + 3 * (j2 - j1) = 3 * j2 := by omega
          rw [e1, e2]; omega
        rw [countIn_aligned_triples] at hsp1
        have hL : countIn i (3 * j1 - i) a ≤ if i < 3 * j1 then 1 else 0 := by
          by_cases hlt : i < 3 * j1
          · simp only [hlt, ↓reduceIte]
            have htri := countIn_aligned_triple (j1 - 1) a
            have e : 3 = (i - 3 * (j1 - 1)) + (3 * j1 - i) := by omega
            have hadd := countIn_add (3 * (j1 - 1)) (i - 3 * (j1 - 1)) (3 * j1 - i) a
            rw [← e, htri] at hadd
            have e2 : 3 * (j1 - 1) + (i - 3 * (j1 - 1)) = i := by omega
            rw [e2] at hadd; omega
          · have h0 : 3 * j1 - i = 0 := by omega
            simp [hlt, h0, countIn]
        have hR : countIn (3 * j2) (i + n - 3 * j2) a ≤ if 3 * j2 < i + n then 1 else 0 := by
          by_cases hlt : 3 * j2 < i + n
          · simp only [hlt, ↓reduceIte]
            have htri := countIn_aligned_triple j2 a
            have e : 3 = (i + n - 3 * j2) + (3 - (i + n - 3 * j2)) := by omega
            have hadd := countIn_add (3 * j2) (i + n - 3 * j2) (3 - (i + n - 3 * j2)) a
            rw [← e, htri] at hadd; omega
          · have h0 : i + n - 3 * j2 = 0 := by omega
            simp [hlt, h0, countIn]
        omega
      · have hle1 : countIn i n a ≤ 1 := by
          have htri := countIn_aligned_triple (i / 3) a
          have h1 : i + n ≤ 3 * (i / 3 + 1) := by omega
          have e1 : 3 = (i - 3 * (i / 3)) + (n + (3 * (i / 3 + 1) - (i + n))) := by omega
          have ha1 := countIn_add (3 * (i / 3)) (i - 3 * (i / 3)) (n + (3 * (i / 3 + 1) - (i + n))) a
          rw [← e1, htri] at ha1
          have e2 : 3 * (i / 3) + (i - 3 * (i / 3)) = i := by omega
          rw [e2, countIn_add] at ha1
          omega
        have hlt1 : i < 3 * j1 := by omega
        simp only [hlt1, ↓reduceIte]
        omega
    obtain ⟨h1L, h1U⟩ := hbound .s1
    obtain ⟨h2L, h2U⟩ := hbound .s2
    obtain ⟨h3L, h3U⟩ := hbound .s3
    unfold expectedParikh parikhWin
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    generalize hc1 : countIn i n .s1 = a at hsum h1L h1U ⊢
    generalize hc2 : countIn i n .s2 = b at hsum h2L h2U ⊢
    generalize hc3 : countIn i n .s3 = c at hsum h3L h3U ⊢
    rcases hmod with hm0 | hm1 | hm2
    · have hq_ge1 : q ≥ 1 := by omega
      have hlo : q - 1 ≤ j2 - j1 := by omega
      have hhi : (if i < 3 * j1 then 1 else 0) + (j2 - j1) + (if 3 * j2 < i + n then 1 else 0) ≤ q + 1 := by
        by_cases h1 : i < 3 * j1 <;> by_cases h2 : 3 * j2 < i + n <;> simp [h1, h2] <;> omega
      simp only [hm0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      have ha : a = q - 1 ∨ a = q ∨ a = q + 1 := by omega
      have hb : b = q - 1 ∨ b = q ∨ b = q + 1 := by omega
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exfalso; omega
      · right; right; right; right; right; left; exact ⟨rfl, rfl, by omega⟩
      · right; right; right; left; exact ⟨rfl, rfl, by omega⟩
      · right; right; right; right; right; right; exact ⟨rfl, rfl, by omega⟩
      · left; exact ⟨rfl, rfl, by omega⟩
      · right; right; right; right; left; exact ⟨rfl, rfl, by omega⟩
      · right; left; exact ⟨rfl, rfl, by omega⟩
      · right; right; left; exact ⟨rfl, rfl, by omega⟩
      · exfalso; omega
    · simp only [hm1]
      by_cases hn1 : n = 1
      · subst hn1
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq]
        have ha : a = 0 ∨ a = 1 := by omega
        have hb : b = 0 ∨ b = 1 := by omega
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · right; right; exact ⟨rfl, rfl, by omega⟩
        · right; left; exact ⟨rfl, rfl, by omega⟩
        · left; exact ⟨rfl, rfl, by omega⟩
        · exfalso; omega
      · have h17 : (n == 1 || n == 7) = false := by
          cases h1 : (n == 1) <;> cases h7 : (n == 7) <;> simp_all
        simp only [h17, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq]
        have hq_ge1 : q ≥ 1 := by omega
        have hlo : q - 1 ≤ j2 - j1 := by omega
        have hhi : (if i < 3 * j1 then 1 else 0) + (j2 - j1) + (if 3 * j2 < i + n then 1 else 0) ≤ q + 1 := by
          by_cases h1 : i < 3 * j1 <;> by_cases h2 : 3 * j2 < i + n <;> simp [h1, h2] <;> omega
        have ha : a = q - 1 ∨ a = q ∨ a = q + 1 := by omega
        have hb : b = q - 1 ∨ b = q ∨ b = q + 1 := by omega
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exfalso; omega
        · exfalso; omega
        · right; right; right; left; exact ⟨rfl, rfl, by omega⟩
        · exfalso; omega
        · right; right; left; exact ⟨rfl, rfl, by omega⟩
        · right; left; exact ⟨rfl, rfl, by omega⟩
        · right; right; right; right; left; exact ⟨rfl, rfl, by omega⟩
        · left; exact ⟨rfl, rfl, by omega⟩
        · right; right; right; right; right; exact ⟨rfl, rfl, by omega⟩
    · have hlo : q ≤ j2 - j1 := by omega
      have hhi : (if i < 3 * j1 then 1 else 0) + (j2 - j1) + (if 3 * j2 < i + n then 1 else 0) ≤ q + 2 := by
        by_cases h1 : i < 3 * j1 <;> by_cases h2 : 3 * j2 < i + n <;> simp [h1, h2] <;> omega
      simp only [hm2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      have ha : a = q ∨ a = q + 1 ∨ a = q + 2 := by omega
      have hb : b = q ∨ b = q + 1 ∨ b = q + 2 := by omega
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · right; right; right; right; right; exact ⟨rfl, rfl, by omega⟩
      · left; exact ⟨rfl, rfl, by omega⟩
      · right; right; right; right; left; exact ⟨rfl, rfl, by omega⟩
      · right; left; exact ⟨rfl, rfl, by omega⟩
      · right; right; left; exact ⟨rfl, rfl, by omega⟩
      · exfalso; omega
      · right; right; right; left; exact ⟨rfl, rfl, by omega⟩
      · exfalso; omega
      · exfalso; omega

theorem countIn_triple_boundary_r0 (j q : Nat) (hq : q ≥ 1) (a : Sym) :
    countIn (3 * j + 2) (3 * q) a =
      q - (if seq (3 * (j + q) + 2) = a then 1 else 0) + (if seq (3 * j + 2) = a then 1 else 0) := by
  have heq : 3 * q = 1 + (3 * (q - 1) + 2) := by omega
  conv => lhs; rw [heq]
  rw [countIn_add, countIn_add]
  have e1 : 3 * j + 2 + 1 = 3 * (j + 1) := by omega
  have e2 : 3 * (j + 1) + 3 * (q - 1) = 3 * (j + q) := by omega
  rw [e1, countIn_aligned_triples, e2]
  have h1 : countIn (3 * j + 2) 1 a = if seq (3 * j + 2) = a then 1 else 0 := by simp [countIn]
  have h2 : countIn (3 * (j + q)) 2 a + (if seq (3 * (j + q) + 2) = a then 1 else 0) = 1 := by
    have ht := countIn_aligned_triple (j + q) a
    simpa [countIn] using ht
  rw [h1]; omega

theorem countIn_triple_boundary_r1 (j q : Nat) (hq : q ≥ 1) (a : Sym) :
    countIn (3 * j + 1) (3 * q + 1) a =
      q + 1 - (if seq (3 * j) = a then 1 else 0) - (if seq (3 * (j + q) + 2) = a then 1 else 0) := by
  have heq : 3 * q + 1 = 2 + (3 * (q - 1) + 2) := by omega
  conv => lhs; rw [heq]
  rw [countIn_add, countIn_add]
  have e1 : 3 * j + 1 + 2 = 3 * (j + 1) := by omega
  have e2 : 3 * (j + 1) + 3 * (q - 1) = 3 * (j + q) := by omega
  rw [e1, countIn_aligned_triples, e2]
  have hL : (if seq (3 * j) = a then 1 else 0) + countIn (3 * j + 1) 2 a = 1 := by
    have ht := countIn_aligned_triple j a
    have hs := countIn_add (3 * j) 1 2 a
    rw [show 1 + 2 = 3 from rfl, ht] at hs
    have h0 : countIn (3 * j) 1 a = if seq (3 * j) = a then 1 else 0 := by simp [countIn]
    rw [h0] at hs; omega
  have hR : countIn (3 * (j + q)) 2 a + (if seq (3 * (j + q) + 2) = a then 1 else 0) = 1 := by
    have ht := countIn_aligned_triple (j + q) a
    simpa [countIn] using ht
  omega

theorem countIn_triple_boundary_r2 (j q : Nat) (a : Sym) :
    countIn (3 * j + 2) (3 * q + 2) a =
      q + (if seq (3 * j + 2) = a then 1 else 0) + (if seq (3 * (j + q + 1)) = a then 1 else 0) := by
  have heq : 3 * q + 2 = 1 + (3 * q + 1) := by omega
  conv => lhs; rw [heq]
  rw [countIn_add, countIn_add]
  have e1 : 3 * j + 2 + 1 = 3 * (j + 1) := by omega
  have e2 : 3 * (j + 1) + 3 * q = 3 * (j + q + 1) := by omega
  rw [e1, countIn_aligned_triples, e2]
  simp [countIn]; omega

/-- Block-level check for D ≥ 1: for every residue t ∈ 0..5, across ALL block pairs (su, sv)
    we realize all required boundary triple pairs! -/
def abRealizeBlocksOk : Bool :=
  forAllNat 6 fun t =>
    (forAllSym fun a => forAllSym fun b => (a == b) ||
      existsNat 6 fun j => existsNat 3 fun u => existsNat 3 fun v =>
        let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
        let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
        (col (3 * j + 2) su == a) && (col (3 * ((j + t) % 6) + 2) sv == b)) &&
    (forAllSym fun a =>
      existsNat 6 fun j => existsNat 3 fun u => existsNat 3 fun v =>
        let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
        let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
        (col (3 * j) su == a) && (col (3 * ((j + t) % 6) + 2) sv == a)) &&
    (forAllSym fun a =>
      existsNat 6 fun j => existsNat 3 fun u => existsNat 3 fun v =>
        let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
        let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
        (col (3 * j + 2) su == a) && (col (3 * ((j + t + 1) % 6)) sv == a))

def abRealizeSmallQOk : Bool :=
  (forAllNat 5 fun qm1 =>
    let q := qm1 + 1
    forAllSym fun a => forAllSym fun b => (a == b) ||
      existsNat 6 fun j => existsNat 3 fun u => existsNat 3 fun v =>
        let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
        let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
        (col (3 * j + 2) su == a) && (col2 su sv (3 * (j + q) + 2) == b)) &&
  (forAllNat 5 fun qm1 =>
    let q := qm1 + 1
    (q == 2) ||
    forAllSym fun a =>
      existsNat 6 fun j => existsNat 3 fun u => existsNat 3 fun v =>
        let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
        let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
        (col (3 * j) su == a) && (col2 su sv (3 * (j + q) + 2) == a)) &&
  (forAllNat 6 fun q =>
    forAllSym fun a =>
      existsNat 6 fun j => existsNat 3 fun u => existsNat 3 fun v =>
        let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
        let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
        (col (3 * j + 2) su == a) && (col2 su sv (3 * (j + q + 1)) == a))

theorem abRealizeBlocksOk_true : abRealizeBlocksOk = true := by decide
theorem abRealizeSmallQOk_true : abRealizeSmallQOk = true := by decide

theorem realize_triple_r0 (q : Nat) (hq : q ≥ 1) (a b : Sym) (hab : a ≠ b) :
    ∃ j, seq (3 * j + 2) = a ∧ seq (3 * (j + q) + 2) = b := by
  by_cases hlt6 : q < 6
  · have hsmall := abRealizeSmallQOk_true
    simp only [abRealizeSmallQOk, Bool.and_eq_true] at hsmall
    have h1 := forAllSym_spec (forAllSym_spec (forAllNat_spec hsmall.1.1 (q - 1) (by omega)) a) b
    have hne : (a == b) = false := beq_false_of_ne hab
    have hq_eq : q - 1 + 1 = q := by omega
    simp only [hq_eq, hne, Bool.false_or] at h1
    obtain ⟨j0, hj0, h2⟩ := existsNat_spec h1
    obtain ⟨u, _, h3⟩ := existsNat_spec h2
    obtain ⟨v, _, h4⟩ := existsNat_spec h3
    simp only [Bool.and_eq_true, beq_iff_eq] at h4
    let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
    let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
    obtain ⟨m, hm1, hm2⟩ := all_pairs_occur su sv
    refine ⟨6 * m + j0, ?_, ?_⟩
    · have e1 : 3 * (6 * m + j0) + 2 = 18 * m + (3 * j0 + 2) := by omega
      rw [e1, seq_18 m _ (by omega), hm1]; exact h4.1
    · have e2 : 3 * (6 * m + j0 + q) + 2 = 18 * m + (3 * (j0 + q) + 2) := by omega
      rw [e2, seq_twoBlock m _ (by omega), hm1, hm2]; exact h4.2
  · let D := q / 6
    let t := q % 6
    have hD : D ≥ 1 := by omega
    have ht : t < 6 := Nat.mod_lt q (by omega)
    have hblk := forAllNat_spec abRealizeBlocksOk_true t ht
    simp only [Bool.and_eq_true] at hblk
    have h1 := forAllSym_spec (forAllSym_spec hblk.1.1 a) b
    have hne : (a == b) = false := beq_false_of_ne hab
    simp only [hne, Bool.false_or] at h1
    obtain ⟨j0, hj0, h2⟩ := existsNat_spec h1
    obtain ⟨u, _, h3⟩ := existsNat_spec h2
    obtain ⟨v, _, h4⟩ := existsNat_spec h3
    simp only [Bool.and_eq_true, beq_iff_eq] at h4
    let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
    let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
    let lag := D + (j0 + t) / 6
    obtain ⟨m, hm1, hm2⟩ := full_lag_mixing lag (by omega) su sv
    refine ⟨6 * m + j0, ?_, ?_⟩
    · have e1 : 3 * (6 * m + j0) + 2 = 18 * m + (3 * j0 + 2) := by omega
      rw [e1, seq_18 m _ (by omega), hm1]; exact h4.1
    · have e2 : 3 * (6 * m + j0 + q) + 2 = 18 * (m + lag) + (3 * ((j0 + t) % 6) + 2) := by omega
      rw [e2, seq_18 (m + lag) _ (by omega), hm2]; exact h4.2

theorem realize_triple_r1 (q : Nat) (hq : q ≥ 1) (hne2 : q ≠ 2) (a : Sym) :
    ∃ j, seq (3 * j) = a ∧ seq (3 * (j + q) + 2) = a := by
  by_cases hlt6 : q < 6
  · have hsmall := abRealizeSmallQOk_true
    simp only [abRealizeSmallQOk, Bool.and_eq_true] at hsmall
    have h1 := forAllNat_spec hsmall.1.2 (q - 1) (by omega)
    have hq_eq : q - 1 + 1 = q := by omega
    have hne2_b : (q == 2) = false := beq_false_of_ne hne2
    simp only [hq_eq, hne2_b, Bool.false_or] at h1
    have h2 := forAllSym_spec h1 a
    obtain ⟨j0, hj0, h3⟩ := existsNat_spec h2
    obtain ⟨u, _, h4⟩ := existsNat_spec h3
    obtain ⟨v, _, h5⟩ := existsNat_spec h4
    simp only [Bool.and_eq_true, beq_iff_eq] at h5
    let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
    let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
    obtain ⟨m, hm1, hm2⟩ := all_pairs_occur su sv
    refine ⟨6 * m + j0, ?_, ?_⟩
    · have e1 : 3 * (6 * m + j0) = 18 * m + 3 * j0 := by omega
      rw [e1, seq_18 m _ (by omega), hm1]; exact h5.1
    · have e2 : 3 * (6 * m + j0 + q) + 2 = 18 * m + (3 * (j0 + q) + 2) := by omega
      rw [e2, seq_twoBlock m _ (by omega), hm1, hm2]; exact h5.2
  · let D := q / 6
    let t := q % 6
    have hD : D ≥ 1 := by omega
    have ht : t < 6 := Nat.mod_lt q (by omega)
    have hblk := forAllNat_spec abRealizeBlocksOk_true t ht
    simp only [Bool.and_eq_true] at hblk
    have h1 := forAllSym_spec hblk.1.2 a
    obtain ⟨j0, hj0, h2⟩ := existsNat_spec h1
    obtain ⟨u, _, h3⟩ := existsNat_spec h2
    obtain ⟨v, _, h4⟩ := existsNat_spec h3
    simp only [Bool.and_eq_true, beq_iff_eq] at h4
    let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
    let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
    let lag := D + (j0 + t) / 6
    obtain ⟨m, hm1, hm2⟩ := full_lag_mixing lag (by omega) su sv
    refine ⟨6 * m + j0, ?_, ?_⟩
    · have e1 : 3 * (6 * m + j0) = 18 * m + 3 * j0 := by omega
      rw [e1, seq_18 m _ (by omega), hm1]; exact h4.1
    · have e2 : 3 * (6 * m + j0 + q) + 2 = 18 * (m + lag) + (3 * ((j0 + t) % 6) + 2) := by omega
      rw [e2, seq_18 (m + lag) _ (by omega), hm2]; exact h4.2

theorem realize_triple_r2 (q : Nat) (a : Sym) :
    ∃ j, seq (3 * j + 2) = a ∧ seq (3 * (j + q + 1)) = a := by
  by_cases hlt6 : q < 6
  · have hsmall := abRealizeSmallQOk_true
    simp only [abRealizeSmallQOk, Bool.and_eq_true] at hsmall
    have h1 := forAllSym_spec (forAllNat_spec hsmall.2 q hlt6) a
    obtain ⟨j0, hj0, h2⟩ := existsNat_spec h1
    obtain ⟨u, _, h3⟩ := existsNat_spec h2
    obtain ⟨v, _, h4⟩ := existsNat_spec h3
    simp only [Bool.and_eq_true, beq_iff_eq] at h4
    let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
    let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
    obtain ⟨m, hm1, hm2⟩ := all_pairs_occur su sv
    refine ⟨6 * m + j0, ?_, ?_⟩
    · have e1 : 3 * (6 * m + j0) + 2 = 18 * m + (3 * j0 + 2) := by omega
      rw [e1, seq_18 m _ (by omega), hm1]; exact h4.1
    · have e2 : 3 * (6 * m + j0 + q + 1) = 18 * m + 3 * (j0 + q + 1) := by omega
      rw [e2, seq_twoBlock m _ (by omega), hm1, hm2]; exact h4.2
  · let D := q / 6
    let t := q % 6
    have hD : D ≥ 1 := by omega
    have ht : t < 6 := Nat.mod_lt q (by omega)
    have hblk := forAllNat_spec abRealizeBlocksOk_true t ht
    simp only [Bool.and_eq_true] at hblk
    have h1 := forAllSym_spec hblk.2 a
    obtain ⟨j0, hj0, h2⟩ := existsNat_spec h1
    obtain ⟨u, _, h3⟩ := existsNat_spec h2
    obtain ⟨v, _, h4⟩ := existsNat_spec h3
    simp only [Bool.and_eq_true, beq_iff_eq] at h4
    let su := match u with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
    let sv := match v with | 0 => Sym.s1 | 1 => Sym.s2 | _ => Sym.s3
    let lag := D + (j0 + t + 1) / 6
    obtain ⟨m, hm1, hm2⟩ := full_lag_mixing lag (by omega) su sv
    refine ⟨6 * m + j0, ?_, ?_⟩
    · have e1 : 3 * (6 * m + j0) + 2 = 18 * m + (3 * j0 + 2) := by omega
      rw [e1, seq_18 m _ (by omega), hm1]; exact h4.1
    · have e2 : 3 * (6 * m + j0 + q + 1) = 18 * (m + lag) + 3 * ((j0 + t + 1) % 6) := by omega
      rw [e2, seq_18 (m + lag) _ (by omega), hm2]; exact h4.2

/-- Every letter occurs at index `0 (mod 3)` (inside block A at 0, 3, 6). -/
theorem sym_occurs_mod3_0 (a : Sym) : ∃ j, seq (3 * j) = a := by
  cases a
  · exact ⟨0, seq_0⟩
  · exact ⟨1, by rw [seq_eq_seqSmall 3 (by omega)]; decide⟩
  · exact ⟨2, by rw [seq_eq_seqSmall 6 (by omega)]; decide⟩

/-- Every letter occurs at index `2 (mod 3)` (inside block A at 2, 5, 8). -/
theorem sym_occurs_mod3_2 (a : Sym) : ∃ j, seq (3 * j + 2) = a := by
  cases a
  · exact ⟨1, by rw [seq_eq_seqSmall 5 (by omega)]; decide⟩
  · exact ⟨2, by rw [seq_eq_seqSmall 8 (by omega)]; decide⟩
  · exact ⟨0, seq_2⟩

/-- **Theorem 5.3 (Exact Abelian Complexity):**
    For EVERY n ≥ 1, `expectedParikh n` is a duplicate-free list of length
    `3` (if n ∈ {1, 7}), `7` (if 3 ∣ n), or `6` (otherwise), containing precisely
    the Parikh vectors of length-n factors of x. -/
theorem exact_abelian_complexity (n : Nat) (hn : n ≥ 1) :
    (expectedParikh n).length = (if n = 1 ∨ n = 7 then 3 else if n % 3 = 0 then 7 else 6) ∧
    (expectedParikh n).Nodup ∧
    ∀ v, v ∈ expectedParikh n ↔ ∃ i, parikhWin i n = v := by
  refine ⟨expectedParikh_length n hn, expectedParikh_nodup n hn, fun v => ⟨?_, fun ⟨i, hi⟩ => by
    rw [← hi]; exact parikhWin_mem_expected i n hn⟩⟩
  intro hv
  let q := n / 3
  -- Realize each vector in expectedParikh n!
  unfold expectedParikh at hv
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · simp only [hm0] at hv
    have hn_eq : n = 3 * q := by omega
    have hq_ge1 : q ≥ 1 := by omega
    rw [hn_eq]
    have hunit : ∀ a b, a ≠ b → ∃ i, parikhWin i (3 * q) =
        (q - (if b = Sym.s1 then 1 else 0) + (if a = Sym.s1 then 1 else 0),
         q - (if b = Sym.s2 then 1 else 0) + (if a = Sym.s2 then 1 else 0),
         q - (if b = Sym.s3 then 1 else 0) + (if a = Sym.s3 then 1 else 0)) := by
      intro a b hab
      obtain ⟨j, hj1, hj2⟩ := realize_triple_r0 q hq_ge1 a b hab
      refine ⟨3 * j + 2, ?_⟩
      simp only [parikhWin, countIn_triple_boundary_r0 j q hq_ge1, hj1, hj2]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨0, ?_⟩
      have hc := fun s => countIn_aligned_triples 0 q s
      simp only [Nat.mul_zero] at hc
      simp [parikhWin, hc, q]
    · simpa using hunit .s1 .s2 (by decide)
    · simpa using hunit .s1 .s3 (by decide)
    · simpa using hunit .s2 .s1 (by decide)
    · simpa using hunit .s2 .s3 (by decide)
    · simpa using hunit .s3 .s1 (by decide)
    · simpa using hunit .s3 .s2 (by decide)
  · simp only [hm1] at hv
    have hn_eq : n = 3 * q + 1 := by omega
    rw [hn_eq]
    have hplus : ∀ a, ∃ i, parikhWin i (3 * q + 1) =
        (q + (if a = Sym.s1 then 1 else 0), q + (if a = Sym.s2 then 1 else 0), q + (if a = Sym.s3 then 1 else 0)) := by
      intro a
      obtain ⟨j, hj⟩ := sym_occurs_mod3_2 a
      refine ⟨3 * j + 2, ?_⟩
      have hc : ∀ s, countIn (3 * j + 2) (3 * q + 1) s = q + (if a = s then 1 else 0) := by
        intro s
        have e : 3 * q + 1 = 1 + 3 * q := by omega
        rw [e, countIn_add]
        have e2 : 3 * j + 2 + 1 = 3 * (j + 1) := by omega
        rw [e2, countIn_aligned_triples]
        simp [countIn, hj]; omega
      simp [parikhWin, hc]
    by_cases h17 : (n == 1 || n == 7) = true
    · simp only [h17, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · simpa using hplus .s1
      · simpa using hplus .s2
      · simpa using hplus .s3
    · simp only [h17, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hv
      have hq_ge1 : q ≥ 1 := by
        have : n ≠ 1 := by intro h; subst h; simp at h17
        omega
      have hq_ne2 : q ≠ 2 := by
        intro h; have : n = 7 := by omega
        subst this; simp at h17
      have hminus : ∀ a, ∃ i, parikhWin i (3 * q + 1) =
          (q + 1 - (if a = Sym.s1 then 1 else 0) - (if a = Sym.s1 then 1 else 0),
           q + 1 - (if a = Sym.s2 then 1 else 0) - (if a = Sym.s2 then 1 else 0),
           q + 1 - (if a = Sym.s3 then 1 else 0) - (if a = Sym.s3 then 1 else 0)) := by
        intro a
        obtain ⟨j, hj1, hj2⟩ := realize_triple_r1 q hq_ge1 hq_ne2 a
        refine ⟨3 * j + 1, ?_⟩
        simp only [parikhWin, countIn_triple_boundary_r1 j q hq_ge1, hj1, hj2]
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hplus .s1
      · simpa using hplus .s2
      · simpa using hplus .s3
      · obtain ⟨i, hi⟩ := hminus .s1; refine ⟨i, ?_⟩; rw [hi]; simp; omega
      · obtain ⟨i, hi⟩ := hminus .s2; refine ⟨i, ?_⟩; rw [hi]; simp; omega
      · obtain ⟨i, hi⟩ := hminus .s3; refine ⟨i, ?_⟩; rw [hi]; simp; omega
  · simp only [hm2] at hv
    have hn_eq : n = 3 * q + 2 := by omega
    rw [hn_eq]
    have hmiss : ∀ a, ∃ i, parikhWin i (3 * q + 2) =
        (q + 1 - (if a = Sym.s1 then 1 else 0),
         q + 1 - (if a = Sym.s2 then 1 else 0),
         q + 1 - (if a = Sym.s3 then 1 else 0)) := by
      intro a
      obtain ⟨j, hj⟩ := sym_occurs_mod3_0 a
      refine ⟨3 * j + 1, ?_⟩
      have hc : ∀ s, countIn (3 * j + 1) (3 * q + 2) s = q + 1 - (if a = s then 1 else 0) := by
        intro s
        have e : 3 * q + 2 = 2 + 3 * q := by omega
        rw [e, countIn_add]
        have e2 : 3 * j + 1 + 2 = 3 * (j + 1) := by omega
        rw [e2, countIn_aligned_triples]
        have htri := countIn_aligned_triple j s
        have hs := countIn_add (3 * j) 1 2 s
        rw [show 1 + 2 = 3 from rfl, htri] at hs
        have h0 : countIn (3 * j) 1 s = if seq (3 * j) = s then 1 else 0 := by simp [countIn]
        rw [h0, hj] at hs; omega
      simp [parikhWin, hc]
    have hdup : ∀ a, ∃ i, parikhWin i (3 * q + 2) =
        (q + (if a = Sym.s1 then 1 else 0) + (if a = Sym.s1 then 1 else 0),
         q + (if a = Sym.s2 then 1 else 0) + (if a = Sym.s2 then 1 else 0),
         q + (if a = Sym.s3 then 1 else 0) + (if a = Sym.s3 then 1 else 0)) := by
      intro a
      obtain ⟨j, hj1, hj2⟩ := realize_triple_r2 q a
      refine ⟨3 * j + 2, ?_⟩
      simp only [parikhWin, countIn_triple_boundary_r2 j q, hj1, hj2]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨i, hi⟩ := hmiss .s1; refine ⟨i, ?_⟩; rw [hi]; simp [q]
    · obtain ⟨i, hi⟩ := hmiss .s2; refine ⟨i, ?_⟩; rw [hi]; simp [q]
    · obtain ⟨i, hi⟩ := hmiss .s3; refine ⟨i, ?_⟩; rw [hi]; simp [q]
    · obtain ⟨i, hi⟩ := hdup .s1; refine ⟨i, ?_⟩; rw [hi]; simp [q]
    · obtain ⟨i, hi⟩ := hdup .s2; refine ⟨i, ?_⟩; rw [hi]; simp [q]
    · obtain ⟨i, hi⟩ := hdup .s3; refine ⟨i, ?_⟩; rw [hi]; simp [q]

/-! ### Exact 2-Factor Stationary Frequencies (1/27 for doubles, 4/27 for distinct pairs) -/

def freq2Weight (a b : Sym) : Nat :=
  if a = b then 1 else 4

def trans2Count (a b x y : Sym) : Nat :=
  ((List.range 18).filter (fun r => col2 x y r == a && col2 x y (r + 1) == b)).length

/-- Exact stationary eigenvector equation M₂ · w = 18 · w (total weight 27). -/
theorem stationary_freq2 (a b : Sym) :
    (Sym.all.flatMap fun x => Sym.all.map fun y =>
      freq2Weight x y * trans2Count a b x y).sum = 18 * freq2Weight a b := by
  have hchk : forAllSym (fun a => forAllSym (fun b =>
      (Sym.all.flatMap fun x => Sym.all.map fun y =>
        freq2Weight x y * trans2Count a b x y).sum == 18 * freq2Weight a b)) = true := by decide
  exact beq_iff_eq.mp (forAllSym_spec (forAllSym_spec hchk a) b)

theorem freq2Weight_sum :
    (Sym.all.flatMap fun x => Sym.all.map fun y => freq2Weight x y).sum = 27 := by decide

/-! ### Theorem 5.1: Bispecial Collapse at L = 7 & Exact Complexity Scaling Law -/

/-- No length-7 factor has both `2` and `3` as left extensions. -/
theorem no_left_23_len7 {i j : Nat} (hi : i > 0) (hj : j > 0)
    (heq : ∀ t < 7, seq (i + t) = seq (j + t)) :
    ¬ (seq (i - 1) = .s2 ∧ seq (j - 1) = .s3) := by
  have hsync := sync_length_7 heq
  intro ⟨hL1, hL2⟩
  let i0 := i - 1
  let j0 := j - 1
  have hmod_eq : i0 % 18 = j0 % 18 := by omega
  -- Both length-8 windows starting at i0, j0 share the same residue r = i0 % 18 < 18,
  -- agree on offsets 1..7, and have `2` vs `3` at offset 0 — check impossibility in col2!
  have hchk : forAllSym (fun a1 => forAllSym (fun b1 =>
      forAllSym (fun a2 => forAllSym (fun b2 =>
        forAllNat 18 (fun r =>
          !(col2 a1 b1 r == .s2 && col2 a2 b2 r == .s3 &&
            forAllNat 7 (fun t => col2 a1 b1 (r + 1 + t) == col2 a2 b2 (r + 1 + t)))))))) = true := by
    decide
  have h := forAllNat_spec
    (forAllSym_spec (forAllSym_spec (forAllSym_spec (forAllSym_spec hchk
      (seq (i0 / 18))) (seq (i0 / 18 + 1))) (seq (j0 / 18))) (seq (j0 / 18 + 1)))
    (i0 % 18) (Nat.mod_lt i0 (by omega))
  have hc01 : col2 (seq (i0 / 18)) (seq (i0 / 18 + 1)) (i0 % 18) = .s2 := by
    rw [← seq_twoBlock_self i0]; exact hL1
  have hc02 : col2 (seq (j0 / 18)) (seq (j0 / 18 + 1)) (i0 % 18) = .s3 := by
    rw [hmod_eq, ← seq_twoBlock_self j0]; exact hL2
  have hall : forAllNat 7 (fun t =>
      col2 (seq (i0 / 18)) (seq (i0 / 18 + 1)) (i0 % 18 + 1 + t) ==
      col2 (seq (j0 / 18)) (seq (j0 / 18 + 1)) (i0 % 18 + 1 + t)) = true := by
    suffices ∀ m ≤ 7, forAllNat m (fun t =>
        col2 (seq (i0 / 18)) (seq (i0 / 18 + 1)) (i0 % 18 + 1 + t) ==
        col2 (seq (j0 / 18)) (seq (j0 / 18 + 1)) (i0 % 18 + 1 + t)) = true from
      this 7 (Nat.le_refl 7)
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      simp only [forAllNat, Bool.and_eq_true, beq_iff_eq]
      refine ⟨ihm (by omega), ?_⟩
      have e1 : i0 % 18 + 1 + m = i0 % 18 + (1 + m) := by omega
      rw [e1, ← seq_twoBlock_add i0 (1 + m) (by omega), hmod_eq, ← seq_twoBlock_add j0 (1 + m) (by omega)]
      have ei : i0 + (1 + m) = i + m := by omega
      have ej : j0 + (1 + m) = j + m := by omega
      rw [ei, ej]; exact heq m (by omega)
  simp [hc01, hc02, hall] at h

/-- No length-7 factor has both `1` and `2` as right extensions. -/
theorem no_right_12_len7 {i j : Nat}
    (heq : ∀ t < 7, seq (i + t) = seq (j + t)) :
    ¬ (seq (i + 7) = .s1 ∧ seq (j + 7) = .s2) := by
  have hsync := sync_length_7 heq
  intro ⟨hR1, hR2⟩
  have hchk : forAllSym (fun a1 => forAllSym (fun b1 =>
      forAllSym (fun a2 => forAllSym (fun b2 =>
        forAllNat 18 (fun r =>
          !(col2 a1 b1 (r + 7) == .s1 && col2 a2 b2 (r + 7) == .s2 &&
            forAllNat 7 (fun t => col2 a1 b1 (r + t) == col2 a2 b2 (r + t)))))))) = true := by
    decide
  have h := forAllNat_spec
    (forAllSym_spec (forAllSym_spec (forAllSym_spec (forAllSym_spec hchk
      (seq (i / 18))) (seq (i / 18 + 1))) (seq (j / 18))) (seq (j / 18 + 1)))
    (i % 18) (Nat.mod_lt i (by omega))
  have hc71 : col2 (seq (i / 18)) (seq (i / 18 + 1)) (i % 18 + 7) = .s1 := by
    rw [← seq_twoBlock_add i 7 (by omega)]; exact hR1
  have hc72 : col2 (seq (j / 18)) (seq (j / 18 + 1)) (i % 18 + 7) = .s2 := by
    rw [hsync, ← seq_twoBlock_add j 7 (by omega)]; exact hR2
  have hall : forAllNat 7 (fun t =>
      col2 (seq (i / 18)) (seq (i / 18 + 1)) (i % 18 + t) ==
      col2 (seq (j / 18)) (seq (j / 18 + 1)) (i % 18 + t)) = true := by
    suffices ∀ m ≤ 7, forAllNat m (fun t =>
        col2 (seq (i / 18)) (seq (i / 18 + 1)) (i % 18 + t) ==
        col2 (seq (j / 18)) (seq (j / 18 + 1)) (i % 18 + t)) = true from
      this 7 (Nat.le_refl 7)
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      simp only [forAllNat, Bool.and_eq_true, beq_iff_eq]
      refine ⟨ihm (by omega), ?_⟩
      rw [← seq_twoBlock_add i m (by omega), hsync, ← seq_twoBlock_add j m (by omega)]
      exact heq m (by omega)
  simp [hc71, hc72, hall] at h

/-- Exact factor list specification: duplicate-free list containing precisely the length-n factors of x. -/
def IsFactorList (n : Nat) (L : List (List Sym)) : Prop :=
  L.Nodup ∧ ∀ w, w ∈ L ↔ (IsFactor w ∧ w.length = n)

/-- Any two exact factor lists of length n have the same cardinality. -/
theorem nodup_sublist_length_le {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; simp
  | cons a t ih =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a List.mem_cons_self
    let l2' := l2.erase a
    have hsub' : ∀ x, x ∈ t → x ∈ l2' := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih l2' hnd.2 hsub'
    have hlen_er : l2'.length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : l2.length ≥ 1 := List.length_pos_of_mem ha
      omega
    simp; omega

theorem isFactorList_length_unique {n : Nat} {L1 L2 : List (List Sym)}
    (h1 : IsFactorList n L1) (h2 : IsFactorList n L2) : L1.length = L2.length := by
  have hle1 := nodup_sublist_length_le L1 L2 h1.1 (fun x hx => (h2.2 x).mpr ((h1.2 x).mp hx))
  have hle2 := nodup_sublist_length_le L2 L1 h2.1 (fun x hx => (h1.2 x).mpr ((h2.2 x).mp hx))
  omega

/-- Extract a length-n slice starting at offset s from `phi u ++ [1, 2, 3]`. -/
def liftSlice (s n : Nat) (u : List Sym) : List Sym :=
  ((phi u ++ [Sym.s1, Sym.s2, Sym.s3]).drop s).take n

theorem liftSlice_length {s n : Nat} {u : List Sym} (h : s + n ≤ 18 * u.length + 3) :
    (liftSlice s n u).length = n := by
  unfold liftSlice
  rw [List.length_take, List.length_drop, List.length_append, phi_length]
  simp; omega

theorem liftSlice_occursAt {s n i : Nat} {u : List Sym}
    (hu : OccursAt u i) (h : s + n ≤ 18 * u.length + 3) :
    OccursAt (liftSlice s n u) (18 * i + s) := by
  have h123 := occursAt_phi_123 hu
  rw [occursAt_iff] at h123 ⊢
  intro t ht
  simp only [liftSlice, List.getElem_take, List.getElem_drop]
  have ht_n : t < n := by rw [liftSlice_length h] at ht; exact ht
  have h1 := h123 (s + t) (by rw [List.length_append, phi_length]; simp; omega)
  have heq : 18 * i + s + t = 18 * i + (s + t) := by omega
  rw [heq]; exact h1

/-- Key column uniqueness lemmas for the bijection:
    1. Suffix of length 4 (positions 14..17) uniquely identifies a block.
    2. Prefix of length 4 (positions 0..3) distinguishes `{1,2}` from `3`.
    3. Last letter (position 17) distinguishes `1` from `{2,3}`. -/
theorem col_suffix4_injective {a b : Sym}
    (h14 : col 14 a = col 14 b) (h17 : col 17 a = col 17 b) : a = b := by
  cases a <;> cases b <;> simp [col] at h14 h17 <;> rfl

theorem col_prefix4_eq_imp {a b : Sym} (h3 : col 3 a = col 3 b) :
    a = b ∨ (a = .s1 ∧ b = .s2) ∨ (a = .s2 ∧ b = .s1) := by
  cases a <;> cases b <;> simp [col] at h3 ⊢

theorem col_last_eq_imp {a b : Sym} (h17 : col 17 a = col 17 b) :
    a = b ∨ (a = .s2 ∧ b = .s3) ∨ (a = .s3 ∧ b = .s2) := by
  cases a <;> cases b <;> simp [col] at h17 ⊢

/-- **Core Bijection Injectivity:**
    For k ≥ 8, 0 ≤ r ≤ 18, let n = 18*k - 14 + r, and let m = k (if s + r < 18) or k + 1 (if s + r ≥ 18).
    Then `liftSlice s n` is injective on length-m factors of x! -/
theorem liftSlice_injective {k r s : Nat} (hk : k ≥ 8) (hr : r ≤ 18) (hs : s < 18)
    {u1 u2 : List Sym} {i1 i2 : Nat}
    (hu1 : OccursAt u1 i1) (hu2 : OccursAt u2 i2)
    (hlen1 : u1.length = if s + r < 18 then k else k + 1)
    (hlen2 : u2.length = if s + r < 18 then k else k + 1)
    (heq : liftSlice s (18 * k - 14 + r) u1 = liftSlice s (18 * k - 14 + r) u2) :
    u1 = u2 := by
  let n := 18 * k - 14 + r
  let m := if s + r < 18 then k else k + 1
  have hm_ge8 : m ≥ 8 := by dsimp [m]; split <;> omega
  have hfit1 : s + n ≤ 18 * u1.length + 3 := by rw [hlen1]; dsimp [n]; split <;> omega
  have hfit2 : s + n ≤ 18 * u2.length + 3 := by rw [hlen2]; dsimp [n]; split <;> omega
  have hocc1 := liftSlice_occursAt hu1 hfit1
  have hocc2 := liftSlice_occursAt hu2 hfit2
  dsimp only [n] at hocc1 hocc2
  rw [heq] at hocc1
  -- So seq (18 * i1 + s + t) = seq (18 * i2 + s + t) for all t < n!
  have hmatch : ∀ t < n, seq (18 * i1 + s + t) = seq (18 * i2 + s + t) := by
    intro t ht
    rw [occursAt_iff] at hocc1 hocc2
    have hlen_ls : (liftSlice s (18 * k - 14 + r) u2).length = n := liftSlice_length hfit2
    rw [hocc1 t (by omega), hocc2 t (by omega)]
  -- Every middle block index 1 ≤ j ≤ m - 2 is completely covered in [s, s + n):
  have hmid : ∀ j, 1 ≤ j → j + 1 < m → seq (i1 + j) = seq (i2 + j) := by
    intro j hj1 hjm
    apply col_injective
    intro d hd
    have ht_lt : 18 * j + d - s < n := by dsimp [n, m] at *; split at hjm <;> omega
    have hm := hmatch (18 * j + d - s) ht_lt
    have e1 : 18 * i1 + s + (18 * j + d - s) = 18 * (i1 + j) + d := by omega
    have e2 : 18 * i2 + s + (18 * j + d - s) = 18 * (i2 + j) + d := by omega
    rw [e1, e2, seq_18 _ _ hd, seq_18 _ _ hd] at hm
    exact hm
  -- Check block 0 (seq i1 = seq i2) and block m - 1 (seq (i1 + m - 1) = seq (i2 + m - 1))!
  -- First, note if s ≤ 14, suffix 14..17 of block 0 lies in [s, s + n), directly giving seq i1 = seq i2!
  -- And if s ≥ 15, then s + r < 18 implies r ≤ 2, or s + r ≥ 18 gives m = k + 1; in BOTH cases,
  -- blocks 1 .. m - 1 are ALL full blocks? Wait: check block m - 1!
  -- Let's check exact end offset E = s + n = 18 * (k - 1) + (s + r + 4):
  --   If s + r < 18 (m = k): E = 18 * (m - 1) + (s + r + 4) ≥ 18 * (m - 1) + 4!
  --     So blocks 1 .. m - 2 are full, AND block m - 1 has at least prefix 0..3 (pos 3)!
  --   If s + r ≥ 18 (m = k + 1): E = 18 * (m - 1) + (s + r - 14) ≥ 18 * (m - 1) + 4!
  --     So blocks 1 .. m - 2 are full, AND block m - 1 has at least prefix 0..3 (pos 3)!
  -- AND notice: if s ≥ 15, then s + r ≥ 15!
  --   - If s + r < 18 (so m = k): E = 18 * (m - 1) + (s + r + 4) ≥ 18 * (m - 1) + 19 > 18 * m!
  --     SO BLOCK m - 1 IS ALSO A FULL BLOCK!
  --   - Wait: what if s ≥ 15 AND s + r ≥ 18 (so m = k + 1 ≥ 9)?!
  --     Then blocks 1 .. m - 2 has length m - 2 = k - 1 ≥ 7 FULL BLOCKS!!
  -- OH!! CHECK THAT!!
  -- In EVERY case:
  --   - If s ≤ 14: block 0 is determined by suffix 14..17! Then blocks 0 .. m - 2 has length m - 1 ≥ 7,
  --     so block m - 1 (determined up to {1,2} vs {3} by pos 3) is UNIQUELY determined by `no_right_12_len7`!!
  --   - If s ≥ 15:
  --     * If s + r < 18: blocks 1 .. m - 1 are ALL FULL BLOCKS (length m - 1 ≥ 7)! So block 0
  --       (determined up to {1} vs {2,3} by pos 17) is UNIQUELY determined by `no_left_23_len7`!!
  --     * If s + r ≥ 18: m = k + 1 ≥ 9, so blocks 1 .. m - 2 ALREADY have length m - 2 ≥ 7!!
  --       Hence block 0 is uniquely determined by `no_left_23_len7` (from blocks 1..7),
  --       AND block m - 1 is uniquely determined by `no_right_12_len7` (from blocks 1..m-2)!!
  have hpos3_last : col 3 (seq (i1 + (m - 1))) = col 3 (seq (i2 + (m - 1))) := by
    have ht_lt : 18 * (m - 1) + 3 - s < n := by dsimp [n, m]; split <;> omega
    have hm := hmatch (18 * (m - 1) + 3 - s) ht_lt
    have e1 : 18 * i1 + s + (18 * (m - 1) + 3 - s) = 18 * (i1 + (m - 1)) + 3 := by omega
    have e2 : 18 * i2 + s + (18 * (m - 1) + 3 - s) = 18 * (i2 + (m - 1)) + 3 := by omega
    rw [e1, e2, seq_18 _ 3 (by omega), seq_18 _ 3 (by omega)] at hm
    exact hm
  have hpos17_first : col 17 (seq i1) = col 17 (seq i2) := by
    have ht_lt : 17 - s < n := by dsimp [n]; omega
    have hm := hmatch (17 - s) ht_lt
    have e1 : 18 * i1 + s + (17 - s) = 18 * i1 + 17 := by omega
    have e2 : 18 * i2 + s + (17 - s) = 18 * i2 + 17 := by omega
    rw [e1, e2, seq_18 _ 17 (by omega), seq_18 _ 17 (by omega)] at hm
    exact hm
  have hall_blocks : ∀ j < m, seq (i1 + j) = seq (i2 + j) := by
    by_cases hs14 : s ≤ 14
    · have h0 : seq i1 = seq i2 := by
        apply col_suffix4_injective _ hpos17_first
        have ht_lt : 14 - s < n := by dsimp [n]; omega
        have hm := hmatch (14 - s) ht_lt
        have e1 : 18 * i1 + s + (14 - s) = 18 * i1 + 14 := by omega
        have e2 : 18 * i2 + s + (14 - s) = 18 * i2 + 14 := by omega
        rw [e1, e2, seq_18 _ 14 (by omega), seq_18 _ 14 (by omega)] at hm
        exact hm
      have hlast : seq (i1 + (m - 1)) = seq (i2 + (m - 1)) := by
        have hlen7 : ∀ t < 7, seq (i1 + (m - 8) + t) = seq (i2 + (m - 8) + t) := by
          intro t ht
          have e1 : i1 + (m - 8) + t = i1 + (m - 8 + t) := by omega
          have e2 : i2 + (m - 8) + t = i2 + (m - 8 + t) := by omega
          rw [e1, e2]
          by_cases hzero : m - 8 + t = 0
          · simp [hzero, h0]
          · exact hmid (m - 8 + t) (by omega) (by omega)
        have hnr1 := no_right_12_len7 hlen7
        have hnr2 := no_right_12_len7 (fun t ht => (hlen7 t ht).symm)
        have e1 : i1 + (m - 8) + 7 = i1 + (m - 1) := by omega
        have e2 : i2 + (m - 8) + 7 = i2 + (m - 1) := by omega
        rw [e1, e2] at hnr1 hnr2
        rcases col_prefix4_eq_imp hpos3_last with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact h
        · exact False.elim (hnr1 ⟨ha, hb⟩)
        · exact False.elim (hnr2 ⟨hb, ha⟩)
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; simpa using h0
      · by_cases hjl : j = m - 1
        · subst hjl; exact hlast
        · exact hmid j (by omega) (by omega)
    · -- s ≥ 15!
      have hs15 : s ≥ 15 := by omega
      by_cases hsr : s + r < 18
      · -- Block m - 1 is ALSO completely inside [s, s + n) because s + n ≥ 18 * m + 1!
        have hlast : seq (i1 + (m - 1)) = seq (i2 + (m - 1)) := by
          apply col_injective
          intro d hd
          have ht_lt : 18 * (m - 1) + d - s < n := by dsimp [n, m]; simp [hsr]; omega
          have hm := hmatch (18 * (m - 1) + d - s) ht_lt
          have e1 : 18 * i1 + s + (18 * (m - 1) + d - s) = 18 * (i1 + (m - 1)) + d := by omega
          have e2 : 18 * i2 + s + (18 * (m - 1) + d - s) = 18 * (i2 + (m - 1)) + d := by omega
          rw [e1, e2, seq_18 _ _ hd, seq_18 _ _ hd] at hm
          exact hm
        have h0 : seq i1 = seq i2 := by
          have hlen7 : ∀ t < 7, seq ((i1 + 1) + t) = seq ((i2 + 1) + t) := by
            intro t ht
            have e1 : i1 + 1 + t = i1 + (1 + t) := by omega
            have e2 : i2 + 1 + t = i2 + (1 + t) := by omega
            rw [e1, e2]
            by_cases hjl : 1 + t = m - 1
            · rw [hjl]; exact hlast
            · exact hmid (1 + t) (by omega) (by omega)
          have hnl1 := no_left_23_len7 (i := i1 + 1) (j := i2 + 1) (by omega) (by omega) hlen7
          have hnl2 := no_left_23_len7 (i := i2 + 1) (j := i1 + 1) (by omega) (by omega) (fun t ht => (hlen7 t ht).symm)
          simp only [Nat.add_sub_cancel] at hnl1 hnl2
          rcases col_last_eq_imp hpos17_first with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact h
          · exact False.elim (hnl1 ⟨ha, hb⟩)
          · exact False.elim (hnl2 ⟨hb, ha⟩)
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; simpa using h0
        · by_cases hjl : j = m - 1
          · subst hjl; exact hlast
          · exact hmid j (by omega) (by omega)
      · -- s ≥ 15 and s + r ≥ 18, so m = k + 1 ≥ 9 and blocks 1 .. m - 2 have length ≥ 7!
        have hm_ge9 : m ≥ 9 := by dsimp [m]; simp [hsr]; omega
        have h0 : seq i1 = seq i2 := by
          have hlen7 : ∀ t < 7, seq ((i1 + 1) + t) = seq ((i2 + 1) + t) := by
            intro t ht
            have e1 : i1 + 1 + t = i1 + (1 + t) := by omega
            have e2 : i2 + 1 + t = i2 + (1 + t) := by omega
            rw [e1, e2]; exact hmid (1 + t) (by omega) (by omega)
          have hnl1 := no_left_23_len7 (i := i1 + 1) (j := i2 + 1) (by omega) (by omega) hlen7
          have hnl2 := no_left_23_len7 (i := i2 + 1) (j := i1 + 1) (by omega) (by omega) (fun t ht => (hlen7 t ht).symm)
          simp only [Nat.add_sub_cancel] at hnl1 hnl2
          rcases col_last_eq_imp hpos17_first with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact h
          · exact False.elim (hnl1 ⟨ha, hb⟩)
          · exact False.elim (hnl2 ⟨hb, ha⟩)
        have hlast : seq (i1 + (m - 1)) = seq (i2 + (m - 1)) := by
          have hlen7 : ∀ t < 7, seq (i1 + (m - 8) + t) = seq (i2 + (m - 8) + t) := by
            intro t ht
            have e1 : i1 + (m - 8) + t = i1 + (m - 8 + t) := by omega
            have e2 : i2 + (m - 8) + t = i2 + (m - 8 + t) := by omega
            rw [e1, e2]; exact hmid (m - 8 + t) (by omega) (by omega)
          have hnr1 := no_right_12_len7 hlen7
          have hnr2 := no_right_12_len7 (fun t ht => (hlen7 t ht).symm)
          have e1 : i1 + (m - 8) + 7 = i1 + (m - 1) := by omega
          have e2 : i2 + (m - 8) + 7 = i2 + (m - 1) := by omega
          rw [e1, e2] at hnr1 hnr2
          rcases col_prefix4_eq_imp hpos3_last with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact h
          · exact False.elim (hnr1 ⟨ha, hb⟩)
          · exact False.elim (hnr2 ⟨hb, ha⟩)
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; simpa using h0
        · by_cases hjl : j = m - 1
          · subst hjl; exact hlast
          · exact hmid j (by omega) (by omega)
  -- Reconstruct u1 = u2 from hall_blocks
  apply List.ext_getElem (by omega)
  intro j hj1 hj2
  rw [occursAt_iff] at hu1 hu2
  rw [← hu1 j hj1, ← hu2 j hj2]
  exact hall_blocks j (by omega)

theorem nodup_map_of_inj_on {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun a ha b hb h =>
      hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) h)⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    have heq := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hyx
    subst heq
    exact hnd.1 hy

theorem occursAt_window (i k : Nat) : OccursAt (window i k) i := by
  rw [occursAt_iff]
  intro t ht
  simp [window]

/-- **Theorem 5.1 (Exact Factor Complexity Scaling for ALL k ≥ 8 and 0 ≤ r ≤ 18):**
    Given exact factor lists `Lk` (length k) and `Lk1` (length k + 1), we construct an
    explicit exact factor list `Ln` for `n = 18 * k - 14 + r` of exact cardinality
    `(18 - r) * Lk.length + r * Lk1.length`. In particular, `p(18k - 14) = 18 * p(k)`. -/
theorem exact_complexity_scaling {k r : Nat} (hk : k ≥ 8) (hr : r ≤ 18)
    {Lk Lk1 : List (List Sym)} (hLk : IsFactorList k Lk) (hLk1 : IsFactorList (k + 1) Lk1) :
    ∃ Ln, IsFactorList (18 * k - 14 + r) Ln ∧
      Ln.length = (18 - r) * Lk.length + r * Lk1.length := by
  let n := 18 * k - 14 + r
  let piece (s : Nat) : List (List Sym) :=
    if s + r < 18 then Lk.map (liftSlice s n) else Lk1.map (liftSlice s n)
  let Ln := (List.range 18).flatMap piece
  refine ⟨Ln, ⟨?_, ?_⟩, ?_⟩
  · -- 1. Nodup: pieces for distinct s are disjoint (sync_length_7), and each piece is Nodup (injectivity)
    have hpiece_nodup : ∀ s < 18, (piece s).Nodup := by
      intro s hs
      dsimp [piece]
      split
      · rename_i hsr
        apply nodup_map_of_inj_on hLk.1
        intro u1 hu1 u2 hu2 heq
        obtain ⟨⟨i1, hi1⟩, hl1⟩ := (hLk.2 u1).mp hu1
        obtain ⟨⟨i2, hi2⟩, hl2⟩ := (hLk.2 u2).mp hu2
        exact liftSlice_injective hk hr hs hi1 hi2 (by simp [hsr, hl1]) (by simp [hsr, hl2]) heq
      · rename_i hsr
        apply nodup_map_of_inj_on hLk1.1
        intro u1 hu1 u2 hu2 heq
        obtain ⟨⟨i1, hi1⟩, hl1⟩ := (hLk1.2 u1).mp hu1
        obtain ⟨⟨i2, hi2⟩, hl2⟩ := (hLk1.2 u2).mp hu2
        exact liftSlice_injective hk hr hs hi1 hi2 (by simp [hsr, hl1]) (by simp [hsr, hl2]) heq
    have hpiece_mod : ∀ s < 18, ∀ w ∈ piece s, ∃ i, OccursAt w i ∧ i % 18 = s := by
      intro s hs w hw
      dsimp [piece] at hw
      split at hw
      · rename_i hsr
        rw [List.mem_map] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        obtain ⟨⟨i, hi⟩, hl⟩ := (hLk.2 u).mp hu
        exact ⟨18 * i + s, liftSlice_occursAt hi (by dsimp [n]; rw [hl]; omega), by omega⟩
      · rename_i hsr
        rw [List.mem_map] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        obtain ⟨⟨i, hi⟩, hl⟩ := (hLk1.2 u).mp hu
        exact ⟨18 * i + s, liftSlice_occursAt hi (by dsimp [n]; rw [hl]; omega), by omega⟩
    have hpiece_len : ∀ s < 18, ∀ w ∈ piece s, w.length = n := by
      intro s hs w hw
      dsimp [piece] at hw
      split at hw
      · rename_i hsr
        rw [List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
        obtain ⟨_, hl⟩ := (hLk.2 u).mp hu
        exact liftSlice_length (by dsimp [n]; rw [hl]; omega)
      · rename_i hsr
        rw [List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
        obtain ⟨_, hl⟩ := (hLk1.2 u).mp hu
        exact liftSlice_length (by dsimp [n]; rw [hl]; omega)
    have hflat_nodup : ∀ (ss : List Nat), ss.Nodup → (∀ s ∈ ss, s < 18) →
        (ss.flatMap piece).Nodup := by
      intro ss
      induction ss with
      | nil => intro _ _; simp
      | cons s ss ih =>
        intro hnd hlt
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hpiece_nodup s (hlt s List.mem_cons_self),
          ih hnd.2 (fun s' hs' => hlt s' (List.mem_cons_of_mem s hs')), ?_⟩
        intro x hx y hy hxy
        subst hxy
        rw [List.mem_flatMap] at hy
        obtain ⟨s', hs', hx'⟩ := hy
        obtain ⟨i1, hi1, hm1⟩ := hpiece_mod s (hlt s List.mem_cons_self) x hx
        obtain ⟨i2, hi2, hm2⟩ := hpiece_mod s' (hlt s' (List.mem_cons_of_mem s hs')) x hx'
        have hxlen : x.length = n := hpiece_len s (hlt s List.mem_cons_self) x hx
        have hsync := sync_length_7 (i := i1) (j := i2) fun t ht => by
          rw [occursAt_iff] at hi1 hi2
          rw [hi1 t (by omega), hi2 t (by omega)]
        have hs_eq : s = s' := by omega
        subst hs_eq
        exact hnd.1 hs'
    exact hflat_nodup (List.range 18) List.nodup_range (fun s hs => List.mem_range.mp hs)
  · -- 2. Membership: w ∈ Ln ↔ IsFactor w ∧ w.length = n
    intro w
    constructor
    · intro hw
      rw [List.mem_flatMap] at hw
      obtain ⟨s, hs_mem, hw_p⟩ := hw
      have hs : s < 18 := List.mem_range.mp hs_mem
      dsimp [piece] at hw_p
      split at hw_p
      · rename_i hsr
        rw [List.mem_map] at hw_p; obtain ⟨u, hu, rfl⟩ := hw_p
        obtain ⟨⟨i, hi⟩, hl⟩ := (hLk.2 u).mp hu
        exact ⟨⟨18 * i + s, liftSlice_occursAt hi (by dsimp [n]; rw [hl]; omega)⟩,
          liftSlice_length (by dsimp [n]; rw [hl]; omega)⟩
      · rename_i hsr
        rw [List.mem_map] at hw_p; obtain ⟨u, hu, rfl⟩ := hw_p
        obtain ⟨⟨i, hi⟩, hl⟩ := (hLk1.2 u).mp hu
        exact ⟨⟨18 * i + s, liftSlice_occursAt hi (by dsimp [n]; rw [hl]; omega)⟩,
          liftSlice_length (by dsimp [n]; rw [hl]; omega)⟩
    · intro ⟨⟨i, hi⟩, hlen⟩
      let q := i / 18
      let s := i % 18
      have hs : s < 18 := Nat.mod_lt i (by omega)
      rw [List.mem_flatMap]
      refine ⟨s, List.mem_range.mpr hs, ?_⟩
      dsimp [piece]
      by_cases hsr : s + r < 18
      · simp only [hsr, ↓reduceIte, List.mem_map]
        let u := window q k
        have hu_mem : u ∈ Lk := (hLk.2 u).mpr ⟨⟨q, occursAt_window q k⟩, window_length q k⟩
        refine ⟨u, hu_mem, ?_⟩
        have hocc_ls := liftSlice_occursAt (s := s) (n := n) (i := q) (u := u) (occursAt_window q k)
          (by rw [window_length]; dsimp [n]; omega)
        have heq_i : 18 * q + s = i := Nat.div_add_mod i 18
        rw [heq_i] at hocc_ls
        apply List.ext_getElem (by rw [liftSlice_length (by rw [window_length]; dsimp [n]; omega), hlen])
        intro t ht1 ht2
        rw [occursAt_iff] at hocc_ls hi
        rw [← hocc_ls t ht1, hi t ht2]
      · simp only [hsr, ↓reduceIte, List.mem_map]
        let u := window q (k + 1)
        have hu_mem : u ∈ Lk1 := (hLk1.2 u).mpr ⟨⟨q, occursAt_window q (k + 1)⟩, window_length q (k + 1)⟩
        refine ⟨u, hu_mem, ?_⟩
        have hocc_ls := liftSlice_occursAt (s := s) (n := n) (i := q) (u := u) (occursAt_window q (k + 1))
          (by rw [window_length]; dsimp [n]; omega)
        have heq_i : 18 * q + s = i := Nat.div_add_mod i 18
        rw [heq_i] at hocc_ls
        apply List.ext_getElem (by rw [liftSlice_length (by rw [window_length]; dsimp [n]; omega), hlen])
        intro t ht1 ht2
        rw [occursAt_iff] at hocc_ls hi
        rw [← hocc_ls t ht1, hi t ht2]
  · -- 3. Length = (18 - r) * Lk.length + r * Lk1.length
    have hsum : ∀ m ≤ 18,
        ((List.range m).flatMap piece).length =
        (min m (18 - r)) * Lk.length + (m - min m (18 - r)) * Lk1.length := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        dsimp [piece]
        by_cases hmr : m + r < 18
        · simp only [hmr, ↓reduceIte, List.length_map]
          have h1 : min (m + 1) (18 - r) = m + 1 := by omega
          have h2 : min m (18 - r) = m := by omega
          rw [h1, h2]; simp [Nat.add_mul]
        · simp only [hmr, ↓reduceIte, List.length_map]
          have h1 : min (m + 1) (18 - r) = 18 - r := by omega
          have h2 : min m (18 - r) = 18 - r := by omega
          rw [h1, h2]
          have hsub : m + 1 - (18 - r) = (m - (18 - r)) + 1 := by omega
          rw [hsub, Nat.add_mul, Nat.one_mul]; omega
    have h18 := hsum 18 (Nat.le_refl 18)
    have hmin : min 18 (18 - r) = 18 - r := by omega
    have hsub : 18 - (18 - r) = r := by omega
    rw [hmin, hsub] at h18
    exact h18

/-- Exact ratio invariance & global slope bounds for any function `p : Nat → Nat` satisfying
    the Theorem 5.1 recurrence: if `34/5 ≤ 17*p(k)/(17k - 14) ≤ 3723/341` on the fundamental
    domain `8 ≤ k ≤ 130`, then the exact same inequalities hold for ALL `n ≥ 8`! -/
theorem complexity_slope_bounds (p : Nat → Nat)
    (hrec : ∀ k ≥ 8, ∀ r ≤ 18, p (18 * k - 14 + r) = (18 - r) * p k + r * p (k + 1))
    (hfund_lo : ∀ k, 8 ≤ k → k ≤ 130 → 34 * (17 * k - 14) ≤ 85 * p k)
    (hfund_hi : ∀ k, 8 ≤ k → k ≤ 130 → 5797 * p k ≤ 3723 * (17 * k - 14)) :
    ∀ n ≥ 8, 34 * (17 * n - 14) ≤ 85 * p n ∧ 5797 * p n ≤ 3723 * (17 * n - 14) := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hle : n ≤ 130
    · exact ⟨hfund_lo n hn hle, hfund_hi n hn hle⟩
    · let k := (n + 14) / 18
      let r := (n + 14) % 18
      have hk_ge8 : k ≥ 8 := by omega
      have hk1_lt : k + 1 < n := by omega
      have hne : n = 18 * k - 14 + r := by omega
      have hr : r ≤ 18 := by omega
      have hpk := ih k (by omega) hk_ge8
      have hpk1 := ih (k + 1) hk1_lt (by omega)
      have hp_eq : p n = (18 - r) * p k + r * p (k + 1) := by
        conv => lhs; rw [hne]
        exact hrec k hk_ge8 r hr
      -- Note: 17 * n - 14 = (18 - r) * (17 * k - 14) + r * (17 * (k + 1) - 14)!
      have hlin : 17 * n - 14 = (18 - r) * (17 * k - 14) + r * (17 * (k + 1) - 14) := by
        -- (18 - r)(17k - 14) + r(17k + 3) = 18(17k - 14) + 17r = 17(18k - 14 + r) - 14!
        have h1 : (18 - r) * (17 * k - 14) + r * (17 * (k + 1) - 14) =
            (18 - r) * (17 * k - 14) + r * ((17 * k - 14) + 17) := by
          congr 2; omega
        rw [h1, Nat.mul_add, ← Nat.add_assoc, ← Nat.add_mul, show 18 - r + r = 18 by omega]
        omega
      rw [hp_eq, hlin]
      constructor
      · rw [Nat.mul_add 34, Nat.mul_add 85]
        have hA : 34 * ((18 - r) * (17 * k - 14)) ≤ 85 * ((18 - r) * p k) := by
          have := Nat.mul_le_mul_left (18 - r) hpk.1
          calc 34 * ((18 - r) * (17 * k - 14))
              = (18 - r) * (34 * (17 * k - 14)) := by rw [← Nat.mul_assoc, Nat.mul_comm 34, Nat.mul_assoc]
            _ ≤ (18 - r) * (85 * p k) := this
            _ = 85 * ((18 - r) * p k) := by rw [← Nat.mul_assoc, Nat.mul_comm (18 - r), Nat.mul_assoc]
        have hB : 34 * (r * (17 * (k + 1) - 14)) ≤ 85 * (r * p (k + 1)) := by
          have := Nat.mul_le_mul_left r hpk1.1
          calc 34 * (r * (17 * (k + 1) - 14))
              = r * (34 * (17 * (k + 1) - 14)) := by rw [← Nat.mul_assoc, Nat.mul_comm 34, Nat.mul_assoc]
            _ ≤ r * (85 * p (k + 1)) := this
            _ = 85 * (r * p (k + 1)) := by rw [← Nat.mul_assoc, Nat.mul_comm r, Nat.mul_assoc]
        exact Nat.add_le_add hA hB
      · rw [Nat.mul_add 5797, Nat.mul_add 3723]
        have hA : 5797 * ((18 - r) * p k) ≤ 3723 * ((18 - r) * (17 * k - 14)) := by
          have := Nat.mul_le_mul_left (18 - r) hpk.2
          calc 5797 * ((18 - r) * p k)
              = (18 - r) * (5797 * p k) := by rw [← Nat.mul_assoc, Nat.mul_comm 5797, Nat.mul_assoc]
            _ ≤ (18 - r) * (3723 * (17 * k - 14)) := this
            _ = 3723 * ((18 - r) * (17 * k - 14)) := by rw [← Nat.mul_assoc, Nat.mul_comm (18 - r), Nat.mul_assoc]
        have hB : 5797 * (r * p (k + 1)) ≤ 3723 * (r * (17 * (k + 1) - 14)) := by
          have := Nat.mul_le_mul_left r hpk1.2
          calc 5797 * (r * p (k + 1))
              = r * (5797 * p (k + 1)) := by rw [← Nat.mul_assoc, Nat.mul_comm 5797, Nat.mul_assoc]
            _ ≤ r * (3723 * (17 * (k + 1) - 14)) := this
            _ = 3723 * (r * (17 * (k + 1) - 14)) := by rw [← Nat.mul_assoc, Nat.mul_comm r, Nat.mul_assoc]
        exact Nat.add_le_add hA hB

/-! ### Exact 2-Factor Counts in Aligned 324-Blocks & Cesàro Limiting Frequencies -/

def count2In (i n : Nat) (a b : Sym) : Nat :=
  ((List.range n).filter (fun t => seq (i + t) == a && seq (i + t + 1) == b)).length

theorem count2In_add (i m n : Nat) (a b : Sym) :
    count2In i (m + n) a b = count2In i m a b + count2In (i + m) n a b := by
  unfold count2In
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
  congr 2
  apply List.filter_congr
  intro t _
  simp [Nat.add_assoc]

theorem count2In_le_len (i n : Nat) (a b : Sym) : count2In i n a b ≤ n := by
  unfold count2In
  calc ((List.range n).filter _).length ≤ (List.range n).length := List.length_filter_le _ _
    _ = n := List.length_range

/-- Letter at offset `t < 19` inside an aligned 18-block `18 * q` is `col2 (seq q) (seq (q + 1)) t`. -/
theorem count2In_aligned_18 (q : Nat) (a b : Sym) :
    count2In (18 * q) 18 a b = trans2Count a b (seq q) (seq (q + 1)) := by
  unfold count2In trans2Count
  congr 1
  apply List.filter_congr
  intro r hr
  have hr18 : r < 18 := List.mem_range.mp hr
  rw [seq_twoBlock q r (by omega), show 18 * q + r + 1 = 18 * q + (r + 1) by omega,
      seq_twoBlock q (r + 1) (by omega)]

theorem count2In_mul18 (q m : Nat) (a b : Sym) :
    count2In (18 * q) (18 * m) a b =
    ((List.range m).map (fun j => trans2Count a b (seq (q + j)) (seq (q + j + 1)))).sum := by
  induction m with
  | zero => simp [count2In]
  | succ m ih =>
    have e1 : 18 * (m + 1) = 18 * m + 18 := by omega
    have e2 : 18 * q + 18 * m = 18 * (q + m) := by omega
    rw [e1, count2In_add, ih, e2, count2In_aligned_18, List.range_succ, List.map_append, List.sum_append]
    simp

/-- **Exact Level-2 Uniformity (`M₂²` is rank-1):**
    Every aligned 324-block `[324*q .. 324*(q+1))` contains *exact* count `12` of every double
    (`11, 22, 33`) and *exact* count `48` of every distinct pair (`12, 13, 21, 23, 31, 32`),
    independent of `q`! -/
theorem count2In_aligned_324 (q : Nat) (a b : Sym) :
    count2In (324 * q) 324 a b = 12 * freq2Weight a b := by
  have hchk : forAllSym (fun x => forAllSym (fun a => forAllSym (fun b =>
      ((List.range 18).map (fun j =>
        trans2Count a b (col j x) (if j + 1 < 18 then col (j + 1) x else .s1))).sum ==
        12 * freq2Weight a b))) = true := by
    decide
  have h := beq_iff_eq.mp (forAllSym_spec (forAllSym_spec (forAllSym_spec hchk (seq q)) a) b)
  have e1 : 324 * q = 18 * (18 * q) := by omega
  have e2 : (324 : Nat) = 18 * 18 := by decide
  rw [e1, e2, count2In_mul18]
  have hmap : (List.range 18).map (fun j => trans2Count a b (seq (18 * q + j)) (seq (18 * q + j + 1))) =
      (List.range 18).map (fun j =>
        trans2Count a b (col j (seq q)) (if j + 1 < 18 then col (j + 1) (seq q) else .s1)) := by
    apply List.map_congr_left
    intro j hj
    have hj18 : j < 18 := List.mem_range.mp hj
    rw [seq_18 q j hj18]
    by_cases h17 : j + 1 < 18
    · simp only [h17, ↓reduceIte]
      rw [show 18 * q + j + 1 = 18 * q + (j + 1) by omega, seq_18 q (j + 1) h17]
    · simp only [h17, ↓reduceIte]
      have hj17 : j = 17 := by omega
      subst hj17
      rw [show 18 * q + 17 + 1 = 18 * (q + 1) by omega, seq_col0]
  rw [hmap]
  exact h

theorem count2In_aligned_324s (m : Nat) (a b : Sym) :
    count2In 0 (324 * m) a b = 12 * freq2Weight a b * m := by
  induction m with
  | zero => simp [count2In]
  | succ m ih =>
    have e : 324 * (m + 1) = 324 * m + 324 := by omega
    rw [e, count2In_add, ih, Nat.zero_add, count2In_aligned_324]
    have : 12 * freq2Weight a b * (m + 1) = 12 * freq2Weight a b * m + 12 * freq2Weight a b :=
      Nat.mul_succ _ _
    omega

/-- **Exact Cesàro Limiting 2-Factor Frequencies with Constant O(1) Discrepancy:**
    For EVERY prefix length `N ≥ 0` and every pair `(a, b)`, `27 * count2In 0 N a b` differs
    from `freq2Weight a b * N` by at most a uniform constant (`< 27 * 324`), proving that the
    empirical frequency `count2In 0 N a b / N` converges to `1/27` (for `a = b`) and `4/27`
    (for `a ≠ b`) at rate `O(1/N)`. -/
theorem prefix_freq2_exact_bound (N : Nat) (a b : Sym) :
    27 * count2In 0 N a b ≤ freq2Weight a b * N + 27 * 324 ∧
    freq2Weight a b * N ≤ 27 * count2In 0 N a b + freq2Weight a b * 324 := by
  let q := N / 324
  let r := N % 324
  have hN : N = 324 * q + r := (Nat.div_add_mod N 324).symm
  have hr : r < 324 := Nat.mod_lt N (by omega)
  have hcnt : count2In 0 N a b = 12 * freq2Weight a b * q + count2In (324 * q) r a b := by
    conv => lhs; rw [hN]
    rw [count2In_add, Nat.zero_add, count2In_aligned_324s]
  have hrem_le : count2In (324 * q) r a b ≤ r := count2In_le_len (324 * q) r a b
  have hw_eq : 27 * (12 * freq2Weight a b * q) = freq2Weight a b * (324 * q) := by
    have h1 : 27 * (12 * freq2Weight a b * q) = (27 * 12) * (freq2Weight a b * q) := by
      rw [Nat.mul_assoc 12, Nat.mul_assoc 27]
    have h2 : freq2Weight a b * (324 * q) = 324 * (freq2Weight a b * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (freq2Weight a b) 324, Nat.mul_assoc]
    rw [h1, h2]
  have hN_mul : freq2Weight a b * N = freq2Weight a b * (324 * q) + freq2Weight a b * r := by
    conv => lhs; rw [hN]
    rw [Nat.mul_add]
  have hr_mul : freq2Weight a b * r ≤ freq2Weight a b * 324 := Nat.mul_le_mul_left _ (by omega)
  rw [hcnt, Nat.mul_add, hw_eq, hN_mul]
  constructor <;> omega

/-! ### End-to-End Exact Factor Complexity for `seq`: `p(1)..p(130)`, Global Slope Bounds, and Tightness -/

def winCol2 (a b : Sym) (r L : Nat) : List Sym :=
  (List.range L).map (fun t => col2 a b (r + t))

def addFactorsAtPair (L : Nat) (acc : List (List Sym)) (pr : Sym × Sym) : List (List Sym) :=
  (List.range 18).foldl (fun acc2 r => insertUnique (winCol2 pr.1 pr.2 r L) acc2) acc

def allSymPairs : List (Sym × Sym) :=
  Sym.all.flatMap (fun a => Sym.all.map (fun b => (a, b)))

def exactFactorsSmall (L : Nat) : List (List Sym) :=
  allSymPairs.foldl (addFactorsAtPair L) []

theorem addFactorsAtPair_nodup (L : Nat) (acc : List (List Sym)) (pr : Sym × Sym) (h : acc.Nodup) :
    (addFactorsAtPair L acc pr).Nodup := by
  unfold addFactorsAtPair
  have haux : ∀ (rs : List Nat) (acc2 : List (List Sym)), acc2.Nodup →
      (rs.foldl (fun acc2 r => insertUnique (winCol2 pr.1 pr.2 r L) acc2) acc2).Nodup := by
    intro rs
    induction rs with
    | nil => intro acc2 h2; exact h2
    | cons r rs ih => intro acc2 h2; exact ih _ (insertUnique_nodup h2)
  exact haux (List.range 18) acc h

theorem exactFactorsSmall_nodup (L : Nat) : (exactFactorsSmall L).Nodup := by
  unfold exactFactorsSmall
  have haux : ∀ (ps : List (Sym × Sym)) (acc : List (List Sym)), acc.Nodup →
      (ps.foldl (addFactorsAtPair L) acc).Nodup := by
    intro ps
    induction ps with
    | nil => intro acc h; exact h
    | cons pr ps ih =>
      intro acc h
      rw [List.foldl_cons]
      exact ih _ (addFactorsAtPair_nodup L acc pr h)
  exact haux allSymPairs [] List.nodup_nil

theorem exactFactorsSmall_spec (L : Nat) (hL1 : 1 ≤ L) (hL18 : L ≤ 18) :
    IsFactorList L (exactFactorsSmall L) := by
  refine ⟨exactFactorsSmall_nodup L, fun w => ⟨?_, ?_⟩⟩
  · -- Soundness: every element of exactFactorsSmall L is a length-L factor of seq
    intro hw
    have hstep : ∀ (pr : Sym × Sym) (acc : List (List Sym)),
        (∀ u ∈ acc, ∃ a b r, r < 18 ∧ u = winCol2 a b r L) →
        ∀ u ∈ addFactorsAtPair L acc pr, ∃ a b r, r < 18 ∧ u = winCol2 a b r L := by
      intro pr acc hacc
      unfold addFactorsAtPair
      have hinner : ∀ (rs : List Nat) (acc2 : List (List Sym)),
          (∀ v ∈ acc2, ∃ a b r, r < 18 ∧ v = winCol2 a b r L) →
          (∀ r ∈ rs, r < 18) →
          ∀ v ∈ rs.foldl (fun acc2 r => insertUnique (winCol2 pr.1 pr.2 r L) acc2) acc2,
          ∃ a b r, r < 18 ∧ v = winCol2 a b r L := by
        intro rs
        induction rs with
        | nil => intro acc2 h2 _ v hv; exact h2 v hv
        | cons r rs ihr =>
          intro acc2 h2 hrs v hv
          rw [List.foldl_cons] at hv
          apply ihr _ _ (fun r' hr' => hrs r' (List.mem_cons_of_mem r hr')) v hv
          intro z hz
          cases insertUnique_subset hz with
          | inl heq => subst heq; exact ⟨pr.1, pr.2, r, hrs r List.mem_cons_self, rfl⟩
          | inr hold => exact h2 z hold
      exact hinner (List.range 18) acc hacc (fun r hr => List.mem_range.mp hr)
    have hfold : ∀ (ps : List (Sym × Sym)) (acc : List (List Sym)),
        (∀ u ∈ acc, ∃ a b r, r < 18 ∧ u = winCol2 a b r L) →
        ∀ u ∈ ps.foldl (addFactorsAtPair L) acc, ∃ a b r, r < 18 ∧ u = winCol2 a b r L := by
      intro ps
      induction ps with
      | nil => intro acc h u hu; exact h u hu
      | cons pr ps ih =>
        intro acc h u hu
        rw [List.foldl_cons] at hu
        exact ih _ (hstep pr acc h) u hu
    obtain ⟨a, b, r, hr, rfl⟩ := hfold allSymPairs [] (fun _ h => by cases h) w hw
    obtain ⟨q, hq1, hq2⟩ := all_pairs_occur a b
    refine ⟨⟨18 * q + r, (occursAt_iff _ _).mpr fun t ht => ?_⟩, by simp [winCol2]⟩
    simp only [winCol2, List.length_map, List.length_range] at ht
    simp only [winCol2, List.getElem_map, List.getElem_range]
    have e : 18 * q + r + t = 18 * q + (r + t) := by omega
    rw [e, seq_twoBlock q (r + t) (by omega), hq1, hq2]
  · -- Completeness: every length-L factor of seq appears in exactFactorsSmall L
    rintro ⟨⟨i, hi⟩, hlen⟩
    have hpres_pair : ∀ (pr : Sym × Sym) (acc : List (List Sym)), w ∈ acc → w ∈ addFactorsAtPair L acc pr := by
      intro pr acc hw
      unfold addFactorsAtPair
      have haux : ∀ (rs : List Nat) (acc2 : List (List Sym)), w ∈ acc2 →
          w ∈ rs.foldl (fun acc2 r => insertUnique (winCol2 pr.1 pr.2 r L) acc2) acc2 := by
        intro rs
        induction rs with
        | nil => intro acc2 h; exact h
        | cons r rs ih => intro acc2 h; exact ih _ (insertUnique_mem_of_mem h)
      exact haux (List.range 18) acc hw
    have hadd_pair : ∀ (pr : Sym × Sym) (acc : List (List Sym)) (r : Nat), r < 18 →
        w = winCol2 pr.1 pr.2 r L → w ∈ addFactorsAtPair L acc pr := by
      intro pr acc r hr hweq
      unfold addFactorsAtPair
      have haux : ∀ (rs : List Nat) (acc2 : List (List Sym)), r ∈ rs →
          w ∈ rs.foldl (fun acc2 r' => insertUnique (winCol2 pr.1 pr.2 r' L) acc2) acc2 := by
        intro rs
        induction rs with
        | nil => intro acc2 h; cases h
        | cons r0 rs ih =>
          intro acc2 hmem
          rcases List.mem_cons.mp hmem with rfl | htail
          · have h1 : w ∈ insertUnique (winCol2 pr.1 pr.2 r L) acc2 := by
              rw [hweq]; exact insertUnique_mem_self _ _
            have hpres2 : ∀ (rs' : List Nat) (acc3 : List (List Sym)), w ∈ acc3 →
                w ∈ rs'.foldl (fun acc3 r' => insertUnique (winCol2 pr.1 pr.2 r' L) acc3) acc3 := by
              intro rs'
              induction rs' with
              | nil => intro a3 h3; exact h3
              | cons _ rs'' ih'' => intro a3 h3; exact ih'' _ (insertUnique_mem_of_mem h3)
            exact hpres2 rs _ h1
          · exact ih _ htail
      exact haux (List.range 18) acc (List.mem_range.mpr hr)
    have houter : ∀ (ps : List (Sym × Sym)) (acc : List (List Sym)) (pr : Sym × Sym) (r : Nat),
        pr ∈ ps → r < 18 → w = winCol2 pr.1 pr.2 r L → w ∈ ps.foldl (addFactorsAtPair L) acc := by
      intro ps
      induction ps with
      | nil => intro _ _ _ h; cases h
      | cons p0 ps ih =>
        intro acc pr r hmem hr hweq
        rw [List.foldl_cons]
        rcases List.mem_cons.mp hmem with rfl | htail
        · have h1 := hadd_pair pr acc r hr hweq
          have hpres_o : ∀ (ps' : List (Sym × Sym)) (acc' : List (List Sym)), w ∈ acc' →
              w ∈ ps'.foldl (addFactorsAtPair L) acc' := by
            intro ps'
            induction ps' with
            | nil => intro a' h'; exact h'
            | cons p' ps'' ih'' =>
              intro a' h'
              rw [List.foldl_cons]
              exact ih'' _ (hpres_pair p' a' h')
          exact hpres_o ps _ h1
        · exact ih _ pr r htail hr hweq
    let a := seq (i / 18)
    let b := seq (i / 18 + 1)
    let r := i % 18
    have hweq : w = winCol2 a b r L := by
      apply List.ext_getElem (by simp [winCol2, hlen])
      intro t ht1 ht2
      simp only [winCol2, List.getElem_map, List.getElem_range]
      rw [occursAt_iff] at hi
      rw [← hi t ht1, seq_twoBlock_add i t (by omega)]
    have hpr_mem : (a, b) ∈ allSymPairs := by
      unfold allSymPairs
      rw [List.mem_flatMap]
      exact ⟨a, Sym.mem_all a, List.mem_map.mpr ⟨b, Sym.mem_all b, rfl⟩⟩
    exact houter allSymPairs [] (a, b) r hpr_mem (Nat.mod_lt i (by omega)) hweq

/-- Quotient maps capturing block boundary indistinguishability for slices of length `n ≥ 7`:
    - `merge23`: suffix `15..17` identifies `B` and `C` (both end in `312`) against `A` (`321`).
    - `merge12`: prefix `0..5` identifies `A` and `B` (both start `123231`) against `C` (`123321`). -/
def merge23 : Sym → Sym
  | .s1 => .s1
  | _   => .s2

def merge12 : Sym → Sym
  | .s3 => .s3
  | _   => .s1

def parentLen (s n : Nat) : Nat :=
  let endPos := s + n
  let qEnd := endPos / 18
  let e := endPos % 18
  if qEnd = 0 ∨ (qEnd = 1 ∧ e ≤ 3) then 1
  else if e ≤ 3 then qEnd else qEnd + 1

def leftTag (s n : Nat) : Bool :=
  let endPos := s + n
  let qEnd := endPos / 18
  let e := endPos % 18
  !(qEnd = 0 ∨ (qEnd = 1 ∧ e ≤ 3)) && decide (s ≥ 15)

def rightTag (s n : Nat) : Bool :=
  let endPos := s + n
  let qEnd := endPos / 18
  let e := endPos % 18
  !(qEnd = 0 ∨ (qEnd = 1 ∧ e ≤ 3)) && decide (4 ≤ e ∧ e ≤ 6)

def tagWord (lt rt : Bool) (u : List Sym) : List Sym :=
  (List.range u.length).map fun j =>
    let c := u.getD j .s1
    if u.length ≤ 1 then c
    else if j = 0 then (if lt then merge23 c else c)
    else if j + 1 = u.length then (if rt then merge12 c else c)
    else c

theorem tagWord_length (lt rt : Bool) (u : List Sym) : (tagWord lt rt u).length = u.length := by
  simp [tagWord]

theorem col_suffix3_iff (a b : Sym) (s : Nat) (hs1 : 15 ≤ s) (hs2 : s < 18) :
    (∀ r, s ≤ r → r < 18 → col r a = col r b) ↔ merge23 a = merge23 b := by
  constructor
  · intro h
    have h17 := h 17 (by omega) (by omega)
    cases a <;> cases b <;> simp [col, merge23] at h17 ⊢
  · intro hm r hr1 hr2
    have hr_cases : r = 15 ∨ r = 16 ∨ r = 17 := by omega
    rcases hr_cases with rfl | rfl | rfl <;> cases a <;> cases b <;> simp [col, merge23] at hm ⊢

theorem col_prefix46_iff (a b : Sym) (e : Nat) (he1 : 4 ≤ e) (he2 : e ≤ 6) :
    (∀ r < e, col r a = col r b) ↔ merge12 a = merge12 b := by
  constructor
  · intro h
    have h3 := h 3 (by omega)
    cases a <;> cases b <;> simp [col, merge12] at h3 ⊢
  · intro hm r hr
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> cases a <;> cases b <;> simp [col, merge12] at hm ⊢

theorem col_prefix7_inj (a b : Sym) (e : Nat) (he1 : 7 ≤ e) (he2 : e ≤ 18)
    (h : ∀ r < e, col r a = col r b) : a = b := by
  have h3 := h 3 (by omega)
  have h6 := h 6 (by omega)
  cases a <;> cases b <;> simp [col] at h3 h6 <;> rfl

theorem col_internal7_inj (a b : Sym) (s n : Nat) (hn : n ≥ 7) (hsn : s + n ≤ 18)
    (h : ∀ t < n, col (s + t) a = col (s + t) b) : a = b := by
  by_cases hab : a = b
  · exact hab
  · exfalso
    have hchk : forAllSym (fun a => forAllSym (fun b =>
        (a == b) ||
        forAllNat 12 (fun s => !forAllNat 7 (fun t => col (s + t) a == col (s + t) b)))) = true := by
      decide
    have h1 := forAllSym_spec (forAllSym_spec hchk a) b
    have hne : (a == b) = false := beq_false_of_ne hab
    simp only [hne, Bool.false_or] at h1
    have h2 := forAllNat_spec h1 s (by omega)
    have hall : forAllNat 7 (fun t => col (s + t) a == col (s + t) b) = true := by
      suffices ∀ m ≤ 7, forAllNat m (fun t => col (s + t) a == col (s + t) b) = true from
        this 7 (Nat.le_refl 7)
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [forAllNat, Bool.and_eq_true, beq_iff_eq]
        exact ⟨ih (by omega), h m (by omega)⟩
    simp [hall] at h2

theorem phi_123_getElem (u : List Sym) (k : Nat) (hk : k < 18 * u.length + 3) :
    (phi u ++ [Sym.s1, Sym.s2, Sym.s3])[k]'(by rw [List.length_append, phi_length]; simp; exact hk) =
    if hlt : k < 18 * u.length then col (k % 18) (u[k / 18]'(by omega))
    else ([Sym.s1, Sym.s2, Sym.s3])[k - 18 * u.length]'(by simp; omega) := by
  by_cases hlt : k < 18 * u.length
  · simp only [hlt, ↓reduceDIte]
    have hlen : (phi u).length = 18 * u.length := phi_length u
    rw [List.getElem_append_left (by omega), phi_getElem u k (by omega)]
  · simp only [hlt, ↓reduceDIte]
    have hlen : (phi u).length = 18 * u.length := phi_length u
    rw [List.getElem_append_right (by omega)]
    simp [hlen]

/-- **Exact Quotient Bijection Lemma:**
    For EVERY `n ≥ 7`, `s < 18`, and any two parent words `u1, u2` of length `m = parentLen s n`,
    their lifted length-`n` slices coincide **iff** their boundary-tagged words coincide! -/
theorem liftSlice_eq_iff_tagWord_eq {s n : Nat} (hs : s < 18) (hn : n ≥ 7)
    {u1 u2 : List Sym} (h1 : u1.length = parentLen s n) (h2 : u2.length = parentLen s n) :
    liftSlice s n u1 = liftSlice s n u2 ↔
    tagWord (leftTag s n) (rightTag s n) u1 = tagWord (leftTag s n) (rightTag s n) u2 := by
  let endPos := s + n
  let qEnd := endPos / 18
  let e := endPos % 18
  have hend_eq : endPos = 18 * qEnd + e := (Nat.div_add_mod endPos 18).symm
  have he_lt : e < 18 := Nat.mod_lt endPos (by omega)
  have hfit1 : s + n ≤ 18 * u1.length + 3 := by
    rw [h1]; unfold parentLen; dsimp only; split <;> (try split) <;> omega
  have hfit2 : s + n ≤ 18 * u2.length + 3 := by
    rw [h2]; unfold parentLen; dsimp only; split <;> (try split) <;> omega
  have hls_iff : liftSlice s n u1 = liftSlice s n u2 ↔
      ∀ (t : Nat) (ht : t < n),
        (if hlt : s + t < 18 * u1.length then col ((s + t) % 18) (u1[(s + t) / 18]'(by omega))
         else ([Sym.s1, Sym.s2, Sym.s3])[s + t - 18 * u1.length]'(by simp; omega)) =
        (if hlt : s + t < 18 * u2.length then col ((s + t) % 18) (u2[(s + t) / 18]'(by omega))
         else ([Sym.s1, Sym.s2, Sym.s3])[s + t - 18 * u2.length]'(by simp; omega)) := by
    constructor
    · intro heq t ht
      have hget := congrArg (fun l => l[t]?) heq
      rw [List.getElem?_eq_getElem (by rw [liftSlice_length hfit1]; exact ht),
          List.getElem?_eq_getElem (by rw [liftSlice_length hfit2]; exact ht)] at hget
      have hv := Option.some.inj hget
      simp only [liftSlice, List.getElem_take, List.getElem_drop] at hv
      rwa [phi_123_getElem u1 (s + t) (by omega), phi_123_getElem u2 (s + t) (by omega)] at hv
    · intro hall
      apply List.ext_getElem (by rw [liftSlice_length hfit1, liftSlice_length hfit2])
      intro t ht1 ht2
      have ht : t < n := by rw [liftSlice_length hfit1] at ht1; exact ht1
      simp only [liftSlice, List.getElem_take, List.getElem_drop]
      rw [phi_123_getElem u1 (s + t) (by omega), phi_123_getElem u2 (s + t) (by omega)]
      exact hall t ht
  rw [hls_iff]
  by_cases hsingle : qEnd = 0 ∨ (qEnd = 1 ∧ e ≤ 3)
  · have hp_one : parentLen s n = 1 := by
      unfold parentLen; change (if qEnd = 0 ∨ (qEnd = 1 ∧ e ≤ 3) then 1 else _) = 1; simp [hsingle]
    have hm1 : u1.length = 1 := h1.trans hp_one
    have hm2 : u2.length = 1 := h2.trans hp_one
    have htag_iff : tagWord (leftTag s n) (rightTag s n) u1 = tagWord (leftTag s n) (rightTag s n) u2 ↔
        u1[0]'(by omega) = u2[0]'(by omega) := by
      constructor
      · intro heq
        have hget := congrArg (fun l => l[0]?) heq
        simp only [tagWord, hm1, hm2, List.getElem?_map, List.getElem?_range,
          show (0 : Nat) < 1 by omega, ↓reduceIte, Option.map_some, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 0 < u1.length),
          List.getElem?_eq_getElem (by omega : 0 < u2.length), Option.getD_some, Nat.le_refl] at hget
        exact Option.some.inj hget
      · intro h0
        apply List.ext_getElem (by simp [tagWord, hm1, hm2])
        intro j hj1 _
        have hj0 : j = 0 := by simp [tagWord, hm1] at hj1; omega
        subst hj0
        simp [tagWord, hm1, hm2, List.getD_eq_getElem?_getD, h0]
    rw [htag_iff]
    constructor
    · intro hall
      rcases hsingle with hq0 | ⟨hq1, he3⟩
      · apply col_internal7_inj (u1[0]'(by omega)) (u2[0]'(by omega)) s n hn (by omega)
        intro t ht
        have h := hall t ht
        have hlt : s + t < 18 := by omega
        have hd : (s + t) / 18 = 0 := Nat.div_eq_of_lt hlt
        have hm : (s + t) % 18 = s + t := Nat.mod_eq_of_lt hlt
        simp only [hm1, hm2, Nat.mul_one, hlt, ↓reduceDIte, hd, hm] at h
        exact h
      · have hs14 : s ≤ 14 := by omega
        apply col_suffix4_injective
        · have h := hall (14 - s) (by omega)
          have h14 : s + (14 - s) = 14 := by omega
          simp only [hm1, hm2, Nat.mul_one, h14, show (14 : Nat) < 18 by omega, ↓reduceDIte] at h
          exact h
        · have h := hall (17 - s) (by omega)
          have h17 : s + (17 - s) = 17 := by omega
          simp only [hm1, hm2, Nat.mul_one, h17, show (17 : Nat) < 18 by omega, ↓reduceDIte] at h
          exact h
    · intro h0 t ht
      by_cases hlt : s + t < 18
      · have hd : (s + t) / 18 = 0 := Nat.div_eq_of_lt hlt
        simp only [hm1, hm2, Nat.mul_one, hlt, ↓reduceDIte, hd, h0]
      · simp only [hm1, hm2, Nat.mul_one, hlt, ↓reduceDIte]
  · -- Multi-block case: m = parentLen s n ≥ 2
    let m := parentLen s n
    have hm_ge2 : m ≥ 2 := by dsimp [m, parentLen]; split <;> (try split) <;> omega
    have hm1 : u1.length = m := h1
    have hm2 : u2.length = m := h2
    have hlt_eq : leftTag s n = decide (s ≥ 15) := by
      unfold leftTag; change (!(decide (qEnd = 0 ∨ (qEnd = 1 ∧ e ≤ 3))) && decide (s ≥ 15)) = _; simp [hsingle]
    have hrt_eq : rightTag s n = decide (4 ≤ e ∧ e ≤ 6) := by
      unfold rightTag; change (!(decide (qEnd = 0 ∨ (qEnd = 1 ∧ e ≤ 3))) && decide (4 ≤ e ∧ e ≤ 6)) = _; simp [hsingle]
    have htag_iff : tagWord (leftTag s n) (rightTag s n) u1 = tagWord (leftTag s n) (rightTag s n) u2 ↔
        (if s ≥ 15 then merge23 (u1[0]'(by omega)) = merge23 (u2[0]'(by omega))
         else u1[0]'(by omega) = u2[0]'(by omega)) ∧
        (∀ (j : Nat), 1 ≤ j → (hjm : j + 1 < m) → u1[j]'(by rw [hm1]; omega) = u2[j]'(by rw [hm2]; omega)) ∧
        (if 4 ≤ e ∧ e ≤ 6 then merge12 (u1[m - 1]'(by omega)) = merge12 (u2[m - 1]'(by omega))
         else u1[m - 1]'(by omega) = u2[m - 1]'(by omega)) := by
      rw [hlt_eq, hrt_eq]
      have hget_tag : ∀ (u : List Sym) (hu : u.length = m) (j : Nat) (hj : j < m),
          (tagWord (decide (s ≥ 15)) (decide (4 ≤ e ∧ e ≤ 6)) u)[j]'(by rw [tagWord_length, hu]; exact hj) =
          if j = 0 then (if s ≥ 15 then merge23 (u[0]'(by omega)) else u[0]'(by omega))
          else if j + 1 = m then (if 4 ≤ e ∧ e ≤ 6 then merge12 (u[m - 1]'(by omega)) else u[m - 1]'(by omega))
          else u[j]'(by omega) := by
        intro u hu j hj
        simp only [tagWord, List.getElem_map, List.getElem_range, hu,
          show ¬(m ≤ 1) by omega, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : j < u.length), Option.getD_some]
        split
        · rename_i hj0; subst hj0; by_cases h15 : s ≥ 15 <;> simp [h15]
        · split
          · rename_i hjm; have hjeq : j = m - 1 := by omega
            subst hjeq; by_cases h46 : 4 ≤ e ∧ e ≤ 6 <;> simp [h46]
          · rfl
      constructor
      · intro heq
        have hat : ∀ j (hj : j < m),
            (tagWord (decide (s ≥ 15)) (decide (4 ≤ e ∧ e ≤ 6)) u1)[j]'(by rw [tagWord_length, hm1]; exact hj) =
            (tagWord (decide (s ≥ 15)) (decide (4 ≤ e ∧ e ≤ 6)) u2)[j]'(by rw [tagWord_length, hm2]; exact hj) := by
          intro j hj
          have hget := congrArg (fun l => l[j]?) heq
          rw [List.getElem?_eq_getElem (by rw [tagWord_length, hm1]; exact hj),
              List.getElem?_eq_getElem (by rw [tagWord_length, hm2]; exact hj)] at hget
          exact Option.some.inj hget
        refine ⟨?_, ?_, ?_⟩
        · have h0 := hat 0 (by omega)
          rw [hget_tag u1 hm1 0 (by omega), hget_tag u2 hm2 0 (by omega)] at h0
          simp only [↓reduceIte] at h0
          by_cases h15 : s ≥ 15 <;> simp [h15] at h0 ⊢ <;> exact h0
        · intro j hj1 hjm
          have hj := hat j (by omega)
          rw [hget_tag u1 hm1 j (by omega), hget_tag u2 hm2 j (by omega)] at hj
          simp only [show j ≠ 0 by omega, show j + 1 ≠ m by omega, ↓reduceIte] at hj
          exact hj
        · have hl := hat (m - 1) (by omega)
          rw [hget_tag u1 hm1 (m - 1) (by omega), hget_tag u2 hm2 (m - 1) (by omega)] at hl
          simp only [show m - 1 ≠ 0 by omega, show m - 1 + 1 = m by omega, ↓reduceIte] at hl
          by_cases h46 : 4 ≤ e ∧ e ≤ 6 <;> simp [h46] at hl ⊢ <;> exact hl
      · rintro ⟨h0, hmid, hl⟩
        apply List.ext_getElem (by rw [tagWord_length, tagWord_length, hm1, hm2])
        intro j hj1 _
        have hj : j < m := by rw [tagWord_length, hm1] at hj1; exact hj1
        rw [hget_tag u1 hm1 j hj, hget_tag u2 hm2 j hj]
        by_cases hj0 : j = 0
        · simp only [hj0, ↓reduceIte]; by_cases h15 : s ≥ 15 <;> simp [h15] at h0 ⊢ <;> exact h0
        · by_cases hjm : j + 1 = m
          · simp only [hj0, hjm, ↓reduceIte]; by_cases h46 : 4 ≤ e ∧ e ≤ 6 <;> simp [h46] at hl ⊢ <;> exact hl
          · simp only [hj0, hjm, ↓reduceIte]; exact hmid j (by omega) (by omega)
    rw [htag_iff]
    have h18_le_end : 18 ≤ s + n := by omega
    have hm_end : (e ≤ 3 ∧ m = qEnd) ∨ (4 ≤ e ∧ m = qEnd + 1) := by
      have hm_def : m = if e ≤ 3 then qEnd else qEnd + 1 := by
        change (if qEnd = 0 ∨ (qEnd = 1 ∧ e ≤ 3) then 1 else if e ≤ 3 then qEnd else qEnd + 1) = _
        simp [hsingle]
      by_cases he3 : e ≤ 3
      · left; exact ⟨he3, by simp [hm_def, he3]⟩
      · right; exact ⟨by omega, by simp [hm_def, he3]⟩
    constructor
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · -- Block 0
        by_cases h15 : s ≥ 15
        · simp only [h15, ↓reduceIte]
          rw [← col_suffix3_iff _ _ s h15 hs]
          intro r hr1 hr2
          have h := hall (r - s) (by omega)
          have hst : s + (r - s) = r := by omega
          have hlt : r < 18 * m := by omega
          have hd : r / 18 = 0 := Nat.div_eq_of_lt hr2
          have hmod : r % 18 = r := Nat.mod_eq_of_lt hr2
          simp only [hm1, hm2, hst, hlt, ↓reduceDIte, hd, hmod] at h
          exact h
        · simp only [h15, ↓reduceIte]
          apply col_suffix4_injective
          · have h := hall (14 - s) (by omega)
            have h14 : s + (14 - s) = 14 := by omega
            have hlt : 14 < 18 * m := by omega
            simp only [hm1, hm2, h14, hlt, ↓reduceDIte] at h
            exact h
          · have h := hall (17 - s) (by omega)
            have h17 : s + (17 - s) = 17 := by omega
            have hlt : 17 < 18 * m := by omega
            simp only [hm1, hm2, h17, hlt, ↓reduceDIte] at h
            exact h
      · -- Middle blocks 1 ≤ j ≤ m - 2
        intro j hj1 hjm
        apply col_injective
        intro d hd
        have h := hall (18 * j + d - s) (by rcases hm_end with ⟨_, hmq⟩ | ⟨_, hmq⟩ <;> omega)
        have hst : s + (18 * j + d - s) = 18 * j + d := by omega
        have hlt : 18 * j + d < 18 * m := by omega
        have hdiv : (18 * j + d) / 18 = j := by omega
        have hmod : (18 * j + d) % 18 = d := by omega
        simp only [hm1, hm2, hst, hlt, ↓reduceDIte, hdiv, hmod] at h
        exact h
      · -- Last block m - 1
        by_cases h46 : 4 ≤ e ∧ e ≤ 6
        · simp only [h46]
          have hmq : m = qEnd + 1 := by
            rcases hm_end with ⟨he3, _⟩ | ⟨_, hmq⟩
            · omega
            · exact hmq
          rw [← col_prefix46_iff _ _ e h46.1 h46.2]
          intro r hr
          have h := hall (18 * (m - 1) + r - s) (by omega)
          have hst : s + (18 * (m - 1) + r - s) = 18 * (m - 1) + r := by omega
          have hlt : 18 * (m - 1) + r < 18 * m := by omega
          have hdiv : (18 * (m - 1) + r) / 18 = m - 1 := by omega
          have hmod : (18 * (m - 1) + r) % 18 = r := by omega
          simp only [hm1, hm2, hst, hlt, ↓reduceDIte, hdiv, hmod] at h
          exact h
        · simp only [h46, ↓reduceIte]
          rcases hm_end with ⟨he3, hmq⟩ | ⟨he4, hmq⟩
          · apply col_injective
            intro d hd
            have h := hall (18 * (m - 1) + d - s) (by omega)
            have hst : s + (18 * (m - 1) + d - s) = 18 * (m - 1) + d := by omega
            have hlt : 18 * (m - 1) + d < 18 * m := by omega
            have hdiv : (18 * (m - 1) + d) / 18 = m - 1 := by omega
            have hmod : (18 * (m - 1) + d) % 18 = d := by omega
            simp only [hm1, hm2, hst, hlt, ↓reduceDIte, hdiv, hmod] at h
            exact h
          · apply col_prefix7_inj _ _ e (by omega) (by omega)
            intro r hr
            have h := hall (18 * (m - 1) + r - s) (by omega)
            have hst : s + (18 * (m - 1) + r - s) = 18 * (m - 1) + r := by omega
            have hlt : 18 * (m - 1) + r < 18 * m := by omega
            have hdiv : (18 * (m - 1) + r) / 18 = m - 1 := by omega
            have hmod : (18 * (m - 1) + r) % 18 = r := by omega
            simp only [hm1, hm2, hst, hlt, ↓reduceDIte, hdiv, hmod] at h
            exact h
    · rintro ⟨h0, hmid, hl⟩ t ht
      by_cases hlt : s + t < 18 * m
      · simp only [hm1, hm2, hlt, ↓reduceDIte]
        have hq_lt : (s + t) / 18 < m := by omega
        have hr_lt : (s + t) % 18 < 18 := Nat.mod_lt _ (by omega)
        by_cases hq0 : (s + t) / 18 = 0
        · simp only [hq0]
          by_cases h15 : s ≥ 15
          · simp only [h15, ↓reduceIte] at h0
            exact (col_suffix3_iff _ _ s h15 hs).mpr h0 ((s + t) % 18) (by omega) hr_lt
          · simp only [h15, ↓reduceIte] at h0; rw [h0]
        · by_cases hql : (s + t) / 18 + 1 = m
          · have hqe : (s + t) / 18 = m - 1 := by omega
            simp only [hqe]
            by_cases h46 : 4 ≤ e ∧ e ≤ 6
            · simp only [h46] at hl
              have hmq : m = qEnd + 1 := by
                rcases hm_end with ⟨he3, _⟩ | ⟨_, hmq⟩
                · omega
                · exact hmq
              exact (col_prefix46_iff _ _ e h46.1 h46.2).mpr hl ((s + t) % 18) (by omega)
            · simp only [h46, ↓reduceIte] at hl; rw [hl]
          · rw [hmid ((s + t) / 18) (by omega) (by omega)]
      · simp only [hm1, hm2, hlt, ↓reduceDIte]

def dedupMap (f : List Sym → List Sym) (ls : List (List Sym)) : List (List Sym) :=
  ls.foldl (fun acc u => insertUnique (f u) acc) []

theorem dedupMap_nodup (f : List Sym → List Sym) (ls : List (List Sym)) :
    (dedupMap f ls).Nodup := by
  unfold dedupMap
  have haux : ∀ (xs acc : List (List Sym)), acc.Nodup →
      (xs.foldl (fun acc u => insertUnique (f u) acc) acc).Nodup := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons x xs ih => intro acc h; exact ih _ (insertUnique_nodup h)
  exact haux ls [] List.nodup_nil

theorem dedupMap_mem (f : List Sym → List Sym) (ls : List (List Sym)) (y : List Sym) :
    y ∈ dedupMap f ls ↔ ∃ u ∈ ls, f u = y := by
  unfold dedupMap
  have haux : ∀ (xs acc : List (List Sym)),
      y ∈ xs.foldl (fun acc u => insertUnique (f u) acc) acc ↔ y ∈ acc ∨ ∃ u ∈ xs, f u = y := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons, ih]
      constructor
      · rintro (hins | ⟨u, hu, rfl⟩)
        · cases insertUnique_subset hins with
          | inl heq => exact Or.inr ⟨x, List.mem_cons_self, heq.symm⟩
          | inr hold => exact Or.inl hold
        · exact Or.inr ⟨u, List.mem_cons_of_mem x hu, rfl⟩
      · rintro (hacc | ⟨u, hu, rfl⟩)
        · exact Or.inl (insertUnique_mem_of_mem hacc)
        · rcases List.mem_cons.mp hu with rfl | htail
          · exact Or.inl (insertUnique_mem_self _ _)
          · exact Or.inr ⟨u, htail, rfl⟩
  rw [haux ls []]; simp

/-- If two maps `f` and `g` have the exact same equivalence kernel on `ls`,
    then `dedupMap f ls` and `dedupMap g ls` have the exact same cardinality! -/
theorem dedupMap_length_eq {f g : List Sym → List Sym} {ls : List (List Sym)}
    (hker : ∀ u1 ∈ ls, ∀ u2 ∈ ls, f u1 = f u2 ↔ g u1 = g u2) :
    (dedupMap f ls).length = (dedupMap g ls).length := by
  have haux : ∀ (xs accF accG : List (List Sym)),
      (∀ x ∈ xs, x ∈ ls) →
      (∀ u ∈ ls, (f u ∈ accF ↔ g u ∈ accG)) →
      accF.length = accG.length →
      (xs.foldl (fun acc u => insertUnique (f u) acc) accF).length =
      (xs.foldl (fun acc u => insertUnique (g u) acc) accG).length := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ hlen; exact hlen
    | cons x xs ih =>
      intro accF accG hsub hmem hlen
      have hx_ls : x ∈ ls := hsub x List.mem_cons_self
      have hxs_ls : ∀ y ∈ xs, y ∈ ls := fun y hy => hsub y (List.mem_cons_of_mem x hy)
      have heq_in : (f x ∈ accF) ↔ (g x ∈ accG) := hmem x hx_ls
      apply ih _ _ hxs_ls
      · intro u hu
        constructor
        · intro hfu
          cases insertUnique_subset hfu with
          | inl heq =>
            have hgu : g u = g x := (hker u hu x hx_ls).mp heq
            rw [hgu]; exact insertUnique_mem_self _ _
          | inr hold => exact insertUnique_mem_of_mem ((hmem u hu).mp hold)
        · intro hgu
          cases insertUnique_subset hgu with
          | inl heq =>
            have hfu : f u = f x := (hker u hu x hx_ls).mpr heq
            rw [hfu]; exact insertUnique_mem_self _ _
          | inr hold => exact insertUnique_mem_of_mem ((hmem u hu).mpr hold)
      · unfold insertUnique
        by_cases hf : f x ∈ accF
        · have hg : g x ∈ accG := heq_in.mp hf
          simp [hf, hg, hlen]
        · have hg : g x ∉ accG := fun h => hf (heq_in.mpr h)
          simp [hf, hg, hlen]
  exact haux ls [] [] (fun _ h => h) (fun _ _ => by simp) rfl

/-- Fast kernel-verified deduplication via base-3 Nat encoding (injective on equal-length words). -/
def symTo3 : Sym → Nat | .s1 => 0 | .s2 => 1 | .s3 => 2

def encodeWord : List Sym → Nat
  | [] => 0
  | c :: cs => symTo3 c + 3 * encodeWord cs

theorem encodeWord_inj {u v : List Sym} (hlen : u.length = v.length) (h : encodeWord u = encodeWord v) :
    u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => simp at hlen
  | cons a us ih =>
    cases v with
    | nil => simp at hlen
    | cons b vs =>
      simp only [encodeWord] at h
      have ha : symTo3 a < 3 := by cases a <;> decide
      have hb : symTo3 b < 3 := by cases b <;> decide
      have hab : symTo3 a = symTo3 b := by omega
      have htail : encodeWord us = encodeWord vs := by omega
      have heq_ab : a = b := by cases a <;> cases b <;> simp [symTo3] at hab <;> rfl
      rw [heq_ab, ih (by simp at hlen; exact hlen) htail]

def insertUniqueNat (x : Nat) (acc : List Nat) : List Nat :=
  if x ∈ acc then acc else x :: acc

def dedupMapNat (f : List Sym → Nat) (ls : List (List Sym)) : List Nat :=
  ls.foldl (fun acc u => insertUniqueNat (f u) acc) []

theorem dedupMap_length_eq_nat {f : List Sym → List Sym} {g : List Sym → Nat} {ls : List (List Sym)}
    (hker : ∀ u1 ∈ ls, ∀ u2 ∈ ls, f u1 = f u2 ↔ g u1 = g u2) :
    (dedupMap f ls).length = (dedupMapNat g ls).length := by
  have haux : ∀ (xs : List (List Sym)) (accF : List (List Sym)) (accG : List Nat),
      (∀ x ∈ xs, x ∈ ls) →
      (∀ u ∈ ls, (f u ∈ accF ↔ g u ∈ accG)) →
      accF.length = accG.length →
      (xs.foldl (fun acc u => insertUnique (f u) acc) accF).length =
      (xs.foldl (fun acc u => insertUniqueNat (g u) acc) accG).length := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ hlen; exact hlen
    | cons x xs ih =>
      intro accF accG hsub hmem hlen
      have hx_ls : x ∈ ls := hsub x List.mem_cons_self
      have hxs_ls : ∀ y ∈ xs, y ∈ ls := fun y hy => hsub y (List.mem_cons_of_mem x hy)
      have heq_in : (f x ∈ accF) ↔ (g x ∈ accG) := hmem x hx_ls
      have hsubNat : ∀ {a b : Nat} {l : List Nat}, a ∈ insertUniqueNat b l → a = b ∨ a ∈ l := by
        intro a b l h; unfold insertUniqueNat at h; split at h
        · exact Or.inr h
        · exact List.mem_cons.mp h
      have hmemSelfNat : ∀ (b : Nat) (l : List Nat), b ∈ insertUniqueNat b l := by
        intro b l; unfold insertUniqueNat; split
        · assumption
        · exact List.mem_cons_self
      have hmemOldNat : ∀ {a b : Nat} {l : List Nat}, a ∈ l → a ∈ insertUniqueNat b l := by
        intro a b l h; unfold insertUniqueNat; split
        · exact h
        · exact List.mem_cons_of_mem b h
      apply ih _ _ hxs_ls
      · intro u hu
        constructor
        · intro hfu
          cases insertUnique_subset hfu with
          | inl heq =>
            have hgu : g u = g x := (hker u hu x hx_ls).mp heq
            rw [hgu]; exact hmemSelfNat _ _
          | inr hold => exact hmemOldNat ((hmem u hu).mp hold)
        · intro hgu
          cases hsubNat hgu with
          | inl heq =>
            have hfu : f u = f x := (hker u hu x hx_ls).mpr heq
            rw [hfu]; exact insertUnique_mem_self _ _
          | inr hold => exact insertUnique_mem_of_mem ((hmem u hu).mpr hold)
      · unfold insertUnique insertUniqueNat
        by_cases hf : f x ∈ accF
        · have hg : g x ∈ accG := heq_in.mp hf
          simp [hf, hg, hlen]
        · have hg : g x ∉ accG := fun h => hf (heq_in.mpr h)
          simp [hf, hg, hlen]
  exact haux ls [] [] (fun _ h => h) (fun _ _ => by simp) rfl

/-- Raw list of all 162 length-`m` windows from all 9 two-blocks (no slow dedup on lists!). -/
def rawWin2 (m : Nat) : List (List Sym) :=
  allSymPairs.flatMap (fun pr => (List.range 18).map (fun r => winCol2 pr.1 pr.2 r m))

theorem exactFactorsSmall_mem_iff_rawWin2 (m : Nat) (w : List Sym) :
    w ∈ exactFactorsSmall m ↔ w ∈ rawWin2 m := by
  have h1 : ∀ (ps : List (Sym × Sym)) (acc : List (List Sym)),
      w ∈ ps.foldl (addFactorsAtPair m) acc ↔
      w ∈ acc ∨ w ∈ ps.flatMap (fun pr => (List.range 18).map (fun r => winCol2 pr.1 pr.2 r m)) := by
    intro ps
    induction ps with
    | nil => intro acc; simp
    | cons pr ps ih =>
      intro acc
      rw [List.foldl_cons, ih, List.flatMap_cons, List.mem_append]
      have hpair : w ∈ addFactorsAtPair m acc pr ↔
          w ∈ acc ∨ w ∈ (List.range 18).map (fun r => winCol2 pr.1 pr.2 r m) := by
        unfold addFactorsAtPair
        have hinner : ∀ (rs : List Nat) (acc2 : List (List Sym)),
            w ∈ rs.foldl (fun acc2 r => insertUnique (winCol2 pr.1 pr.2 r m) acc2) acc2 ↔
            w ∈ acc2 ∨ w ∈ rs.map (fun r => winCol2 pr.1 pr.2 r m) := by
          intro rs
          induction rs with
          | nil => intro acc2; simp
          | cons r rs ihr =>
            intro acc2
            rw [List.foldl_cons, ihr, List.map_cons, List.mem_cons]
            constructor
            · rintro (hins | htail)
              · cases insertUnique_subset hins with
                | inl heq => exact Or.inr (Or.inl heq)
                | inr hold => exact Or.inl hold
              · exact Or.inr (Or.inr htail)
            · rintro (hacc | (rfl | htail))
              · exact Or.inl (insertUnique_mem_of_mem hacc)
              · exact Or.inl (insertUnique_mem_self _ _)
              · exact Or.inr htail
        exact hinner (List.range 18) acc
      rw [hpair, or_assoc]
  unfold exactFactorsSmall rawWin2
  rw [h1 allSymPairs []]; simp

/-- Exact 32-entry table `qCount m lt rt` for `1 ≤ m ≤ 8`. -/
def qCount (m : Nat) (lt rt : Bool) : Nat :=
  (dedupMap (tagWord lt rt) (exactFactorsSmall m)).length

def qCountNat (m : Nat) (lt rt : Bool) : Nat :=
  (dedupMapNat (fun u => encodeWord (tagWord lt rt u)) (rawWin2 m)).length

theorem qCount_eq_qCountNat (m : Nat) (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (lt rt : Bool) :
    qCount m lt rt = qCountNat m lt rt := by
  have hset : ∀ y : List Sym, y ∈ dedupMap (tagWord lt rt) (exactFactorsSmall m) ↔
      y ∈ dedupMap (tagWord lt rt) (rawWin2 m) := by
    intro y
    rw [dedupMap_mem, dedupMap_mem]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, (exactFactorsSmall_mem_iff_rawWin2 m u).mp hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, (exactFactorsSmall_mem_iff_rawWin2 m u).mpr hu, rfl⟩
  have hlen1 : (dedupMap (tagWord lt rt) (exactFactorsSmall m)).length =
      (dedupMap (tagWord lt rt) (rawWin2 m)).length := by
    have hle1 := nodup_sublist_length_le _ _ (dedupMap_nodup _ _) (fun y hy => (hset y).mp hy)
    have hle2 := nodup_sublist_length_le _ _ (dedupMap_nodup _ _) (fun y hy => (hset y).mpr hy)
    omega
  unfold qCount qCountNat
  rw [hlen1]
  exact dedupMap_length_eq_nat (by
    intro u1 hu1 u2 hu2
    have hl1 : u1.length = m := by
      rw [← exactFactorsSmall_mem_iff_rawWin2] at hu1
      exact (((exactFactorsSmall_spec m hm1 (by omega)).2 u1).mp hu1).2
    have hl2 : u2.length = m := by
      rw [← exactFactorsSmall_mem_iff_rawWin2] at hu2
      exact (((exactFactorsSmall_spec m hm1 (by omega)).2 u2).mp hu2).2
    constructor
    · intro h; rw [h]
    · intro h; exact encodeWord_inj (by rw [tagWord_length, tagWord_length, hl1, hl2]) h)

def qCountTable (m : Nat) (lt rt : Bool) : Nat :=
  match m, lt, rt with
  | 1, _, _ => 3
  | 2, false, false => 9  | 2, true, false => 6  | 2, false, true => 6  | 2, true, true => 4
  | 3, false, false => 24 | 3, true, false => 17 | 3, false, true => 17 | 3, true, true => 12
  | 4, false, false => 36 | 4, true, false => 32 | 4, false, true => 32 | 4, true, true => 27
  | 5, false, false => 43 | 5, true, false => 41 | 5, false, true => 41 | 5, true, true => 39
  | 6, false, false => 50 | 6, true, false => 48 | 6, false, true => 48 | 6, true, true => 46
  | 7, false, false => 57 | 7, true, false => 55 | 7, false, true => 55 | 7, true, true => 53
  | 8, false, false => 62 | 8, true, false => 62 | 8, false, true => 62 | 8, true, true => 61
  | _, _, _ => 0

/-- Structurally recursive fast Nat-encoded window tagger (reduces directly in kernel `decide`). -/
def tagEncWin2Go (m : Nat) (lt rt : Bool) (a b : Sym) (r : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, t =>
    let c := col2 a b (r + t)
    let c' :=
      if m ≤ 1 then c
      else if t = 0 then (if lt then merge23 c else c)
      else if t + 1 = m then (if rt then merge12 c else c)
      else c
    symTo3 c' + 3 * tagEncWin2Go m lt rt a b r rem (t + 1)

def tagEncWin2 (m : Nat) (lt rt : Bool) (a b : Sym) (r : Nat) : Nat :=
  tagEncWin2Go m lt rt a b r m 0

theorem encodeWord_tagWord_winCol2 (m : Nat) (lt rt : Bool) (a b : Sym) (r : Nat) :
    encodeWord (tagWord lt rt (winCol2 a b r m)) = tagEncWin2 m lt rt a b r := by
  have haux : ∀ (rem k : Nat),
      encodeWord ((List.range rem).map (fun j =>
        let t := k + j
        let c := col2 a b (r + t)
        if m ≤ 1 then c
        else if t = 0 then (if lt then merge23 c else c)
        else if t + 1 = m then (if rt then merge12 c else c)
        else c)) = tagEncWin2Go m lt rt a b r rem k := by
    intro rem
    induction rem with
    | zero => intro k; rfl
    | succ d ih =>
      intro k
      have hrange : List.range (d + 1) = 0 :: (List.range d).map (· + 1) := List.range_succ_eq_map
      rw [hrange, List.map_cons, encodeWord, List.map_map, tagEncWin2Go]
      simp only [Nat.add_zero]
      congr 2
      rw [← ih (k + 1)]
      congr 1
      apply List.map_congr_left
      intro j _
      have e : k + (j + 1) = k + 1 + j := by omega
      simp [e]
  unfold tagEncWin2
  rw [← haux m 0]
  congr 1
  unfold tagWord winCol2
  simp only [List.length_map, List.length_range]
  apply List.map_congr_left
  intro j hj
  have hjm : j < m := List.mem_range.mp hj
  simp [List.getD_eq_getElem?_getD, hjm]

def qCountFast (m : Nat) (lt rt : Bool) : Nat :=
  (allSymPairs.foldl (fun acc pr =>
    (List.range 18).foldl (fun acc2 r =>
      insertUniqueNat (tagEncWin2 m lt rt pr.1 pr.2 r) acc2) acc) []).length

theorem qCountNat_eq_qCountFast (m : Nat) (lt rt : Bool) :
    qCountNat m lt rt = qCountFast m lt rt := by
  have haux : ∀ (ps : List (Sym × Sym)) (acc : List Nat),
      (ps.flatMap (fun pr => (List.range 18).map (fun r => winCol2 pr.1 pr.2 r m))).foldl
        (fun acc u => insertUniqueNat (encodeWord (tagWord lt rt u)) acc) acc =
      ps.foldl (fun acc pr => (List.range 18).foldl
        (fun acc2 r => insertUniqueNat (tagEncWin2 m lt rt pr.1 pr.2 r) acc2) acc) acc := by
    intro ps
    induction ps with
    | nil => intro acc; rfl
    | cons pr ps ih =>
      intro acc
      rw [List.flatMap_cons, List.foldl_append, List.foldl_cons, ← ih]
      have hinner :
          ((List.range 18).map (fun r => winCol2 pr.1 pr.2 r m)).foldl
            (fun acc u => insertUniqueNat (encodeWord (tagWord lt rt u)) acc) acc =
          (List.range 18).foldl
            (fun acc2 r => insertUniqueNat (tagEncWin2 m lt rt pr.1 pr.2 r) acc2) acc := by
        rw [List.foldl_map]
        have hfn : (fun acc2 r => insertUniqueNat (encodeWord (tagWord lt rt (winCol2 pr.1 pr.2 r m))) acc2) =
            (fun acc2 r => insertUniqueNat (tagEncWin2 m lt rt pr.1 pr.2 r) acc2) := by
          funext acc2 r; rw [encodeWord_tagWord_winCol2]
        rw [hfn]
      rw [hinner]
  unfold qCountNat qCountFast dedupMapNat rawWin2
  exact congrArg List.length (haux allSymPairs [])

section QCountChecks
set_option maxRecDepth 4000
private theorem qcf_1 : qCountFast 1 false false = 3 ∧ qCountFast 1 true false = 3 ∧ qCountFast 1 false true = 3 ∧ qCountFast 1 true true = 3 := by decide
private theorem qcf_2 : qCountFast 2 false false = 9 ∧ qCountFast 2 true false = 6 ∧ qCountFast 2 false true = 6 ∧ qCountFast 2 true true = 4 := by decide
private theorem qcf_3 : qCountFast 3 false false = 24 ∧ qCountFast 3 true false = 17 ∧ qCountFast 3 false true = 17 ∧ qCountFast 3 true true = 12 := by decide
private theorem qcf_4 : qCountFast 4 false false = 36 ∧ qCountFast 4 true false = 32 ∧ qCountFast 4 false true = 32 ∧ qCountFast 4 true true = 27 := by decide
private theorem qcf_5 : qCountFast 5 false false = 43 ∧ qCountFast 5 true false = 41 ∧ qCountFast 5 false true = 41 ∧ qCountFast 5 true true = 39 := by decide
private theorem qcf_6 : qCountFast 6 false false = 50 ∧ qCountFast 6 true false = 48 ∧ qCountFast 6 false true = 48 ∧ qCountFast 6 true true = 46 := by decide
private theorem qcf_7 : qCountFast 7 false false = 57 ∧ qCountFast 7 true false = 55 ∧ qCountFast 7 false true = 55 ∧ qCountFast 7 true true = 53 := by decide
private theorem qcf_8 : qCountFast 8 false false = 62 ∧ qCountFast 8 true false = 62 ∧ qCountFast 8 false true = 62 ∧ qCountFast 8 true true = 61 := by decide
end QCountChecks

theorem qCount_eq_table (m : Nat) (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (lt rt : Bool) :
    qCount m lt rt = qCountTable m lt rt := by
  rw [qCount_eq_qCountNat m hm1 hm8 lt rt, qCountNat_eq_qCountFast]
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases lt <;> cases rt
    · exact qcf_1.1
    · exact qcf_1.2.2.1
    · exact qcf_1.2.1
    · exact qcf_1.2.2.2
  · cases lt <;> cases rt
    · exact qcf_2.1
    · exact qcf_2.2.2.1
    · exact qcf_2.2.1
    · exact qcf_2.2.2.2
  · cases lt <;> cases rt
    · exact qcf_3.1
    · exact qcf_3.2.2.1
    · exact qcf_3.2.1
    · exact qcf_3.2.2.2
  · cases lt <;> cases rt
    · exact qcf_4.1
    · exact qcf_4.2.2.1
    · exact qcf_4.2.1
    · exact qcf_4.2.2.2
  · cases lt <;> cases rt
    · exact qcf_5.1
    · exact qcf_5.2.2.1
    · exact qcf_5.2.1
    · exact qcf_5.2.2.2
  · cases lt <;> cases rt
    · exact qcf_6.1
    · exact qcf_6.2.2.1
    · exact qcf_6.2.1
    · exact qcf_6.2.2.2
  · cases lt <;> cases rt
    · exact qcf_7.1
    · exact qcf_7.2.2.1
    · exact qcf_7.2.1
    · exact qcf_7.2.2.2
  · cases lt <;> cases rt
    · exact qcf_8.1
    · exact qcf_8.2.2.1
    · exact qcf_8.2.1
    · exact qcf_8.2.2.2

theorem exactFactorsSmall_length_eq (m : Nat) (hm1 : 1 ≤ m) (hm6 : m ≤ 6) :
    (exactFactorsSmall m).length = qCountTable m false false := by
  have h1 : (exactFactorsSmall m).length = qCount m false false := by
    unfold qCount
    have hid : ∀ u ∈ exactFactorsSmall m, tagWord false false u = u := by
      intro u _
      apply List.ext_getElem (by simp [tagWord])
      intro j hj1 _
      have hj : j < u.length := by simp [tagWord] at hj1; exact hj1
      simp only [tagWord, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj, Option.getD_some, Bool.false_eq_true, ↓reduceIte]
      split <;> (try split) <;> (try split) <;> rfl
    have hset : ∀ y, y ∈ exactFactorsSmall m ↔ y ∈ dedupMap (tagWord false false) (exactFactorsSmall m) := by
      intro y
      rw [dedupMap_mem]
      constructor
      · intro hy; exact ⟨y, hy, hid y hy⟩
      · rintro ⟨u, hu, rfl⟩; rwa [hid u hu]
    have hle1 := nodup_sublist_length_le _ _ (exactFactorsSmall_nodup m) (fun y hy => (hset y).mp hy)
    have hle2 := nodup_sublist_length_le _ _ (dedupMap_nodup _ _) (fun y hy => (hset y).mpr hy)
    omega
  rw [h1, qCount_eq_table m hm1 (by omega) false false]

def pMidFormula (n : Nat) : Nat :=
  ((List.range 18).map (fun s => qCountTable (parentLen s n) (leftTag s n) (rightTag s n))).sum

/-- Exact factor list construction for `7 ≤ n ≤ 130` via 18-synchronized lifting from `exactFactorsSmall`. -/
theorem exact_factor_list_mid (n : Nat) (hn7 : 7 ≤ n) (hn130 : n ≤ 130) :
    ∃ Ln, IsFactorList n Ln ∧ Ln.length = pMidFormula n := by
  let piece (s : Nat) : List (List Sym) :=
    dedupMap (liftSlice s n) (exactFactorsSmall (parentLen s n))
  let Ln := (List.range 18).flatMap piece
  have hpm_bounds : ∀ s < 18, 1 ≤ parentLen s n ∧ parentLen s n ≤ 8 := by
    intro s hs; unfold parentLen; dsimp only; split <;> (try split) <;> omega
  have hfit : ∀ s < 18, s + n ≤ 18 * parentLen s n + 3 := by
    intro s hs; unfold parentLen; dsimp only; split <;> (try split) <;> omega
  have hpiece_mem_info : ∀ s < 18, ∀ w ∈ piece s,
      (∃ i, OccursAt w i ∧ i % 18 = s) ∧ w.length = n := by
    intro s hs w hw
    rw [dedupMap_mem] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    have ⟨hp1, hp8⟩ := hpm_bounds s hs
    obtain ⟨⟨i, hi⟩, hulen⟩ := ((exactFactorsSmall_spec _ hp1 (by omega)).2 u).mp hu
    have hfs : s + n ≤ 18 * u.length + 3 := by rw [hulen]; exact hfit s hs
    exact ⟨⟨18 * i + s, liftSlice_occursAt hi hfs, by omega⟩, liftSlice_length hfs⟩
  refine ⟨Ln, ⟨?_, ?_⟩, ?_⟩
  · -- Nodup
    have hflat : ∀ (ss : List Nat), ss.Nodup → (∀ s ∈ ss, s < 18) → (ss.flatMap piece).Nodup := by
      intro ss
      induction ss with
      | nil => intro _ _; simp
      | cons s ss ih =>
        intro hnd hlt
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨dedupMap_nodup _ _, ih hnd.2 (fun s' hs' => hlt s' (List.mem_cons_of_mem s hs')), ?_⟩
        intro x hx y hy hxy
        subst hxy
        rw [List.mem_flatMap] at hy
        obtain ⟨s', hs', hx'⟩ := hy
        obtain ⟨⟨i1, hi1, hm1⟩, hxlen⟩ := hpiece_mem_info s (hlt s List.mem_cons_self) x hx
        obtain ⟨⟨i2, hi2, hm2⟩, _⟩ := hpiece_mem_info s' (hlt s' (List.mem_cons_of_mem s hs')) x hx'
        have hsync := sync_length_7 (i := i1) (j := i2) fun t ht => by
          rw [occursAt_iff] at hi1 hi2
          rw [hi1 t (by omega), hi2 t (by omega)]
        have hs_eq : s = s' := by omega
        subst hs_eq
        exact hnd.1 hs'
    exact hflat (List.range 18) List.nodup_range (fun s hs => List.mem_range.mp hs)
  · -- Membership
    intro w
    constructor
    · intro hw
      rw [List.mem_flatMap] at hw
      obtain ⟨s, hs_mem, hw_p⟩ := hw
      obtain ⟨⟨i, hi, _⟩, hlen⟩ := hpiece_mem_info s (List.mem_range.mp hs_mem) w hw_p
      exact ⟨⟨i, hi⟩, hlen⟩
    · intro ⟨⟨i, hi⟩, hlen⟩
      let q := i / 18
      let s := i % 18
      have hs : s < 18 := Nat.mod_lt i (by omega)
      have ⟨hp1, hp8⟩ := hpm_bounds s hs
      rw [List.mem_flatMap]
      refine ⟨s, List.mem_range.mpr hs, ?_⟩
      rw [dedupMap_mem]
      let u := window q (parentLen s n)
      have hu_mem : u ∈ exactFactorsSmall (parentLen s n) :=
        ((exactFactorsSmall_spec _ hp1 (by omega)).2 u).mpr ⟨⟨q, occursAt_window q _⟩, window_length q _⟩
      refine ⟨u, hu_mem, ?_⟩
      have hfs : s + n ≤ 18 * u.length + 3 := by rw [window_length]; exact hfit s hs
      have hocc := liftSlice_occursAt (occursAt_window q (parentLen s n)) hfs
      rw [Nat.div_add_mod i 18] at hocc
      apply List.ext_getElem (by rw [liftSlice_length hfs, hlen])
      intro t ht1 ht2
      rw [occursAt_iff] at hocc hi
      rw [← hocc t ht1, hi t ht2]
  · -- Length = pMidFormula n
    rw [List.length_flatMap]
    unfold pMidFormula
    refine congrArg List.sum (List.map_congr_left fun s hs_mem => ?_)
    have hs : s < 18 := List.mem_range.mp hs_mem
    have ⟨hp1, hp8⟩ := hpm_bounds s hs
    have hlen_eq : (piece s).length = qCount (parentLen s n) (leftTag s n) (rightTag s n) := by
      unfold qCount
      exact dedupMap_length_eq (by
        intro u1 hu1 u2 hu2
        have hl1 := (((exactFactorsSmall_spec _ hp1 (by omega)).2 u1).mp hu1).2
        have hl2 := (((exactFactorsSmall_spec _ hp1 (by omega)).2 u2).mp hu2).2
        exact liftSlice_eq_iff_tagWord_eq hs hn7 hl1 hl2)
    rw [hlen_eq, qCount_eq_table _ hp1 hp8]

/-- Structurally computable base complexity for `0 ≤ n ≤ 130` (reduces instantly in kernel `decide`). -/
def complexityBase (n : Nat) : Nat :=
  if n = 0 then 1
  else if n < 7 then qCountTable n false false
  else pMidFormula n

/-- **Canonical Exact Factor Complexity Function `complexity n` for `seq` (all `n ≥ 1`):**
    Computable in closed form from the 32-entry table on `[1, 130]` and Theorem 5.1 scaling above 130. -/
def complexity (n : Nat) : Nat :=
  if n ≤ 130 then complexityBase n
  else
    let k := (n + 14) / 18
    let r := (n + 14) % 18
    (18 - r) * complexity k + r * complexity (k + 1)
termination_by n
decreasing_by
  · omega
  · omega

theorem complexity_eq_base {n : Nat} (hn : n ≤ 130) : complexity n = complexityBase n := by
  unfold complexity; simp [hn]

/-- **End-to-End Exactness of `complexity`:**
    For EVERY `n ≥ 1`, there exists a duplicate-free list of all length-`n` factors of `seq`
    of exact cardinality `complexity n` (and any exact factor list has length `complexity n`). -/
theorem complexity_exact (n : Nat) (hn : n ≥ 1) :
    ∃ Ln, IsFactorList n Ln ∧ Ln.length = complexity n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt7 : n < 7
    · refine ⟨exactFactorsSmall n, exactFactorsSmall_spec n hn (by omega), ?_⟩
      rw [complexity_eq_base (by omega), exactFactorsSmall_length_eq n hn (by omega)]
      unfold complexityBase; simp [show n ≠ 0 by omega, hlt7]
    · by_cases hle130 : n ≤ 130
      · obtain ⟨Ln, hL, hlen⟩ := exact_factor_list_mid n (by omega) hle130
        refine ⟨Ln, hL, ?_⟩
        rw [hlen, complexity_eq_base hle130]; unfold complexityBase; simp [show n ≠ 0 by omega, hlt7]
      · let k := (n + 14) / 18
        let r := (n + 14) % 18
        have hk8 : k ≥ 8 := by omega
        have hr18 : r ≤ 18 := by omega
        have hn_eq : 18 * k - 14 + r = n := by omega
        obtain ⟨Lk, hLk, hLk_len⟩ := ih k (by omega) (by omega)
        obtain ⟨Lk1, hLk1, hLk1_len⟩ := ih (k + 1) (by omega) (by omega)
        obtain ⟨Ln, hLn, hLn_len⟩ := exact_complexity_scaling hk8 hr18 hLk hLk1
        rw [hn_eq] at hLn
        refine ⟨Ln, hLn, ?_⟩
        rw [hLn_len, hLk_len, hLk1_len]
        conv => rhs; unfold complexity
        simp [hle130, k, r]

theorem complexity_unique {n : Nat} {Ln : List (List Sym)} (hn : n ≥ 1) (hL : IsFactorList n Ln) :
    Ln.length = complexity n := by
  obtain ⟨L', hL', hlen'⟩ := complexity_exact n hn
  rw [isFactorList_length_unique hL hL', hlen']

/-- Exact scaling identity for the true complexity function `complexity` of `seq`, all `k ≥ 8`, `r ≤ 18`. -/
theorem complexity_scaling_eq (k r : Nat) (hk : k ≥ 8) (hr : r ≤ 18) :
    complexity (18 * k - 14 + r) = (18 - r) * complexity k + r * complexity (k + 1) := by
  obtain ⟨Lk, hLk, hLk_len⟩ := complexity_exact k (by omega)
  obtain ⟨Lk1, hLk1, hLk1_len⟩ := complexity_exact (k + 1) (by omega)
  obtain ⟨Ln, hLn, hLn_len⟩ := exact_complexity_scaling hk hr hLk hLk1
  rw [← complexity_unique (by omega) hLn, hLn_len, hLk_len, hLk1_len]

/-- Exact verification of the first 30 factor complexity values `p(1)..p(30)` of `seq` (§5.1). -/
theorem complexity_first_30 :
    (List.range 30).map (fun i => complexity (i + 1)) =
    [3, 9, 24, 36, 43, 50, 57, 62, 67, 72, 78, 84, 90, 96, 102,
     108, 114, 120, 126, 132, 138, 144, 153, 162, 171, 184, 197, 210, 225, 240] := by
  have hmap : (List.range 30).map (fun i => complexity (i + 1)) =
      (List.range 30).map (fun i => complexityBase (i + 1)) :=
    List.map_congr_left (fun i hi => complexity_eq_base (by have := List.mem_range.mp hi; omega))
  rw [hmap]; decide

theorem complexity_at_22 : complexity 22 = 144 := by rw [complexity_eq_base (by omega)]; decide
theorem complexity_at_61 : complexity 61 = 657 := by rw [complexity_eq_base (by omega)]; decide
theorem complexity_at_130 : complexity 130 = 1116 := by rw [complexity_eq_base (by omega)]; decide

/-- **Theorem 5.1(3) (End-to-End Global Slope Bounds for `seq`, ZERO Undischarged Hypotheses):**
    For EVERY `n ≥ 8`, the true factor complexity `complexity n` of `seq` satisfies
    `34/5 ≤ 17 * complexity n / (17 * n - 14) ≤ 3723/341`. -/
theorem complexity_seq_slope_bounds (n : Nat) (hn : n ≥ 8) :
    34 * (17 * n - 14) ≤ 85 * complexity n ∧
    5797 * complexity n ≤ 3723 * (17 * n - 14) := by
  have hlo_b : forAllNat 123 (fun i =>
      let k := i + 8
      decide (34 * (17 * k - 14) ≤ 85 * complexityBase k)) = true := by decide
  have hhi_b : forAllNat 123 (fun i =>
      let k := i + 8
      decide (5797 * complexityBase k ≤ 3723 * (17 * k - 14))) = true := by decide
  exact complexity_slope_bounds complexity
    (fun k hk r hr => complexity_scaling_eq k r hk hr)
    (fun k hk1 hk2 => by
      have h := of_decide_eq_true (forAllNat_spec hlo_b (k - 8) (by omega))
      rw [complexity_eq_base hk2]
      simpa [show k - 8 + 8 = k by omega] using h)
    (fun k hk1 hk2 => by
      have h := of_decide_eq_true (forAllNat_spec hhi_b (k - 8) (by omega))
      rw [complexity_eq_base hk2]
      simpa [show k - 8 + 8 = k by omega] using h)
    n hn

/-- Simplified global slope bounds (cancelling the common factor of 17):
    for every `n ≥ 8`, `34 * n ≤ 5 * p(n) + 28` and `341 * p(n) + 3066 ≤ 3723 * n`. -/
theorem complexity_seq_slope_bounds_simplified (n : Nat) (hn : n ≥ 8) :
    34 * n ≤ 5 * complexity n + 28 ∧
    341 * complexity n + 3066 ≤ 3723 * n := by
  have ⟨hlo, hhi⟩ := complexity_seq_slope_bounds n hn
  omega

def scaleOrbit (k0 : Nat) : Nat → Nat
  | 0 => k0
  | j + 1 => 18 * scaleOrbit k0 j - 14

theorem scaleOrbit_ge (k0 : Nat) (hk0 : k0 ≥ 8) (j : Nat) : scaleOrbit k0 j ≥ k0 + j := by
  induction j with
  | zero => simp [scaleOrbit]
  | succ j ih => simp only [scaleOrbit]; omega

theorem complexity_scaleOrbit (k0 : Nat) (hk0 : k0 ≥ 8) (j : Nat) :
    complexity (scaleOrbit k0 j) = 18 ^ j * complexity k0 ∧
    17 * scaleOrbit k0 j - 14 = 18 ^ j * (17 * k0 - 14) := by
  induction j with
  | zero => simp [scaleOrbit]
  | succ j ih =>
    have hge : scaleOrbit k0 j ≥ 8 := by have := scaleOrbit_ge k0 hk0 j; omega
    have hstep := complexity_scaling_eq (scaleOrbit k0 j) 0 hge (by omega)
    simp only [Nat.add_zero, Nat.sub_zero, Nat.zero_mul] at hstep
    constructor
    · simp only [scaleOrbit]
      rw [hstep, ih.1, Nat.pow_succ, Nat.mul_comm (18 ^ j) 18, Nat.mul_assoc]
    · simp only [scaleOrbit]
      have h1 : 17 * (18 * scaleOrbit k0 j - 14) - 14 = 18 * (17 * scaleOrbit k0 j - 14) := by omega
      rw [h1, ih.2, Nat.pow_succ, Nat.mul_comm (18 ^ j) 18, Nat.mul_assoc]

/-- **Tightness of `liminf p(n)/n = 34/5`:**
    Along the orbit `n_j = scaleOrbit 22 j` (arbitrarily large), `complexity (n_j) / n_j → 34/5`:
    for every rational `a / b > 34 / 5` and every `N`, there exists `n ≥ N` with `b * p(n) < a * n`. -/
theorem complexity_liminf_tight (a b N : Nat) (_hb : b > 0) (hgt : 34 * b < 5 * a) :
    ∃ n ≥ N, b * complexity n < a * n := by
  let j := N + 1
  let n := scaleOrbit 22 j
  have hn_ge : n ≥ N := by have := scaleOrbit_ge 22 (by omega) j; omega
  have ⟨hp, hden⟩ := complexity_scaleOrbit 22 (by omega) j
  rw [complexity_at_22] at hp
  have hexact : 5 * complexity n + 28 = 34 * n := by
    have hn_pos : n ≥ 22 := by have := scaleOrbit_ge 22 (by omega) j; omega
    have h17n : 17 * n = 18 ^ j * 360 + 14 := by omega
    have hmul : 17 * (5 * complexity n + 28) = 17 * (34 * n) := by
      rw [hp]
      have hL : 17 * (5 * (18 ^ j * 144) + 28) = (17 * 5 * 144) * 18 ^ j + 17 * 28 := by
        rw [Nat.mul_add]; congr 1
        rw [← Nat.mul_assoc, Nat.mul_comm (18 ^ j) 144, ← Nat.mul_assoc]
      have hR : 17 * (34 * n) = 34 * (17 * n) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 17 34, Nat.mul_assoc]
      rw [hL, hR, h17n, Nat.mul_add]
      have hR1 : 34 * (18 ^ j * 360) = (34 * 360) * 18 ^ j := by
        rw [Nat.mul_comm (18 ^ j) 360, ← Nat.mul_assoc]
      rw [hR1]
    omega
  refine ⟨n, hn_ge, ?_⟩
  have h1 : 5 * (b * complexity n) = b * (5 * complexity n) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 5 b, Nat.mul_assoc]
  have h2 : 5 * (a * n) = (5 * a) * n := (Nat.mul_assoc 5 a n).symm
  have h3 : (34 * b + 1) * n ≤ (5 * a) * n := Nat.mul_le_mul_right n (by omega)
  have h4 : b * (5 * complexity n) ≤ b * (34 * n) := Nat.mul_le_mul_left b (by omega)
  have h5 : b * (34 * n) = (34 * b) * n := by rw [← Nat.mul_assoc, Nat.mul_comm b 34]
  rw [Nat.add_mul, Nat.one_mul] at h3
  have hn_pos : n ≥ 1 := by have := scaleOrbit_ge 22 (by omega) j; omega
  omega

/-- **Tightness of `limsup p(n)/n = 3723/341`:**
    Along the orbit `n_j = scaleOrbit 61 j` (arbitrarily large), `complexity (n_j) / n_j → 3723/341`:
    for every rational `a / b < 3723 / 341` and every `N`, there exists `n ≥ N` with `a * n < b * p(n)`. -/
theorem complexity_limsup_tight (a b N : Nat) (_hb : b > 0) (hlt : 341 * a < 3723 * b) :
    ∃ n ≥ N, a * n < b * complexity n := by
  let j := N + 5797 * b + 1
  let n := scaleOrbit 61 j
  have hn_ge : n ≥ N := by have := scaleOrbit_ge 61 (by omega) j; omega
  have ⟨hp, hden⟩ := complexity_scaleOrbit 61 (by omega) j
  rw [complexity_at_61] at hp
  have hexact : 341 * complexity n + 3066 = 3723 * n := by
    have hn_pos : n ≥ 61 := by have := scaleOrbit_ge 61 (by omega) j; omega
    have h17n : 17 * n = 18 ^ j * 1023 + 14 := by omega
    have hmul : 17 * (341 * complexity n + 3066) = 17 * (3723 * n) := by
      rw [hp]
      have hL : 17 * (341 * (18 ^ j * 657) + 3066) = (17 * 341 * 657) * 18 ^ j + 17 * 3066 := by
        rw [Nat.mul_add]; congr 1
        rw [← Nat.mul_assoc, Nat.mul_comm (18 ^ j) 657, ← Nat.mul_assoc]
      have hR : 17 * (3723 * n) = 3723 * (17 * n) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 17 3723, Nat.mul_assoc]
      rw [hL, hR, h17n, Nat.mul_add]
      have hR1 : 3723 * (18 ^ j * 1023) = (3723 * 1023) * 18 ^ j := by
        rw [Nat.mul_comm (18 ^ j) 1023, ← Nat.mul_assoc]
      rw [hR1]
    omega
  refine ⟨n, hn_ge, ?_⟩
  have hn_big : 3066 * b < n := by
    have hpow : j ≤ 18 ^ j := nat_le_pow18 j
    have h17 : 17 * n - 14 = 18 ^ j * 1023 := hden
    omega
  have h1 : 341 * (a * n) = (341 * a) * n := (Nat.mul_assoc 341 a n).symm
  have h2 : 341 * (b * complexity n) + 3066 * b = (3723 * b) * n := by
    have := congrArg (b * ·) hexact
    rw [Nat.mul_add] at this
    have l1 : b * (341 * complexity n) = 341 * (b * complexity n) := by
      rw [← Nat.mul_assoc, Nat.mul_comm b 341, Nat.mul_assoc]
    have l2 : b * 3066 = 3066 * b := Nat.mul_comm b 3066
    have l3 : b * (3723 * n) = (3723 * b) * n := by
      rw [← Nat.mul_assoc, Nat.mul_comm b 3723]
    rw [l1, l2, l3] at this
    exact this
  have h3 : (341 * a + 1) * n ≤ (3723 * b) * n := Nat.mul_le_mul_right n (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

end DihedralSeq
