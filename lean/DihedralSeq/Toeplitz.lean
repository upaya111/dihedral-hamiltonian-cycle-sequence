/-
  DihedralSeq/Toeplitz.lean
  Formal proofs of Section 6:
  - Theorem 6.1: x is a regular 18-adic Toeplitz sequence:
    (a) Periodicity: for all k, n, q, if n < 18^k then seq (n + 18^(k+1) * q) = seq n.
    (b) Regularity: unfixedCount k ≤ 13^k, so u_k / 18^k → 0 (`toeplitz_regular`).
  - Exact 4-state image-set matrix M₄ counting non-constant residue classes mod 18^k,
    bridged directly to constancy of `q ↦ seq (18^k * q + r)` (`unfixedCount_eq_nonconst_residues`).
  - Exact 3rd-order linear recurrence u_{k+3} = 12 u_{k+2} - u_{k+1} - 170 u_k
    for ALL k ≥ 0, and exact closed form in Q(sqrt(185)) (verified algebraically
    for ALL k ≥ 0 via exact integer coordinates in Z[sqrt(185)]).
  - Exact fiber structure over Z_18: universal fiber upper bound `≤ 3` over EVERY
    coherent 18-adic integer (`fiber_size_le_3`), exact fiber size 2 over z = 0
    (`fiber_zero_exact`), and exact fiber size 3 over z = -10/17 (`fiber_neg_10_17_exact`).
-/
import DihedralSeq.SyncAndSymmetry

namespace DihedralSeq

/-! ### Theorem 6.1: Regular 18-adic Toeplitz Property -/

/-- **Theorem 6.1 (18-adic Toeplitz Periodicity):**
    Whenever `n < 18^k`, position `n` is purely periodic with period `18^(k+1)`. -/
theorem toeplitz_period (k n q : Nat) (hn : n < 18 ^ k) :
    seq (n + 18 ^ (k + 1) * q) = seq n := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    simp only [Nat.zero_add, Nat.pow_one]
    rw [seq_col0, seq_0]
  | succ k ih =>
    have hsplit : n + 18 ^ (k + 2) * q = 18 * (n / 18 + 18 ^ (k + 1) * q) + n % 18 := by
      rw [Nat.pow_succ 18 (k + 1), Nat.mul_comm (18 ^ (k + 1)) 18, Nat.mul_assoc]
      have hdm := Nat.div_add_mod n 18
      omega
    rw [hsplit, seq_18 _ _ (Nat.mod_lt n (by omega))]
    have hdiv_lt : n / 18 < 18 ^ k := by
      have : 18 ^ (k + 1) = 18 ^ k * 18 := Nat.pow_succ 18 k
      omega
    rw [ih (n / 18) hdiv_lt, ← seq_div_mod n]

/-! ### Exact Unfixed Residue Count u_k, Recurrence, and Closed Form in Z[sqrt(185)] -/

inductive ImgSet : Type
  | s123 | s12 | s13 | s23
  deriving DecidableEq, Repr

def imageOf (r : Nat) : ImgSet → Option ImgSet
  | .s123 =>
    let a := col r .s1; let b := col r .s2; let c := col r .s3
    if a != b && b != c && a != c then some .s123
    else if a == b && b == c then none
    else
      let has1 := a == .s1 || b == .s1 || c == .s1
      let has2 := a == .s2 || b == .s2 || c == .s2
      if !has1 then some .s23 else if !has2 then some .s13 else some .s12
  | .s12 =>
    let a := col r .s1; let b := col r .s2
    if a == b then none
    else if (a == .s1 && b == .s2) || (a == .s2 && b == .s1) then some .s12
    else if (a == .s1 && b == .s3) || (a == .s3 && b == .s1) then some .s13
    else some .s23
  | .s13 =>
    let a := col r .s1; let b := col r .s3
    if a == b then none
    else if (a == .s1 && b == .s2) || (a == .s2 && b == .s1) then some .s12
    else if (a == .s1 && b == .s3) || (a == .s3 && b == .s1) then some .s13
    else some .s23
  | .s23 =>
    let a := col r .s2; let b := col r .s3
    if a == b then none
    else if (a == .s1 && b == .s2) || (a == .s2 && b == .s1) then some .s12
    else if (a == .s1 && b == .s3) || (a == .s3 && b == .s1) then some .s13
    else some .s23

def mapImgSet (g : Map3) : Option ImgSet :=
  let a := g.1; let b := g.2.1; let c := g.2.2
  if a != b && b != c && a != c then some .s123
  else if a == b && b == c then none
  else
    let has1 := a == .s1 || b == .s1 || c == .s1
    let has2 := a == .s2 || b == .s2 || c == .s2
    if !has1 then some .s23 else if !has2 then some .s13 else some .s12

theorem mapImgSet_comp (r : Nat) (g : Map3) :
    mapImgSet (compMap (colMap r) g) = (mapImgSet g).bind (imageOf (r % 18)) := by
  have hchk : forAllNat 18 (fun d => forAllMap3 (fun g =>
      mapImgSet (compMap (colMap d) g) == (mapImgSet g).bind (imageOf d))) = true := by decide
  have h := forAllMap3_spec (forAllNat_spec hchk (r % 18) (Nat.mod_lt r (by omega))) g
  have hcm : colMap r = colMap (r % 18) := by simp [colMap, col]
  rw [hcm]
  exact beq_iff_eq.mp h

theorem isConst_iff_mapImgSet_none (k r : Nat) :
    (∀ a b : Sym, applyMap (kerMap k r) a = applyMap (kerMap k r) b) ↔
    mapImgSet (kerMap k r) = none := by
  have hchk : forAllMap3 (fun g =>
      decide (g.1 = g.2.1 ∧ g.2.1 = g.2.2) == (mapImgSet g == none)) = true := by decide
  have h := beq_iff_eq.mp (forAllMap3_spec hchk (kerMap k r))
  constructor
  · intro hall
    have h1 := hall .s1 .s2
    have h2 := hall .s2 .s3
    simp only [applyMap] at h1 h2
    have ht : decide ((kerMap k r).1 = (kerMap k r).2.1 ∧ (kerMap k r).2.1 = (kerMap k r).2.2) = true :=
      decide_eq_true ⟨h1, h2⟩
    rw [ht] at h
    exact beq_iff_eq.mp h.symm
  · intro hnone a b
    have hf : (mapImgSet (kerMap k r) == none) = true := beq_iff_eq.mpr hnone
    rw [hf] at h
    have ⟨h1, h2⟩ := of_decide_eq_true h
    cases a <;> cases b <;> simp [applyMap, h1, h2]

/-- Direct glue to `seq`: residue class `r < 18^k` is constant along `q ↦ seq (18^k * q + r)`
    iff `mapImgSet (kerMap k r) = none`. -/
theorem isConst_seq_iff_mapImgSet_none (k r : Nat) (hr : r < 18 ^ k) :
    (∀ q₁ q₂ : Nat, seq (18 ^ k * q₁ + r) = seq (18 ^ k * q₂ + r)) ↔
    mapImgSet (kerMap k r) = none := by
  rw [← isConst_iff_mapImgSet_none k r]
  constructor
  · intro h a b
    let qa : Nat := match a with | .s1 => 0 | .s2 => 1 | .s3 => 2
    let qb : Nat := match b with | .s1 => 0 | .s2 => 1 | .s3 => 2
    have hqa : seq qa = a := by cases a <;> simp [qa, seq_0, seq_1, seq_2]
    have hqb : seq qb = b := by cases b <;> simp [qb, seq_0, seq_1, seq_2]
    have h1 := seq_kerMap k r qa hr
    have h2 := seq_kerMap k r qb hr
    rw [hqa] at h1; rw [hqb] at h2
    rw [← h1, ← h2]
    exact h qa qb
  · intro h q₁ q₂
    rw [seq_kerMap k r q₁ hr, seq_kerMap k r q₂ hr]
    exact h (seq q₁) (seq q₂)

def unfixedVec : Nat → Nat × Nat × Nat × Nat
  | 0 => (1, 0, 0, 0)
  | k + 1 =>
    let (v0, v1, v2, v3) := unfixedVec k
    (5 * v0,
     3 * v0 + 4 * v1 + 5 * v2 + 2 * v3,
     2 * v0 + 4 * v1 + 1 * v2 + 4 * v3,
     3 * v0 + 2 * v1 + 5 * v2 + 4 * v3)

def m4Entry (dst src : ImgSet) : Nat :=
  ((List.range 18).filter (fun r => imageOf r src == some dst)).length

theorem m4_entries_exact :
    m4Entry .s123 .s123 = 5 ∧ m4Entry .s12 .s123 = 3 ∧ m4Entry .s13 .s123 = 2 ∧ m4Entry .s23 .s123 = 3 ∧
    m4Entry .s123 .s12  = 0 ∧ m4Entry .s12 .s12  = 4 ∧ m4Entry .s13 .s12  = 4 ∧ m4Entry .s23 .s12  = 2 ∧
    m4Entry .s123 .s13  = 0 ∧ m4Entry .s12 .s13  = 5 ∧ m4Entry .s13 .s13  = 1 ∧ m4Entry .s23 .s13  = 5 ∧
    m4Entry .s123 .s23  = 0 ∧ m4Entry .s12 .s23  = 2 ∧ m4Entry .s13 .s23  = 4 ∧ m4Entry .s23 .s23  = 4 := by
  decide

def countResWithImg (k : Nat) (S : ImgSet) : Nat :=
  ((List.range (18 ^ k)).filter (fun r => mapImgSet (kerMap k r) == some S)).length

theorem filter_range_mul18 (M : Nat) (p : Nat → Bool) :
    ((List.range (18 * M)).filter p).length =
    ((List.range M).map (fun q => ((List.range 18).filter (fun d => p (18 * q + d))).length)).sum := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : 18 * (M + 1) = 18 * M + 18 := by omega
    have hrm : List.range (M + 1) = List.range M ++ [M] := List.range_succ
    rw [hsplit, List.range_add, List.filter_append, List.length_append, ih,
        hrm, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    congr 1
    rw [List.filter_map, List.length_map]
    rfl

/-- `unfixedVec k` counts the EXACT number of residues `r < 18^k` for every image set S and ALL k. -/
theorem unfixedVec_exact (k : Nat) :
    let (v0, v1, v2, v3) := unfixedVec k
    countResWithImg k .s123 = v0 ∧
    countResWithImg k .s12  = v1 ∧
    countResWithImg k .s13  = v2 ∧
    countResWithImg k .s23  = v3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨h0, h1, h2, h3⟩
    have hstep : ∀ S : ImgSet,
        countResWithImg (k + 1) S =
          m4Entry S .s123 * countResWithImg k .s123 +
          m4Entry S .s12  * countResWithImg k .s12 +
          m4Entry S .s13  * countResWithImg k .s13 +
          m4Entry S .s23  * countResWithImg k .s23 := by
      intro S
      unfold countResWithImg
      have hpow : 18 ^ (k + 1) = 18 * 18 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, filter_range_mul18]
      have hinner : ∀ q,
          ((List.range 18).filter (fun d => mapImgSet (kerMap (k + 1) (18 * q + d)) == some S)).length =
          match mapImgSet (kerMap k q) with
          | none => 0
          | some src => m4Entry S src := by
        intro q
        have hfn : ∀ d ∈ List.range 18,
            (mapImgSet (kerMap (k + 1) (18 * q + d)) == some S) =
            match mapImgSet (kerMap k q) with
            | none => false
            | some src => (imageOf d src == some S) := by
          intro d hd
          have hd18 : d < 18 := List.mem_range.mp hd
          have hmod : (18 * q + d) % 18 = d := by omega
          have hdiv : (18 * q + d) / 18 = q := by omega
          rw [kerMap, hmod, hdiv, mapImgSet_comp, Nat.mod_eq_of_lt hd18]
          cases mapImgSet (kerMap k q) <;> rfl
        have hfeq : (List.range 18).filter (fun d => mapImgSet (kerMap (k + 1) (18 * q + d)) == some S) =
            (List.range 18).filter (fun d =>
              match mapImgSet (kerMap k q) with
              | none => false
              | some src => (imageOf d src == some S)) := List.filter_congr hfn
        rw [hfeq]
        cases mapImgSet (kerMap k q) with
        | none => simp
        | some src => rfl
      have hsum_list : ∀ (qs : List Nat),
          (qs.map (fun q => match mapImgSet (kerMap k q) with
            | none => 0
            | some src => m4Entry S src)).sum =
          m4Entry S .s123 * (qs.filter (fun q => mapImgSet (kerMap k q) == some .s123)).length +
          m4Entry S .s12  * (qs.filter (fun q => mapImgSet (kerMap k q) == some .s12)).length +
          m4Entry S .s13  * (qs.filter (fun q => mapImgSet (kerMap k q) == some .s13)).length +
          m4Entry S .s23  * (qs.filter (fun q => mapImgSet (kerMap k q) == some .s23)).length := by
        intro qs
        induction qs with
        | nil => simp
        | cons q qs ihq =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ihq]
          cases mapImgSet (kerMap k q) with
          | none => simp
          | some src => cases src <;> simp [Nat.mul_add] <;> omega
      have hmap_eq :
          (List.range (18 ^ k)).map (fun q => ((List.range 18).filter (fun d =>
            mapImgSet (kerMap (k + 1) (18 * q + d)) == some S)).length) =
          (List.range (18 ^ k)).map (fun q => match mapImgSet (kerMap k q) with
            | none => 0
            | some src => m4Entry S src) := List.map_congr_left (fun q _ => hinner q)
      rw [hmap_eq, hsum_list]
    rcases m4_entries_exact with ⟨e00, e10, e20, e30, e01, e11, e21, e31, e02, e12, e22, e32, e03, e13, e23, e33⟩
    unfold unfixedVec
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep .s123, e00, e01, e02, e03, h0, h1, h2, h3]; omega
    · rw [hstep .s12,  e10, e11, e12, e13, h0, h1, h2, h3]
    · rw [hstep .s13,  e20, e21, e22, e23, h0, h1, h2, h3]
    · rw [hstep .s23,  e30, e31, e32, e33, h0, h1, h2, h3]

def unfixedCount (k : Nat) : Nat :=
  let (v0, v1, v2, v3) := unfixedVec k
  v0 + v1 + v2 + v3

/-- `unfixedCount k` equals the EXACT number of residue classes `r < 18^k` that are NOT
    constant along `q ↦ seq (18^k * q + r)` (i.e., `mapImgSet (kerMap k r) ≠ none`). -/
theorem unfixedCount_eq_nonconst_residues (k : Nat) :
    unfixedCount k =
      ((List.range (18 ^ k)).filter (fun r => mapImgSet (kerMap k r) != none)).length := by
  have hpart : ∀ (xs : List Nat),
      (xs.filter (fun r => mapImgSet (kerMap k r) != none)).length =
      (xs.filter (fun r => mapImgSet (kerMap k r) == some .s123)).length +
      (xs.filter (fun r => mapImgSet (kerMap k r) == some .s12)).length +
      (xs.filter (fun r => mapImgSet (kerMap k r) == some .s13)).length +
      (xs.filter (fun r => mapImgSet (kerMap k r) == some .s23)).length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases mapImgSet (kerMap k x) with
      | none => simp [ih]
      | some S => cases S <;> simp [ih] <;> omega
  have hex := unfixedVec_exact k
  rw [hpart (List.range (18 ^ k))]
  unfold countResWithImg at hex
  rcases hv : unfixedVec k with ⟨v0, v1, v2, v3⟩
  rw [hv] at hex
  dsimp only [unfixedCount] at hex ⊢
  rw [hv]
  dsimp only
  omega

/-- Exponential decay upper bound: `unfixedCount k ≤ 13 ^ k` for all `k ≥ 0`
    (since every column sum of `M₄` is at most 13). -/
theorem unfixedCount_le_pow13 (k : Nat) : unfixedCount k ≤ 13 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases hv : unfixedVec k with ⟨v0, v1, v2, v3⟩
    rw [unfixedCount, hv] at ih
    dsimp only at ih
    rw [unfixedCount, unfixedVec, hv]
    dsimp only
    rw [Nat.pow_succ]
    omega

/-- **Theorem 6.1(b) (Toeplitz Regularity):**
    The unfixed residue density `u_k / 18^k → 0` as `k → ∞`: for every positive rational `a / b`,
    there exists `k` with `b * unfixedCount k < a * 18^k`. -/
theorem toeplitz_regular (a b : Nat) (ha : a > 0) :
    ∃ k, b * unfixedCount k < a * 18 ^ k := by
  have hstep3 : ∀ m, 2 ^ m * 13 ^ (3 * m) ≤ 18 ^ (3 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e1 : 3 * (m + 1) = 3 * m + 3 := by omega
      rw [e1, Nat.pow_succ 2 m, Nat.pow_add 13 (3 * m) 3, Nat.pow_add 18 (3 * m) 3]
      have h2197 : 2 * 13 ^ 3 ≤ 18 ^ 3 := by decide
      have h1 : 2 ^ m * 2 * (13 ^ (3 * m) * 13 ^ 3) =
          (2 ^ m * 13 ^ (3 * m)) * (2 * 13 ^ 3) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm 2 (13 ^ (3 * m)) (13 ^ 3), ← Nat.mul_assoc]
      rw [h1]
      exact Nat.mul_le_mul ih h2197
  have h2pow : ∀ m, m < 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.pow_succ]
      omega
  refine ⟨3 * b, ?_⟩
  have h1 : b * unfixedCount (3 * b) ≤ b * 13 ^ (3 * b) :=
    Nat.mul_le_mul_left b (unfixedCount_le_pow13 (3 * b))
  have h2 : b * 13 ^ (3 * b) < 2 ^ b * 13 ^ (3 * b) :=
    Nat.mul_lt_mul_of_pos_right (h2pow b) (Nat.pow_pos (by omega))
  have h3 : 2 ^ b * 13 ^ (3 * b) ≤ 18 ^ (3 * b) := hstep3 b
  have h4 : 18 ^ (3 * b) ≤ a * 18 ^ (3 * b) := Nat.le_mul_of_pos_left _ ha
  omega

/-- Θ-symmetry of unfixed counts: `v1 = v3` (`{1,2}` and `{2,3}` always have equal count). -/
theorem unfixedVec_sym (k : Nat) : (unfixedVec k).2.1 = (unfixedVec k).2.2.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases h : unfixedVec k with ⟨v0, v1, v2, v3⟩
    rw [h] at ih
    dsimp only at ih
    simp only [unfixedVec, h]
    omega

/-- **Exact 3rd-order recurrence** for the Toeplitz unfixed count `u_k` for ALL `k ≥ 0`:
    `u(k + 3) + u(k + 1) + 170 * u(k) = 12 * u(k + 2)`. -/
theorem unfixedCount_recurrence (k : Nat) :
    unfixedCount (k + 3) + unfixedCount (k + 1) + 170 * unfixedCount k =
    12 * unfixedCount (k + 2) := by
  have hsym := unfixedVec_sym k
  rcases h : unfixedVec k with ⟨v0, v1, v2, v3⟩
  rw [h] at hsym
  dsimp only at hsym
  simp only [unfixedCount, unfixedVec, h]
  omega

theorem unfixedCount_first7 :
    [unfixedCount 0, unfixedCount 1, unfixedCount 2, unfixedCount 3,
     unfixedCount 4, unfixedCount 5, unfixedCount 6] =
    [1, 13, 147, 1581, 16615, 172809, 1788323] := by decide

/-- Exact algebraic powers `(7 + sqrt(185))^k = a_k + b_k * sqrt(185)` in `Z[sqrt(185)]`. -/
def powR1Int : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 =>
    let (a, b) := powR1Int k
    (7 * a + 185 * b, a + 7 * b)

/-- **Exact closed form in Q(sqrt(185)) (cleared denominators `370 * 2^k`):**
    `u_k = -1/2 * 5^k + (3/4 + 41/740 * sqrt(185)) * ((7 + sqrt(185))/2)^k + conj` for ALL k ≥ 0. -/
theorem unfixedCount_closed_form_exact (k : Nat) :
    let (a, b) := powR1Int k
    (370 * (2 ^ k) * (unfixedCount k : Int)) =
      555 * a + 7585 * b - 185 * (10 ^ k) := by
  let lhs (m : Nat) : Int := 370 * (2 ^ m) * (unfixedCount m : Int)
  let rhs (m : Nat) : Int :=
    let (a, b) := powR1Int m
    555 * a + 7585 * b - 185 * (10 ^ m)
  have hlhs_rec : ∀ m, lhs (m + 3) = 24 * lhs (m + 2) - 4 * lhs (m + 1) - 1360 * lhs m := by
    intro m
    have hr := unfixedCount_recurrence m
    have hrI : (unfixedCount (m + 3) : Int) + (unfixedCount (m + 1) : Int) +
        170 * (unfixedCount m : Int) = 12 * (unfixedCount (m + 2) : Int) := by omega
    dsimp only [lhs]
    have h1 : (2 : Int) ^ (m + 1) = 2 * (2 : Int) ^ m := by rw [Int.pow_succ, Int.mul_comm]
    have h2 : (2 : Int) ^ (m + 2) = 4 * (2 : Int) ^ m := by rw [Int.pow_succ, h1]; omega
    have h3 : (2 : Int) ^ (m + 3) = 8 * (2 : Int) ^ m := by rw [Int.pow_succ, h2]; omega
    rw [h3, h2, h1]
    let P : Int := 2960 * (2 : Int) ^ m
    have hmul := congrArg (P * ·) hrI
    rw [Int.mul_add, Int.mul_add] at hmul
    have e3 : 370 * (8 * (2 : Int) ^ m) * (unfixedCount (m + 3) : Int) = P * (unfixedCount (m + 3) : Int) := by
      congr 1; dsimp [P]; omega
    have e2 : 24 * (370 * (4 * (2 : Int) ^ m) * (unfixedCount (m + 2) : Int)) =
        P * (12 * (unfixedCount (m + 2) : Int)) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
      have : (24 : Int) * 370 * (4 * (2 : Int) ^ m) = P * 12 := by dsimp [P]; omega
      rw [this, Int.mul_assoc]
    have e1 : 4 * (370 * (2 * (2 : Int) ^ m) * (unfixedCount (m + 1) : Int)) =
        P * (unfixedCount (m + 1) : Int) := by
      rw [← Int.mul_assoc]
      have : (4 : Int) * (370 * (2 * (2 : Int) ^ m)) = P := by dsimp [P]; omega
      rw [this]
    have e0 : 1360 * (370 * (2 : Int) ^ m * (unfixedCount m : Int)) =
        P * (170 * (unfixedCount m : Int)) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
      have : (1360 : Int) * 370 * (2 : Int) ^ m = P * 170 := by dsimp [P]; omega
      rw [this, Int.mul_assoc]
    rw [e3, e2, e1, e0]
    omega
  have hrhs_rec : ∀ m, rhs (m + 3) = 24 * rhs (m + 2) - 4 * rhs (m + 1) - 1360 * rhs m := by
    intro m
    rcases h : powR1Int m with ⟨a, b⟩
    have h10_1 : (10 : Int) ^ (m + 1) = 10 * (10 : Int) ^ m := by rw [Int.pow_succ, Int.mul_comm]
    have h10_2 : (10 : Int) ^ (m + 2) = 100 * (10 : Int) ^ m := by rw [Int.pow_succ, h10_1]; omega
    have h10_3 : (10 : Int) ^ (m + 3) = 1000 * (10 : Int) ^ m := by rw [Int.pow_succ, h10_2]; omega
    simp only [rhs, powR1Int, h, h10_3, h10_2, h10_1]
    omega
  have hbase0 : lhs 0 = rhs 0 := by decide
  have hbase1 : lhs 1 = rhs 1 := by decide
  have hbase2 : lhs 2 = rhs 2 := by decide
  suffices ∀ m, lhs m = rhs m ∧ lhs (m + 1) = rhs (m + 1) ∧ lhs (m + 2) = rhs (m + 2) from
    (this k).1
  intro m
  induction m with
  | zero => exact ⟨hbase0, hbase1, hbase2⟩
  | succ m ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    rw [hlhs_rec m, hrhs_rec m, ih.1, ih.2.1, ih.2.2]

/-- Simplified closed form in `ℤ[√185]` (cancelling the common factor of 185):
    `2 * 2^k * u_k = 3 * a_k + 41 * b_k - 10^k` for all `k ≥ 0`. -/
theorem unfixedCount_closed_form_simplified (k : Nat) :
    let (a, b) := powR1Int k
    (2 * (2 ^ k) * (unfixedCount k : Int)) = 3 * a + 41 * b - (10 ^ k) := by
  have h := unfixedCount_closed_form_exact k
  rcases hpow : powR1Int k with ⟨a, b⟩
  rw [hpow] at h
  dsimp only at h ⊢
  let X : Int := (2 ^ k : Int) * (unfixedCount k : Int)
  have hL : (370 : Int) * (2 ^ k) * (unfixedCount k : Int) = 370 * X := by
    simp only [X, Int.mul_assoc]
  have hG : (2 : Int) * (2 ^ k) * (unfixedCount k : Int) = 2 * X := by
    simp only [X, Int.mul_assoc]
  rw [hL] at h
  rw [hG]
  omega

/-! ### Fiber structure over Z_18 -/

private theorem dvd_17_pow18_sub_1 (k : Nat) : 17 ∣ (18 ^ k - 1) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ m ihm =>
    obtain ⟨q, hq⟩ := ihm
    refine ⟨18 * q + 1, ?_⟩
    have hpos : 1 ≤ 18 ^ m := Nat.one_le_pow m 18 (by omega)
    rw [Nat.pow_succ]
    omega

/-- At the 18-adic truncation `10 * (18^k - 1) / 17`, `kerMap` acts as the identity on `Sym`. -/
theorem kerMap_c10_id (k : Nat) (a : Sym) :
    applyMap (kerMap k ((10 * (18 ^ k - 1)) / 17)) a = a := by
  induction k with
  | zero => cases a <;> rfl
  | succ k ih =>
    obtain ⟨q, hq⟩ := dvd_17_pow18_sub_1 k
    have hq_succ : 18 ^ (k + 1) - 1 = 17 * (18 * q + 1) := by
      have hpos : 1 ≤ 18 ^ k := Nat.one_le_pow k 18 (by omega)
      rw [Nat.pow_succ]
      omega
    have hk_eq : (10 * (18 ^ k - 1)) / 17 = 10 * q := by rw [hq]; omega
    have hk1_eq : (10 * (18 ^ (k + 1) - 1)) / 17 = 18 * (10 * q) + 10 := by rw [hq_succ]; omega
    rw [hk1_eq, kerMap]
    have hmod : (18 * (10 * q) + 10) % 18 = 10 := by omega
    have hdiv : (18 * (10 * q) + 10) / 18 = 10 * q := by omega
    rw [hmod, hdiv, applyMap_comp, applyMap_colMap, ← hk_eq, ih]
    cases a <;> rfl

/-! ### Bi-Infinite Subshift X_φ, Exact Fixed-Point Classification, and Exact Fibers over ℤ₁₈ -/

/-- A bi-infinite sequence over `{1, 2, 3}`. -/
abbrev BiSeq := Int → Sym

/-- The length-`L` window of a bi-infinite sequence `y` starting at `z : Int`. -/
def biWindow (y : BiSeq) (z : Int) (L : Nat) : List Sym :=
  (List.range L).map (fun (t : Nat) => y (z + (t : Int)))

/-- The two-sided substitution subshift hull `X_φ`: every finite factor of `y` occurs in `seq`. -/
def InSubshift (y : BiSeq) : Prop :=
  ∀ (z : Int) (L : Nat), IsFactor (biWindow y z L)

/-- Action of the 18-uniform substitution `φ` on bi-infinite sequences (via Euclidean division mod 18). -/
def phiBi (y : BiSeq) (z : Int) : Sym :=
  col (Int.emod z 18).toNat (y (Int.ediv z 18))

/-- `InFiber α y` says `y` lies in the fiber `π⁻¹(α)` of the maximal equicontinuous factor
    `π : X_φ → ℤ₁₈` above the coherent 18-adic integer `α = (α_k mod 18^k)_k`:
    for every modulus `18^k` and radius `R`, `y` agrees on `[-R, R]` with a shift of `seq`
    at an index `18^k * q + α k`. -/
def InFiber (α : Nat → Nat) (y : BiSeq) : Prop :=
  ∀ (k R : Nat), ∃ q : Nat,
    ∀ (z : Int), z.natAbs ≤ R →
      ((18 ^ k * q + α k : Nat) : Int) + z ≥ 0 ∧
      y z = seq (((18 ^ k * q + α k : Nat) : Int) + z).toNat

theorem inSubshift_of_inFiber {α : Nat → Nat} {y : BiSeq} (hf : InFiber α y) :
    InSubshift y := by
  intro z L
  obtain ⟨q, hq⟩ := hf 0 (z.natAbs + L)
  have hge0 : ((18 ^ 0 * q + α 0 : Nat) : Int) + z ≥ 0 := (hq z (by omega)).1
  refine ⟨(((18 ^ 0 * q + α 0 : Nat) : Int) + z).toNat, (occursAt_iff _ _).mpr fun t ht => ?_⟩
  simp only [biWindow, List.length_map, List.length_range] at ht
  simp only [biWindow, List.getElem_map, List.getElem_range]
  have hzt := hq (z + (t : Int)) (by omega)
  have hidx : (((18 ^ 0 * q + α 0 : Nat) : Int) + z).toNat + t =
      (((18 ^ 0 * q + α 0 : Nat) : Int) + (z + (t : Int))).toNat := by omega
  rw [hidx, hzt.2]

private theorem pow18_gt_nat (k : Nat) : 18 ^ k > k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem int_ediv_emod_18 (z : Int) :
    18 * Int.ediv z 18 + Int.emod z 18 = z ∧ 0 ≤ Int.emod z 18 ∧ Int.emod z 18 < 18 :=
  ⟨Int.mul_ediv_add_emod z 18, Int.emod_nonneg z (by omega), Int.emod_lt_of_pos z (by omega)⟩

private theorem ediv18_natAbs_lt {z : Int} (h0 : z ≠ 0) (hm1 : z ≠ -1) :
    (Int.ediv z 18).natAbs < z.natAbs := by
  have ⟨hdm, hmn, hml⟩ := int_ediv_emod_18 z
  omega

/-- The canonical bi-infinite fixed point of `φ` with `y (-1) = seed` (valid for `seed ∈ {s1, s2}`). -/
def biFixed (seed : Sym) (z : Int) : Sym :=
  if z = 0 then .s1
  else if z = -1 then seed
  else col (Int.emod z 18).toNat (biFixed seed (Int.ediv z 18))
termination_by z.natAbs
decreasing_by apply ediv18_natAbs_lt <;> assumption

theorem biFixed_zero (seed : Sym) : biFixed seed 0 = .s1 := by
  unfold biFixed; simp

theorem biFixed_neg1 (seed : Sym) : biFixed seed (-1) = seed := by
  unfold biFixed; simp

theorem biFixed_fixed {seed : Sym} (hseed : seed = .s1 ∨ seed = .s2) (z : Int) :
    phiBi (biFixed seed) z = biFixed seed z := by
  unfold phiBi
  by_cases h0 : z = 0
  · subst h0; rw [biFixed_zero]; rfl
  · by_cases hm1 : z = -1
    · subst hm1
      have hdiv : Int.ediv (-1 : Int) 18 = -1 := by decide
      have hmod : (Int.emod (-1 : Int) 18).toNat = 17 := by decide
      rw [hdiv, hmod, biFixed_neg1]
      rcases hseed with rfl | rfl <;> rfl
    · conv => rhs; unfold biFixed
      simp [h0, hm1]

theorem biFixed_nonneg (seed : Sym) (n : Nat) : biFixed seed (n : Int) = seq n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; rw [show ((0 : Nat) : Int) = 0 from rfl, biFixed_zero, seq_0]
    · conv => lhs; unfold biFixed
      have hz0 : (n : Int) ≠ 0 := by omega
      have hzm1 : (n : Int) ≠ -1 := by omega
      simp only [hz0, hzm1, ↓reduceIte]
      have ⟨hdm, hmn, hml⟩ := int_ediv_emod_18 (n : Int)
      have hdiv : Int.ediv (n : Int) 18 = ((n / 18 : Nat) : Int) := by omega
      have hmod : (Int.emod (n : Int) 18).toNat = n % 18 := by omega
      rw [hdiv, hmod, ih (n / 18) (Nat.div_lt_self (by omega) (by omega)), ← seq_div_mod n]

theorem biFixed_distinct : biFixed .s1 (-1) ≠ biFixed .s2 (-1) := by
  rw [biFixed_neg1, biFixed_neg1]; decide

/-- **Exact Classification of Bi-Infinite Fixed Points of `φ`:**
    There are **precisely two** bi-infinite fixed points of `φ`, namely `biFixed .s1` and `biFixed .s2`. -/
theorem biFixed_classification (y : BiSeq) (hfix : ∀ z, phiBi y z = y z) :
    (∀ z, y z = biFixed .s1 z) ∨ (∀ z, y z = biFixed .s2 z) := by
  have hy0 : y 0 = .s1 := by
    have h := hfix 0; unfold phiBi at h
    have hm : (Int.emod (0 : Int) 18).toNat = 0 := by decide
    rw [hm] at h; cases y (Int.ediv 0 18) <;> simp [col] at h <;> exact h.symm
  have hym1 : y (-1) = .s1 ∨ y (-1) = .s2 := by
    have h := hfix (-1); unfold phiBi at h
    have hd : Int.ediv (-1 : Int) 18 = -1 := by decide
    have hm : (Int.emod (-1 : Int) 18).toNat = 17 := by decide
    rw [hd, hm] at h
    cases hv : y (-1) <;> simp [hv, col] at h
    · exact Or.inl rfl
    · exact Or.inr rfl
  have huniq : ∀ (seed : Sym), y (-1) = seed → ∀ z, y z = biFixed seed z := by
    intro seed hs z
    induction hn : z.natAbs using Nat.strongRecOn generalizing z with
    | ind m ih =>
      by_cases h0 : z = 0
      · subst h0; rw [hy0, biFixed_zero]
      · by_cases hm1 : z = -1
        · subst hm1; rw [hs, biFixed_neg1]
        · rw [← hfix z]; unfold phiBi
          conv => rhs; unfold biFixed
          simp only [h0, hm1, ↓reduceIte]
          have hlt := ediv18_natAbs_lt h0 hm1
          rw [ih (Int.ediv z 18).natAbs (by omega) (Int.ediv z 18) rfl]
  rcases hym1 with h1 | h2
  · exact Or.inl (huniq .s1 h1)
  · exact Or.inr (huniq .s2 h2)

/-- Lifting identity for any `φ`-fixed bi-infinite sequence:
    `y (18^k * q + r) = applyMap (kerMap k r) (y q)` for all `q : Int` and `r < 18^k`. -/
theorem phiBi_fixed_kerMap {y : BiSeq} (hfix : ∀ z, phiBi y z = y z)
    (k : Nat) (q : Int) (r : Nat) (hr : r < 18 ^ k) :
    y (((18 ^ k : Nat) : Int) * q + (r : Int)) = applyMap (kerMap k r) (y q) := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp [kerMap, idMap, applyMap]; cases y q <;> rfl
  | succ k ih =>
    have hpow : ((18 ^ (k + 1) : Nat) : Int) = 18 * ((18 ^ k : Nat) : Int) := by
      have : 18 ^ (k + 1) = 18 * 18 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [this]; omega
    have hsplit : ((18 ^ (k + 1) : Nat) : Int) * q + (r : Int) =
        18 * (((18 ^ k : Nat) : Int) * q + ((r / 18 : Nat) : Int)) + ((r % 18 : Nat) : Int) := by
      rw [hpow, Int.mul_assoc]; omega
    have hdiv_lt : r / 18 < 18 ^ k := by
      have : 18 ^ (k + 1) = 18 ^ k * 18 := Nat.pow_succ 18 k; omega
    rw [← hfix _, phiBi, hsplit]
    let x := ((18 ^ k : Nat) : Int) * q + ((r / 18 : Nat) : Int)
    have ⟨hdm, hmn, hml⟩ := int_ediv_emod_18 (18 * x + ((r % 18 : Nat) : Int))
    have hmod : (Int.emod (18 * x + ((r % 18 : Nat) : Int)) 18).toNat = r % 18 := by omega
    have hdiv : Int.ediv (18 * x + ((r % 18 : Nat) : Int)) 18 = x := by omega
    change col (Int.emod (18 * x + ((r % 18 : Nat) : Int)) 18).toNat
      (y (Int.ediv (18 * x + ((r % 18 : Nat) : Int)) 18)) = _
    rw [hmod, hdiv]
    change col (r % 18) (y (((18 ^ k : Nat) : Int) * q + ((r / 18 : Nat) : Int))) = _
    rw [ih (r / 18) hdiv_lt, kerMap, applyMap_comp, applyMap_colMap]

/-- Both bi-infinite fixed points lie in the fiber `π⁻¹(0)` of `X_φ` (hence in `X_φ`). -/
theorem biFixed_inFiber_zero {seed : Sym} (hseed : seed = .s1 ∨ seed = .s2) :
    InFiber (fun _ => 0) (biFixed seed) := by
  intro k R
  let k' := k + R + 1
  have h18_gt : 18 ^ k' > R := by have := pow18_gt_nat k'; omega
  obtain ⟨p, hp0, hp1⟩ := all_pairs_occur seed .s1
  have hpow_split : 18 ^ k' = 18 ^ k * 18 ^ (R + 1) := by
    have : k' = k + (R + 1) := by omega
    rw [this, Nat.pow_add]
  refine ⟨18 ^ (R + 1) * (p + 1), fun z hz => ?_⟩
  have hbase_eq : 18 ^ k * (18 ^ (R + 1) * (p + 1)) + 0 = 18 ^ k' * (p + 1) := by
    rw [Nat.add_zero, ← Nat.mul_assoc, ← hpow_split]
  have hge : ((18 ^ k * (18 ^ (R + 1) * (p + 1)) + 0 : Nat) : Int) + z ≥ 0 := by
    rw [hbase_eq]; have : 18 ^ k' * (p + 1) ≥ 18 ^ k' := Nat.le_mul_of_pos_right _ (by omega); omega
  refine ⟨hge, ?_⟩
  by_cases hzn : z ≥ 0
  · let r := z.toNat
    have hr : r < 18 ^ k' := by omega
    have h1 : z = ((18 ^ k' : Nat) : Int) * 0 + (r : Int) := by omega
    have h2 : (((18 ^ k * (18 ^ (R + 1) * (p + 1)) + 0 : Nat) : Int) + z).toNat = 18 ^ k' * (p + 1) + r := by
      rw [hbase_eq]; omega
    rw [h2, seq_kerMap k' r (p + 1) hr, hp1]
    conv => lhs; rw [h1]
    rw [phiBi_fixed_kerMap (biFixed_fixed hseed) k' 0 r hr, biFixed_zero]
  · let r := (((18 ^ k' : Nat) : Int) + z).toNat
    have hr : r < 18 ^ k' := by omega
    have h1 : z = ((18 ^ k' : Nat) : Int) * (-1) + (r : Int) := by omega
    have h2 : (((18 ^ k * (18 ^ (R + 1) * (p + 1)) + 0 : Nat) : Int) + z).toNat = 18 ^ k' * p + r := by
      rw [hbase_eq, Nat.mul_add, Nat.mul_one]; omega
    rw [h2, seq_kerMap k' r p hr, hp0]
    conv => lhs; rw [h1]
    rw [phiBi_fixed_kerMap (biFixed_fixed hseed) k' (-1) r hr, biFixed_neg1]

theorem biFixed_inSubshift {seed : Sym} (hseed : seed = .s1 ∨ seed = .s2) :
    InSubshift (biFixed seed) :=
  inSubshift_of_inFiber (biFixed_inFiber_zero hseed)

private theorem kerMap_all17 (k : Nat) (a : Sym) :
    applyMap (kerMap (k + 1) (18 ^ (k + 1) - 1)) a = col 17 a := by
  induction k with
  | zero =>
    have hmod : (18 ^ 1 - 1) % 18 = 17 := by decide
    have hdiv : (18 ^ 1 - 1) / 18 = 0 := by decide
    rw [kerMap, hmod, hdiv, applyMap_comp, applyMap_colMap]
    cases a <;> rfl
  | succ k ih =>
    have hpos : 1 ≤ 18 ^ (k + 1) := Nat.one_le_pow _ 18 (by omega)
    have hpow : 18 ^ (k + 2) = 18 * 18 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod : (18 ^ (k + 2) - 1) % 18 = 17 := by omega
    have hdiv : (18 ^ (k + 2) - 1) / 18 = 18 ^ (k + 1) - 1 := by omega
    rw [kerMap, hmod, hdiv, applyMap_comp, applyMap_colMap, ih]
    cases a <;> rfl

private theorem natCast_pow18_succ (k : Nat) :
    ((18 ^ (k + 1) : Nat) : Int) = 18 * ((18 ^ k : Nat) : Int) := by
  have h : 18 ^ (k + 1) = 18 * 18 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h, Int.natCast_mul]; rfl

private theorem biFixed_eq_kerMap_neg (a : Sym) (k : Nat) (z : Int)
    (hlo : -((18 ^ k : Nat) : Int) ≤ z) (hhi : z < 0) :
    biFixed (col 17 a) z = applyMap (kerMap (k + 1) (((18 ^ (k + 1) : Nat) : Int) + z).toNat) a := by
  have hcol17 : col 17 a = .s1 ∨ col 17 a = .s2 := by cases a <;> simp [col]
  induction k generalizing z with
  | zero =>
    have hz : z = -1 := by simp at hlo; omega
    subst hz
    rw [biFixed_neg1]
    have h17 : (((18 ^ 1 : Nat) : Int) + (-1 : Int)).toNat = 18 ^ 1 - 1 := by decide
    rw [h17, kerMap_all17 0 a]
  | succ k ih =>
    have hpow2 : 18 ^ (k + 2) = 18 * 18 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow1 : 18 ^ (k + 1) = 18 * 18 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have ⟨hdm, hmn, hml⟩ := int_ediv_emod_18 z
    let q' := Int.ediv z 18
    let r' := (Int.emod z 18).toNat
    have hq_lo : -((18 ^ k : Nat) : Int) ≤ q' := by
      rw [natCast_pow18_succ k] at hlo
      generalize ((18 ^ k : Nat) : Int) = P0 at hlo ⊢
      dsimp [q']; omega
    have hq_hi : q' < 0 := by dsimp [q']; omega
    have heq : (((18 ^ (k + 2) : Nat) : Int) + z).toNat =
        18 * (((18 ^ (k + 1) : Nat) : Int) + q').toNat + r' := by
      have h1 : ((18 ^ (k + 2) : Nat) : Int) = 18 * ((18 ^ (k + 1) : Nat) : Int) := natCast_pow18_succ (k + 1)
      have h2 : ((18 ^ (k + 1) : Nat) : Int) = 18 * ((18 ^ k : Nat) : Int) := natCast_pow18_succ k
      rw [h1]
      generalize ((18 ^ (k + 1) : Nat) : Int) = P1 at h2 hlo ⊢
      generalize ((18 ^ k : Nat) : Int) = P0 at h2 hq_lo ⊢
      dsimp [q', r']; omega
    have hr : r' < 18 := by dsimp [r']; omega
    have hmod : (((18 ^ (k + 2) : Nat) : Int) + z).toNat % 18 = r' := by rw [heq]; omega
    have hdiv : (((18 ^ (k + 2) : Nat) : Int) + z).toNat / 18 =
        (((18 ^ (k + 1) : Nat) : Int) + q').toNat := by rw [heq]; omega
    rw [← biFixed_fixed hcol17 z, phiBi, kerMap, hmod, hdiv, applyMap_comp, applyMap_colMap]
    change col r' (biFixed (col 17 a) q') = _
    rw [ih q' hq_lo hq_hi]

/-- **Exact Fiber Size 2 over `0 ∈ ℤ₁₈`:**
    A bi-infinite sequence `y` lies in `π⁻¹(0)` of `X_φ` **if and only if** `y` is one of the
    two bi-infinite fixed points `biFixed .s1` or `biFixed .s2`! -/
theorem fiber_zero_exact (y : BiSeq) :
    InFiber (fun _ => 0) y ↔ (∀ z, y z = biFixed .s1 z) ∨ (∀ z, y z = biFixed .s2 z) := by
  constructor
  · intro hf
    have hcol17_m1 : y (-1) = .s1 ∨ y (-1) = .s2 := by
      obtain ⟨q, hq⟩ := hf 1 1
      have hm1 := hq (-1) (by decide)
      dsimp only at hm1
      have hq_pos : q ≥ 1 := by omega
      have hidx : (((18 ^ 1 * q + 0 : Nat) : Int) + (-1 : Int)).toNat = 18 * (q - 1) + 17 := by omega
      rw [hidx, seq_18 (q - 1) 17 (by omega)] at hm1
      rw [hm1.2]; cases seq (q - 1) <;> simp [col]
    have hmatch : ∀ z, y z = biFixed (y (-1)) z := by
      intro z
      by_cases hzn : z ≥ 0
      · let n := z.toNat
        have hzn_eq : z = (n : Int) := by omega
        rw [hzn_eq, biFixed_nonneg]
        obtain ⟨q, hq⟩ := hf (n + 1) n
        have h := hq (n : Int) (by omega)
        dsimp only at h
        have hidx : (((18 ^ (n + 1) * q + 0 : Nat) : Int) + (n : Int)).toNat = n + 18 ^ (n + 1) * q := by omega
        rw [hidx, toeplitz_period n n q (pow18_gt_nat n)] at h
        exact h.2
      · let k := z.natAbs
        have h18k : 18 ^ k ≥ z.natAbs := by have := pow18_gt_nat k; omega
        obtain ⟨q, hq⟩ := hf (k + 1) (k + 1)
        have hge := (hq z (by omega)).1
        dsimp only at hge
        have hq_pos : q ≥ 1 := by
          by_cases hq0 : q = 0
          · subst hq0; omega
          · omega
        have hm1 := (hq (-1) (by omega)).2
        dsimp only at hm1
        have hidx_m1 : (((18 ^ (k + 1) * q + 0 : Nat) : Int) + (-1 : Int)).toNat =
            18 ^ (k + 1) * (q - 1) + (18 ^ (k + 1) - 1) := by
          have h1 : 18 ^ (k + 1) * q = 18 ^ (k + 1) * (q - 1) + 18 ^ (k + 1) := by
            conv => lhs; rw [show q = (q - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
          have hpos : 1 ≤ 18 ^ (k + 1) := Nat.one_le_pow _ 18 (by omega)
          omega
        rw [hidx_m1, seq_kerMap (k + 1) (18 ^ (k + 1) - 1) (q - 1) (by have := Nat.one_le_pow (k + 1) 18 (by omega); omega),
            kerMap_all17 k (seq (q - 1))] at hm1
        have hz_eq := (hq z (by omega)).2
        dsimp only at hz_eq
        have hidx_z : (((18 ^ (k + 1) * q + 0 : Nat) : Int) + z).toNat =
            18 ^ (k + 1) * (q - 1) + (((18 ^ (k + 1) : Nat) : Int) + z).toNat := by
          have h1 : 18 ^ (k + 1) * q = 18 ^ (k + 1) * (q - 1) + 18 ^ (k + 1) := by
            conv => lhs; rw [show q = (q - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
          have hpow : 18 ^ (k + 1) = 18 ^ k * 18 := Nat.pow_succ 18 k
          omega
        have hr_lt : (((18 ^ (k + 1) : Nat) : Int) + z).toNat < 18 ^ (k + 1) := by omega
        rw [hidx_z, seq_kerMap (k + 1) _ (q - 1) hr_lt] at hz_eq
        rw [hz_eq, hm1, biFixed_eq_kerMap_neg (seq (q - 1)) k z (by omega) (by omega)]
    rcases hcol17_m1 with h1 | h2
    · exact Or.inl (fun z => by rw [hmatch z, h1])
    · exact Or.inr (fun z => by rw [hmatch z, h2])
  · rintro (h1 | h2)
    · have heq : y = biFixed .s1 := funext h1
      rw [heq]; exact biFixed_inFiber_zero (Or.inl rfl)
    · have heq : y = biFixed .s2 := funext h2
      rw [heq]; exact biFixed_inFiber_zero (Or.inr rfl)

/-- The 18-adic truncation `c10 k = 10 * (18^k - 1) / 17` representing `-10/17 ∈ ℤ₁₈`. -/
def c10 (k : Nat) : Nat := (10 * (18 ^ k - 1)) / 17

theorem c10_zero : c10 0 = 0 := by decide

theorem c10_succ (k : Nat) : c10 (k + 1) = 18 * c10 k + 10 := by
  unfold c10
  obtain ⟨q, hq⟩ := dvd_17_pow18_sub_1 k
  have hpos : 1 ≤ 18 ^ k := Nat.one_le_pow k 18 (by omega)
  have hq1 : 18 ^ (k + 1) - 1 = 17 * (18 * q + 1) := by rw [Nat.pow_succ]; omega
  rw [hq, hq1]; omega

theorem c10_bounds (k : Nat) : k ≤ c10 k ∧ c10 k + k + 1 ≤ 18 ^ k := by
  induction k with
  | zero => simp [c10]
  | succ k ih =>
    rw [c10_succ, Nat.pow_succ]
    omega

theorem c10_add (k m : Nat) : c10 (k + m) = 18 ^ k * c10 m + c10 k := by
  induction k with
  | zero => simp [c10_zero]
  | succ k ih =>
    have hkm : k + 1 + m = (k + m) + 1 := by omega
    rw [hkm, c10_succ, ih, c10_succ, Nat.mul_add, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (18 ^ k) 18, Nat.add_assoc]

private theorem ediv18_add10_natAbs_lt {z : Int} (h0 : z ≠ 0) :
    (Int.ediv (z + 10) 18).natAbs < z.natAbs := by
  have ⟨hdm, hmn, hml⟩ := int_ediv_emod_18 (z + 10)
  omega

/-- The three distinct bi-infinite sequences in `X_φ` over the 18-adic coordinate `-10/17 ∈ ℤ₁₈`,
    parameterized by their central symbol `a = y(0) ∈ {s1, s2, s3}` (using `col 10 a = a`). -/
def biCenter (a : Sym) (z : Int) : Sym :=
  if z = 0 then a
  else col (Int.emod (z + 10) 18).toNat (biCenter a (Int.ediv (z + 10) 18))
termination_by z.natAbs
decreasing_by apply ediv18_add10_natAbs_lt; assumption

theorem biCenter_zero (a : Sym) : biCenter a 0 = a := by
  unfold biCenter; simp

theorem biCenter_rec (a : Sym) (z : Int) :
    biCenter a z = col (Int.emod (z + 10) 18).toNat (biCenter a (Int.ediv (z + 10) 18)) := by
  by_cases h0 : z = 0
  · subst h0
    have hd : Int.ediv (0 + 10 : Int) 18 = 0 := by decide
    have hm : (Int.emod (0 + 10 : Int) 18).toNat = 10 := by decide
    rw [hd, hm, biCenter_zero]
    cases a <;> rfl
  · conv => lhs; unfold biCenter
    simp [h0]

theorem biCenter_eq_kerMap (a : Sym) (k : Nat) (z : Int)
    (hlo : 0 ≤ (c10 k : Int) + z) (hhi : (c10 k : Int) + z < ((18 ^ k : Nat) : Int)) :
    biCenter a z = applyMap (kerMap k ((c10 k : Int) + z).toNat) a := by
  induction k generalizing z with
  | zero =>
    rw [c10_zero] at hlo hhi
    have hz0 : z = 0 := by simp at hlo hhi; omega
    subst hz0
    rw [biCenter_zero]
    simp [kerMap, idMap, applyMap]; cases a <;> rfl
  | succ k ih =>
    rw [c10_succ] at hlo hhi ⊢
    have hpow : ((18 ^ (k + 1) : Nat) : Int) = 18 * ((18 ^ k : Nat) : Int) := natCast_pow18_succ k
    have hc18 : ((18 * c10 k + 10 : Nat) : Int) = 18 * (c10 k : Int) + 10 := by
      rw [Int.natCast_add, Int.natCast_mul]; rfl
    have ⟨hdm, hmn, hml⟩ := int_ediv_emod_18 (z + 10)
    let q' := Int.ediv (z + 10) 18
    let r' := (Int.emod (z + 10) 18).toNat
    have hq_lo : 0 ≤ (c10 k : Int) + q' := by dsimp [q']; omega
    have hq_hi : (c10 k : Int) + q' < ((18 ^ k : Nat) : Int) := by
      rw [hpow, hc18] at hhi
      generalize ((18 ^ k : Nat) : Int) = P0 at hhi ⊢
      dsimp [q']; omega
    have heq : (((18 * c10 k + 10 : Nat) : Int) + z).toNat = 18 * ((c10 k : Int) + q').toNat + r' := by
      dsimp [q', r']; omega
    have hr : r' < 18 := by dsimp [r']; omega
    have hmod : (((18 * c10 k + 10 : Nat) : Int) + z).toNat % 18 = r' := by rw [heq]; omega
    have hdiv : (((18 * c10 k + 10 : Nat) : Int) + z).toNat / 18 = ((c10 k : Int) + q').toNat := by
      rw [heq]; omega
    rw [biCenter_rec, kerMap, hmod, hdiv, applyMap_comp, applyMap_colMap]
    exact congrArg (col r') (ih q' hq_lo hq_hi)

/-- All three `biCenter a` (`a ∈ {s1, s2, s3}`) are pairwise distinct (already at `z = 0`). -/
theorem biCenter_pairwise_distinct {a b : Sym} (hab : a ≠ b) :
    ∃ z : Int, biCenter a z ≠ biCenter b z :=
  ⟨0, by rw [biCenter_zero, biCenter_zero]; exact hab⟩

/-- Every `biCenter a` lies in the fiber `π⁻¹(-10/17)` of `X_φ` (hence in `X_φ`). -/
theorem biCenter_inFiber (a : Sym) : InFiber c10 (biCenter a) := by
  intro k R
  let m := R + 1
  let k' := k + m
  have ⟨hlo_k, hhi_k⟩ := c10_bounds k'
  let p : Nat := match a with | .s1 => 0 | .s2 => 1 | .s3 => 2
  have hseq_p : seq p = a := by
    cases a
    · exact seq_0
    · exact seq_1
    · exact seq_2
  have hpow_split : 18 ^ k' = 18 ^ k * 18 ^ m := Nat.pow_add 18 k m
  have hc_split : c10 k' = 18 ^ k * c10 m + c10 k := c10_add k m
  refine ⟨18 ^ m * p + c10 m, fun z hz => ?_⟩
  have hbase_eq : 18 ^ k * (18 ^ m * p + c10 m) + c10 k = 18 ^ k' * p + c10 k' := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← hpow_split, Nat.add_assoc, ← hc_split]
  have hge : ((18 ^ k * (18 ^ m * p + c10 m) + c10 k : Nat) : Int) + z ≥ 0 := by
    rw [hbase_eq]; omega
  refine ⟨hge, ?_⟩
  have hr_lo : 0 ≤ (c10 k' : Int) + z := by omega
  have hr_hi : (c10 k' : Int) + z < ((18 ^ k' : Nat) : Int) := by omega
  let r := ((c10 k' : Int) + z).toNat
  have hr_lt : r < 18 ^ k' := by omega
  have hidx : (((18 ^ k * (18 ^ m * p + c10 m) + c10 k : Nat) : Int) + z).toNat = 18 ^ k' * p + r := by
    rw [hbase_eq]; omega
  rw [hidx, seq_kerMap k' r p hr_lt, hseq_p, biCenter_eq_kerMap a k' z hr_lo hr_hi]

theorem biCenter_inSubshift (a : Sym) : InSubshift (biCenter a) :=
  inSubshift_of_inFiber (biCenter_inFiber a)

/-- **Exact Fiber Size 3 over `-10/17 ∈ ℤ₁₈`:**
    A bi-infinite sequence `y` lies in `π⁻¹(-10/17)` of `X_φ` **if and only if** `y` is one of
    the three pairwise distinct sequences `biCenter .s1`, `biCenter .s2`, or `biCenter .s3`! -/
theorem fiber_neg_10_17_exact (y : BiSeq) :
    InFiber c10 y ↔
      (∀ z, y z = biCenter .s1 z) ∨ (∀ z, y z = biCenter .s2 z) ∨ (∀ z, y z = biCenter .s3 z) := by
  constructor
  · intro hf
    have hmatch : ∀ z, y z = biCenter (y 0) z := by
      intro z
      let k := z.natAbs + 1
      have ⟨hlo_k, hhi_k⟩ := c10_bounds k
      obtain ⟨q, hq⟩ := hf k z.natAbs
      have h0 := (hq 0 (by omega)).2
      have hidx0 : (((18 ^ k * q + c10 k : Nat) : Int) + 0).toNat = 18 ^ k * q + c10 k := by omega
      have hc_lt : c10 k < 18 ^ k := by omega
      rw [hidx0, seq_kerMap k (c10 k) q hc_lt] at h0
      have hfix0 : applyMap (kerMap k (c10 k)) (seq q) = seq q :=
        kerMap_c10_id k (seq q)
      rw [hfix0] at h0
      have hz_eq := (hq z (Nat.le_refl _)).2
      have hr_lo : 0 ≤ (c10 k : Int) + z := by omega
      have hr_hi : (c10 k : Int) + z < ((18 ^ k : Nat) : Int) := by omega
      let r := ((c10 k : Int) + z).toNat
      have hr_lt : r < 18 ^ k := by omega
      have hidx_z : (((18 ^ k * q + c10 k : Nat) : Int) + z).toNat = 18 ^ k * q + r := by omega
      rw [hidx_z, seq_kerMap k r q hr_lt] at hz_eq
      rw [hz_eq, h0, biCenter_eq_kerMap (seq q) k z hr_lo hr_hi]
    cases hv : y 0
    · exact Or.inl (fun z => by rw [hmatch z, hv])
    · exact Or.inr (Or.inl (fun z => by rw [hmatch z, hv]))
    · exact Or.inr (Or.inr (fun z => by rw [hmatch z, hv]))
  · rintro (h1 | h2 | h3)
    · rw [show y = biCenter .s1 from funext h1]; exact biCenter_inFiber .s1
    · rw [show y = biCenter .s2 from funext h2]; exact biCenter_inFiber .s2
    · rw [show y = biCenter .s3 from funext h3]; exact biCenter_inFiber .s3

/-- Coherence predicate for an 18-adic integer `α = (α_k mod 18^k)_k ∈ ℤ₁₈`. -/
def IsCoherent18 (α : Nat → Nat) : Prop :=
  ∀ k, α k < 18 ^ k ∧ α (k + 1) % 18 ^ k = α k

theorem isCoherent18_zero : IsCoherent18 (fun _ => 0) :=
  fun k => ⟨Nat.pow_pos (by omega), Nat.zero_mod _⟩

theorem isCoherent18_c10 : IsCoherent18 c10 := by
  intro k
  refine ⟨by have := (c10_bounds k).2; omega, ?_⟩
  have hadd := c10_add k 1
  rw [c10_succ 0, c10_zero] at hadd
  have hc_lt : c10 k < 18 ^ k := by have := (c10_bounds k).2; omega
  rw [hadd]
  have hmod : (18 ^ k * (18 * 0 + 10) + c10 k) % 18 ^ k = c10 k % 18 ^ k :=
    Nat.mul_add_mod (18 ^ k) (18 * 0 + 10) (c10 k)
  rw [hmod, Nat.mod_eq_of_lt hc_lt]

private theorem sym_pigeonhole4 (a b c d : Sym) :
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- **Universal Fiber Cardinality Bound (`≤ 3` over EVERY `α ∈ ℤ₁₈`):**
    For EVERY coherent 18-adic integer `α ∈ ℤ₁₈`, the fiber `π⁻¹(α)` contains at most 3
    distinct bi-infinite sequences (and at most 2 whenever `α` lies in the `ℤ`-orbit of `0`).
    Combined with `fiber_neg_10_17_exact`, the maximum fiber cardinality over `ℤ₁₈` is *exact* 3. -/
theorem fiber_size_le_3 {α : Nat → Nat} (hcoh : IsCoherent18 α)
    (y₁ y₂ y₃ y₄ : BiSeq)
    (h₁ : InFiber α y₁) (h₂ : InFiber α y₂) (h₃ : InFiber α y₃) (h₄ : InFiber α y₄) :
    y₁ = y₂ ∨ y₁ = y₃ ∨ y₁ = y₄ ∨ y₂ = y₃ ∨ y₂ = y₄ ∨ y₃ = y₄ := by
  apply Classical.byContradiction
  intro hnot
  have hne12 : y₁ ≠ y₂ := fun h => hnot (Or.inl h)
  have hne13 : y₁ ≠ y₃ := fun h => hnot (Or.inr (Or.inl h))
  have hne14 : y₁ ≠ y₄ := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
  have hne23 : y₂ ≠ y₃ := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hne24 : y₂ ≠ y₄ := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hne34 : y₃ ≠ y₄ := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have exDiff : ∀ {u v : BiSeq}, u ≠ v → ∃ z : Int, u z ≠ v z := by
    intro u v hne
    apply Classical.byContradiction
    intro hall
    apply hne
    funext z
    apply Classical.byContradiction
    intro hz
    exact hall ⟨z, hz⟩
  obtain ⟨z12, hz12⟩ := exDiff hne12
  obtain ⟨z13, hz13⟩ := exDiff hne13
  obtain ⟨z14, hz14⟩ := exDiff hne14
  obtain ⟨z23, hz23⟩ := exDiff hne23
  obtain ⟨z24, hz24⟩ := exDiff hne24
  obtain ⟨z34, hz34⟩ := exDiff hne34
  let R : Nat := z12.natAbs + z13.natAbs + z14.natAbs + z23.natAbs + z24.natAbs + z34.natAbs + 1
  by_cases hmid : ∃ k, R ≤ α k ∧ α k + R < 18 ^ k
  · obtain ⟨k, hlo, hhi⟩ := hmid
    obtain ⟨q₁, hq₁⟩ := h₁ k R
    obtain ⟨q₂, hq₂⟩ := h₂ k R
    obtain ⟨q₃, hq₃⟩ := h₃ k R
    obtain ⟨q₄, hq₄⟩ := h₄ k R
    have heq_on : ∀ {u v : BiSeq} {qu qv : Nat},
        (∀ z : Int, z.natAbs ≤ R → ((18 ^ k * qu + α k : Nat) : Int) + z ≥ 0 ∧
          u z = seq (((18 ^ k * qu + α k : Nat) : Int) + z).toNat) →
        (∀ z : Int, z.natAbs ≤ R → ((18 ^ k * qv + α k : Nat) : Int) + z ≥ 0 ∧
          v z = seq (((18 ^ k * qv + α k : Nat) : Int) + z).toNat) →
        seq qu = seq qv → ∀ z : Int, z.natAbs ≤ R → u z = v z := by
      intro u v qu qv hu hv hsq z hz
      have hru := (hu z hz).2
      have hrv := (hv z hz).2
      let r := ((α k : Int) + z).toNat
      have hr_lt : r < 18 ^ k := by dsimp [r]; omega
      let bu := 18 ^ k * qu
      let bv := 18 ^ k * qv
      have e1 : (((bu + α k : Nat) : Int) + z).toNat = bu + r := by dsimp [r]; omega
      have e2 : (((bv + α k : Nat) : Int) + z).toNat = bv + r := by dsimp [r]; omega
      change u z = seq (((bu + α k : Nat) : Int) + z).toNat at hru
      change v z = seq (((bv + α k : Nat) : Int) + z).toNat at hrv
      rw [e1, show bu + r = 18 ^ k * qu + r from rfl, seq_kerMap k r qu hr_lt] at hru
      rw [e2, show bv + r = 18 ^ k * qv + r from rfl, seq_kerMap k r qv hr_lt] at hrv
      rw [hru, hrv, hsq]
    rcases sym_pigeonhole4 (seq q₁) (seq q₂) (seq q₃) (seq q₄) with h | h | h | h | h | h
    · exact hz12 (heq_on hq₁ hq₂ h z12 (by omega))
    · exact hz13 (heq_on hq₁ hq₃ h z13 (by omega))
    · exact hz14 (heq_on hq₁ hq₄ h z14 (by omega))
    · exact hz23 (heq_on hq₂ hq₃ h z23 (by omega))
    · exact hz24 (heq_on hq₂ hq₄ h z24 (by omega))
    · exact hz34 (heq_on hq₃ hq₄ h z34 (by omega))
  · have hbd : ∀ k, α k < R ∨ 18 ^ k ≤ α k + R := by
      intro k
      apply Classical.byContradiction
      intro hc
      exact hmid ⟨k, by omega, by omega⟩
    let K := 2 * R + 1
    have hpowK : 2 * R < 18 ^ K := by have := pow18_gt_nat K; omega
    -- In both branches, α lies in the ℤ-orbit of 0, so a shift lands in π⁻¹(0) (size 2)!
    have hshift_contra : ∀ (c : Int),
        (∀ y, InFiber α y → InFiber (fun _ => 0) (fun z => y (z + c))) → False := by
      intro c hsh
      have s1 := (fiber_zero_exact _).mp (hsh y₁ h₁)
      have s2 := (fiber_zero_exact _).mp (hsh y₂ h₂)
      have s3 := (fiber_zero_exact _).mp (hsh y₃ h₃)
      have eq_of_shift : ∀ {u v : BiSeq},
          (∀ z, u (z + c) = v (z + c)) → u = v := by
        intro u v huv
        funext z
        have h := huv (z - c)
        have ez : z - c + c = z := by omega
        rw [ez] at h; exact h
      rcases s1 with a1 | a1 <;> rcases s2 with a2 | a2 <;> rcases s3 with a3 | a3
      · exact hne12 (eq_of_shift (fun z => by rw [a1 z, a2 z]))
      · exact hne12 (eq_of_shift (fun z => by rw [a1 z, a2 z]))
      · exact hne13 (eq_of_shift (fun z => by rw [a1 z, a3 z]))
      · exact hne23 (eq_of_shift (fun z => by rw [a2 z, a3 z]))
      · exact hne23 (eq_of_shift (fun z => by rw [a2 z, a3 z]))
      · exact hne13 (eq_of_shift (fun z => by rw [a1 z, a3 z]))
      · exact hne12 (eq_of_shift (fun z => by rw [a1 z, a2 z]))
      · exact hne12 (eq_of_shift (fun z => by rw [a1 z, a2 z]))
    rcases hbd K with hltK | hgeK
    · -- Branch 2a: α k = α K for all k ≥ K
      have hconst : ∀ m, α (K + m) = α K := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show K + (m + 1) = K + m + 1 by omega]
          have hpowKm : 2 * R < 18 ^ (K + m) := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 18) (show K ≤ K + m by omega)
            omega
          have hmod : α (K + m + 1) % 18 ^ (K + m) = α K := by
            rw [show K + m + 1 = (K + m) + 1 by omega, (hcoh (K + m)).2, ih]
          have hlt_next : α (K + m + 1) < 18 ^ (K + m + 1) := (hcoh (K + m + 1)).1
          rcases hbd (K + m + 1) with hlt' | hge'
          · have : α (K + m + 1) % 18 ^ (K + m) = α (K + m + 1) :=
              Nat.mod_eq_of_lt (by omega)
            omega
          · let d := 18 ^ (K + m + 1) - α (K + m + 1)
            have hd1 : 1 ≤ d := by omega
            have hdR : d ≤ R := by omega
            have hpow_step : 18 ^ (K + m + 1) = 18 ^ (K + m) * 18 := Nat.pow_succ 18 (K + m)
            have hdecomp : α (K + m + 1) = 18 ^ (K + m) * 17 + (18 ^ (K + m) - d) := by omega
            have hmod' : α (K + m + 1) % 18 ^ (K + m) = 18 ^ (K + m) - d := by
              rw [hdecomp, Nat.mul_add_mod]
              exact Nat.mod_eq_of_lt (by omega)
            omega
      exact hshift_contra (-(α K : Int)) (fun y hy k S => by
        obtain ⟨q, hq⟩ := hy (K + k) (S + α K)
        have hc := hconst k
        have hpow_mul : 18 ^ (K + k) = 18 ^ k * 18 ^ K := by
          rw [Nat.add_comm, Nat.pow_add]
        refine ⟨18 ^ K * q, fun z hz => ?_⟩
        have h := hq (z + (-(α K : Int))) (by omega)
        have hidx : ((18 ^ (K + k) * q + α (K + k) : Nat) : Int) + (z + -(α K : Int)) =
            ((18 ^ k * (18 ^ K * q) + 0 : Nat) : Int) + z := by
          rw [hc, hpow_mul, Nat.mul_assoc, Nat.mul_comm (18 ^ K) q]; omega
        rw [hidx] at h
        exact h)
    · -- Branch 2b: α k + d = 18^k for all k ≥ K, where d = 18^K - α K ∈ [1, R]
      let d := 18 ^ K - α K
      have hd1 : 1 ≤ d := by have := (hcoh K).1; omega
      have hdR : d ≤ R := by omega
      have hcomp : ∀ m, α (K + m) + d = 18 ^ (K + m) := by
        intro m
        induction m with
        | zero => simp [d]; have := (hcoh K).1; omega
        | succ m ih =>
          rw [show K + (m + 1) = K + m + 1 by omega]
          have hpowKm : 2 * R < 18 ^ (K + m) := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 18) (show K ≤ K + m by omega)
            omega
          have hmod : α (K + m + 1) % 18 ^ (K + m) = 18 ^ (K + m) - d := by
            rw [show K + m + 1 = (K + m) + 1 by omega, (hcoh (K + m)).2]; omega
          have hlt_next : α (K + m + 1) < 18 ^ (K + m + 1) := (hcoh (K + m + 1)).1
          rcases hbd (K + m + 1) with hlt' | hge'
          · have : α (K + m + 1) % 18 ^ (K + m) = α (K + m + 1) :=
              Nat.mod_eq_of_lt (by omega)
            omega
          · let d' := 18 ^ (K + m + 1) - α (K + m + 1)
            have hd'1 : 1 ≤ d' := by omega
            have hd'R : d' ≤ R := by omega
            have hpow_step : 18 ^ (K + m + 1) = 18 ^ (K + m) * 18 := Nat.pow_succ 18 (K + m)
            have hdecomp : α (K + m + 1) = 18 ^ (K + m) * 17 + (18 ^ (K + m) - d') := by omega
            have hmod' : α (K + m + 1) % 18 ^ (K + m) = 18 ^ (K + m) - d' := by
              rw [hdecomp, Nat.mul_add_mod]
              exact Nat.mod_eq_of_lt (by omega)
            omega
      exact hshift_contra (d : Int) (fun y hy k S => by
        obtain ⟨q, hq⟩ := hy (K + k) (S + d)
        have hc := hcomp k
        have hpow_mul : 18 ^ (K + k) = 18 ^ k * 18 ^ K := by
          rw [Nat.add_comm, Nat.pow_add]
        refine ⟨18 ^ K * q + 18 ^ K, fun z hz => ?_⟩
        have h := hq (z + (d : Int)) (by omega)
        have hidx : ((18 ^ (K + k) * q + α (K + k) : Nat) : Int) + (z + (d : Int)) =
            ((18 ^ k * (18 ^ K * q + 18 ^ K) + 0 : Nat) : Int) + z := by
          have h1 : 18 ^ (K + k) * q + (α (K + k) + d) = 18 ^ k * (18 ^ K * q + 18 ^ K) := by
            rw [hc, hpow_mul, Nat.mul_add, ← Nat.mul_assoc]
          omega
        rw [hidx] at h
        exact h)

end DihedralSeq
