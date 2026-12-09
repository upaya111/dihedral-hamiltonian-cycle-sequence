/-
  DihedralSeq/Basic.lean
  Core definition of the ternary alphabet {1, 2, 3}, the 18-uniform dihedral
  Hamiltonian-cycle substitution φ, the infinite sequence x, its 3-state MSD
  18-automaton, its 24-element transition monoid / 18-kernel, and the Cayley
  digraph characterization on D₃ = S₃.
-/

namespace DihedralSeq

/-- The ternary alphabet {1, 2, 3}.
    Deriving `DecidableEq` (without custom `BEq`) gives `LawfulBEq` automatically. -/
inductive Sym : Type
  | s1 | s2 | s3
  deriving DecidableEq, Repr

namespace Sym

def inc : Sym → Sym
  | .s1 => .s2
  | .s2 => .s3
  | .s3 => .s1

def dec : Sym → Sym
  | .s1 => .s3
  | .s2 => .s1
  | .s3 => .s2

/-- The reflection involution R swapping 1 ↔ 3 and fixing 2. -/
def flip : Sym → Sym
  | .s1 => .s3
  | .s2 => .s2
  | .s3 => .s1

def toNat : Sym → Nat
  | .s1 => 0
  | .s2 => 1
  | .s3 => 2

def all : List Sym := [.s1, .s2, .s3]

theorem mem_all (a : Sym) : a ∈ all := by
  cases a <;> simp [all]

theorem flip_flip (a : Sym) : flip (flip a) = a := by
  cases a <;> rfl

theorem inc_dec (a : Sym) : inc (dec a) = a := by
  cases a <;> rfl

theorem dec_inc (a : Sym) : dec (inc a) = a := by
  cases a <;> rfl

end Sym

/-! ### Fast Boolean reflection helpers (kernel-checked via `decide`, zero extra axioms) -/

def forAllSym (p : Sym → Bool) : Bool :=
  p .s1 && p .s2 && p .s3

theorem forAllSym_spec {p : Sym → Bool} (h : forAllSym p = true) (a : Sym) :
    p a = true := by
  simp [forAllSym, Bool.and_eq_true] at h
  cases a
  · exact h.1.1
  · exact h.1.2
  · exact h.2

def forAllNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => forAllNat n p && p n

theorem forAllNat_spec {n : Nat} {p : Nat → Bool} (h : forAllNat n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ m ih =>
    simp [forAllNat, Bool.and_eq_true] at h
    intro i hi
    by_cases him : i < m
    · exact ih h.1 i him
    · have : i = m := by omega
      subst this; exact h.2

def existsNat : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => existsNat n p || p n

theorem existsNat_spec {n : Nat} {p : Nat → Bool} (h : existsNat n p = true) :
    ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [existsNat] at h
  | succ m ih =>
    simp [existsNat, Bool.or_eq_true] at h
    cases h with
    | inl h1 =>
      obtain ⟨i, hi, hp⟩ := ih h1
      exact ⟨i, by omega, hp⟩
    | inr h2 =>
      exact ⟨m, by omega, h2⟩

/-! ### The 18-uniform substitution φ and column maps f_r -/

/-- Column map f_r(a) = φ(a)_r for 0 ≤ r < 18 (indexed mod 18). -/
def col (r : Nat) (a : Sym) : Sym :=
  match r % 18, a with
  | 0,  _   => .s1
  | 1,  _   => .s2
  | 2,  _   => .s3
  | 3,  .s1 => .s2 | 3,  .s2 => .s2 | 3,  .s3 => .s3
  | 4,  .s1 => .s3 | 4,  .s2 => .s3 | 4,  .s3 => .s2
  | 5,  _   => .s1
  | 6,  .s1 => .s3 | 6,  .s2 => .s1 | 6,  .s3 => .s2
  | 7,  .s1 => .s1 | 7,  .s2 => .s3 | 7,  .s3 => .s1
  | 8,  .s1 => .s2 | 8,  .s2 => .s2 | 8,  .s3 => .s3
  | 9,  .s1 => .s2 | 9,  .s2 => .s3 | 9,  .s3 => .s1
  | 10, a   => a
  | 11, .s1 => .s3 | 11, .s2 => .s1 | 11, .s3 => .s2
  | 12, .s1 => .s1 | 12, .s2 => .s2 | 12, .s3 => .s2
  | 13, .s1 => .s3 | 13, .s2 => .s1 | 13, .s3 => .s3
  | 14, .s1 => .s2 | 14, .s2 => .s3 | 14, .s3 => .s1
  | 15, _   => .s3
  | 16, .s1 => .s2 | 16, .s2 => .s1 | 16, .s3 => .s1
  | 17, .s1 => .s1 | 17, .s2 => .s2 | 17, .s3 => .s2
  | _,  _   => .s1

/-- The three 18-letter blocks A = φ(1), B = φ(2), C = φ(3). -/
def phiBlock (a : Sym) : List Sym :=
  (List.range 18).map (fun r => col r a)

theorem phiBlock_length (a : Sym) : (phiBlock a).length = 18 := by
  simp [phiBlock]

theorem phiBlock_getElem (a : Sym) (r : Nat) (hr : r < 18) :
    (phiBlock a)[r]'(by rw [phiBlock_length]; exact hr) = col r a := by
  simp [phiBlock]

theorem phiBlock_s1 :
    phiBlock .s1 =
      [.s1,.s2,.s3, .s2,.s3,.s1, .s3,.s1,.s2, .s2,.s1,.s3, .s1,.s3,.s2, .s3,.s2,.s1] := by
  decide

theorem phiBlock_s2 :
    phiBlock .s2 =
      [.s1,.s2,.s3, .s2,.s3,.s1, .s1,.s3,.s2, .s3,.s2,.s1, .s2,.s1,.s3, .s3,.s1,.s2] := by
  decide

theorem phiBlock_s3 :
    phiBlock .s3 =
      [.s1,.s2,.s3, .s3,.s2,.s1, .s2,.s1,.s3, .s1,.s3,.s2, .s2,.s3,.s1, .s3,.s1,.s2] := by
  decide

/-- Injectivity of φ on single letters (already visible at column 10). -/
theorem col_injective {a b : Sym} (h : ∀ r < 18, col r a = col r b) : a = b := by
  have h10 := h 10 (by omega)
  simpa [col] using h10

theorem phiBlock_injective {a b : Sym} (h : phiBlock a = phiBlock b) : a = b := by
  apply col_injective
  intro r hr
  have := congrArg (fun l => l[r]?) h
  simpa [phiBlock, hr] using this

/-- The morphism φ : {1,2,3}* → {1,2,3}*. -/
def phi (w : List Sym) : List Sym :=
  w.flatMap phiBlock

theorem phi_length (w : List Sym) : (phi w).length = 18 * w.length := by
  induction w with
  | nil => simp [phi]
  | cons a t ih =>
    have hcons : phi (a :: t) = phiBlock a ++ phi t := List.flatMap_cons
    rw [hcons, List.length_append, phiBlock_length, ih, List.length_cons]
    omega

theorem phi_append (u v : List Sym) : phi (u ++ v) = phi u ++ phi v := by
  simp [phi, List.flatMap_append]

theorem phi_getElem (w : List Sym) (i : Nat) (hi : i < (phi w).length) :
    (phi w)[i] = col (i % 18) (w[i / 18]'(by rw [phi_length] at hi; omega)) := by
  induction w generalizing i with
  | nil => simp [phi] at hi
  | cons a t ih =>
    have hcons : phi (a :: t) = phiBlock a ++ phi t := List.flatMap_cons
    simp only [hcons] at hi ⊢
    by_cases h18 : i < 18
    · have hlen : (phiBlock a).length = 18 := phiBlock_length a
      rw [List.getElem_append_left (by omega)]
      have hdiv : i / 18 = 0 := Nat.div_eq_of_lt h18
      have hmod : i % 18 = i := Nat.mod_eq_of_lt h18
      simp [phiBlock_getElem a i h18, hdiv, hmod]
    · have hlen : (phiBlock a).length = 18 := phiBlock_length a
      rw [List.getElem_append_right (by omega)]
      have hi' : i - 18 < (phi t).length := by
        rw [List.length_append, hlen] at hi; omega
      have hsub := ih (i - 18) hi'
      have hmod : (i - 18) % 18 = i % 18 := by omega
      have hdiv : i / 18 = (i - 18) / 18 + 1 := by omega
      simp only [hlen]
      rw [hsub, hmod]
      simp [hdiv]

/-! ### The infinite fixed-point sequence x -/

/-- The infinite sequence x = lim φ^k(1), defined directly via base-18 recursion. -/
def seq : Nat → Sym
  | 0 => .s1
  | n + 1 => col ((n + 1) % 18) (seq ((n + 1) / 18))

/-- Fundamental base-18 recurrence: x(18q + r) = f_r(x(q)) for all q and r < 18. -/
theorem seq_18 (q r : Nat) (hr : r < 18) : seq (18 * q + r) = col r (seq q) := by
  cases h : 18 * q + r with
  | zero =>
    have hq : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hq; subst hr0
    simp [seq, col]
  | succ m =>
    rw [seq]
    have hmod : (m + 1) % 18 = r := by omega
    have hdiv : (m + 1) / 18 = q := by omega
    rw [hmod, hdiv]

theorem seq_div_mod (n : Nat) : seq n = col (n % 18) (seq (n / 18)) := by
  have := seq_18 (n / 18) (n % 18) (Nat.mod_lt n (by omega))
  have heq : 18 * (n / 18) + n % 18 = n := Nat.div_add_mod n 18
  rw [heq] at this
  exact this

/-- Uniqueness of the right-infinite fixed point of φ. -/
theorem seq_unique_fixed_point (y : Nat → Sym)
    (hy : ∀ q r, r < 18 → y (18 * q + r) = col r (y q)) :
    ∀ n, y n = seq n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      have h := hy 0 0 (by omega)
      simp [col] at h
      rw [h, seq]
    · have hlt : n / 18 < n := Nat.div_lt_self (by omega) (by omega)
      have h1 := hy (n / 18) (n % 18) (Nat.mod_lt n (by omega))
      rw [Nat.div_add_mod n 18] at h1
      rw [h1, seq_div_mod n, ih (n / 18) hlt]

/-! ### Constant, self-copy, and cyclic-shift columns -/

theorem seq_col0  (q : Nat) : seq (18 * q)      = .s1 := by simpa [col] using seq_18 q 0  (by omega)
theorem seq_col1  (q : Nat) : seq (18 * q + 1)  = .s2 := by simpa [col] using seq_18 q 1  (by omega)
theorem seq_col2  (q : Nat) : seq (18 * q + 2)  = .s3 := by simpa [col] using seq_18 q 2  (by omega)
theorem seq_col5  (q : Nat) : seq (18 * q + 5)  = .s1 := by simpa [col] using seq_18 q 5  (by omega)
theorem seq_col15 (q : Nat) : seq (18 * q + 15) = .s3 := by simpa [col] using seq_18 q 15 (by omega)

theorem seq_0 : seq 0 = .s1 := by simpa using seq_col0 0
theorem seq_1 : seq 1 = .s2 := by simpa using seq_col1 0
theorem seq_2 : seq 2 = .s3 := by simpa using seq_col2 0

theorem seq_self_copy (q : Nat) : seq (18 * q + 10) = seq q := by
  simpa [col] using seq_18 q 10 (by omega)

theorem seq_inc_9 (q : Nat) : seq (18 * q + 9) = (seq q).inc := by
  have h := seq_18 q 9 (by omega); cases hs : seq q <;> simp [hs, col, Sym.inc] at h ⊢ <;> exact h

theorem seq_inc_14 (q : Nat) : seq (18 * q + 14) = (seq q).inc := by
  have h := seq_18 q 14 (by omega); cases hs : seq q <;> simp [hs, col, Sym.inc] at h ⊢ <;> exact h

theorem seq_dec_6 (q : Nat) : seq (18 * q + 6) = (seq q).dec := by
  have h := seq_18 q 6 (by omega); cases hs : seq q <;> simp [hs, col, Sym.dec] at h ⊢ <;> exact h

theorem seq_dec_11 (q : Nat) : seq (18 * q + 11) = (seq q).dec := by
  have h := seq_18 q 11 (by omega); cases hs : seq q <;> simp [hs, col, Sym.dec] at h ⊢ <;> exact h

/-! ### 3-state MSD-first 18-DFAO equivalence -/

def evalMSD (digits : List Nat) (st : Sym) : Sym :=
  digits.foldl (fun v d => col d v) st

/-- Base-18 digits of n in MSD-first order (with digits18 0 = []). -/
def digits18 : Nat → List Nat
  | 0 => []
  | n + 1 => digits18 ((n + 1) / 18) ++ [(n + 1) % 18]

theorem evalMSD_leading_zero (ds : List Nat) (st : Sym) :
    evalMSD (0 :: ds) st = evalMSD ds .s1 := by
  simp [evalMSD, col]

theorem evalMSD_digits18 (n : Nat) : evalMSD (digits18 n) .s1 = seq n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [digits18, evalMSD, seq]
    | succ m =>
      unfold digits18 evalMSD
      rw [List.foldl_append]
      have hlt : (m + 1) / 18 < m + 1 := Nat.div_lt_self (by omega) (by omega)
      have hih := ih ((m + 1) / 18) hlt
      unfold evalMSD at hih
      rw [hih]
      simp [seq_div_mod (m + 1)]

/-! ### Transition monoid and 18-kernel (exact size 24 = T₃ \ (S₃ \ A₃)) -/

/-- Representation of a function g : Sym → Sym as the triple (g s1, g s2, g s3). -/
abbrev Map3 := Sym × Sym × Sym

def applyMap (g : Map3) : Sym → Sym
  | .s1 => g.1
  | .s2 => g.2.1
  | .s3 => g.2.2

def compMap (f g : Map3) : Map3 :=
  (applyMap f g.1, applyMap f g.2.1, applyMap f g.2.2)

def idMap : Map3 := (.s1, .s2, .s3)

def colMap (r : Nat) : Map3 := (col r .s1, col r .s2, col r .s3)

theorem applyMap_comp (f g : Map3) (a : Sym) :
    applyMap (compMap f g) a = applyMap f (applyMap g a) := by
  cases a <;> rfl

theorem applyMap_colMap (r : Nat) (a : Sym) :
    applyMap (colMap r) a = col r a := by
  cases a <;> rfl

/-- The three odd permutations (transpositions) in S₃. -/
def isOddPerm (g : Map3) : Bool :=
  g == (.s1, .s3, .s2) || g == (.s2, .s1, .s3) || g == (.s3, .s2, .s1)

theorem colMap_not_odd (r : Nat) : isOddPerm (colMap r) = false := by
  have h : forAllNat 18 (fun d => !(isOddPerm (colMap d))) = true := by decide
  have hr := forAllNat_spec h (r % 18) (Nat.mod_lt r (by omega))
  have hcm : colMap r = colMap (r % 18) := by
    simp [colMap, col]
  rw [hcm]
  simpa using hr

/-- Fast Boolean reflection helper over all 27 elements of Map3. -/
def forAllMap3 (p : Map3 → Bool) : Bool :=
  forAllSym fun a => forAllSym fun b => forAllSym fun c => p (a, b, c)

theorem forAllMap3_spec {p : Map3 → Bool} (h : forAllMap3 p = true) (g : Map3) :
    p g = true := by
  rcases g with ⟨a, b, c⟩
  exact forAllSym_spec (forAllSym_spec (forAllSym_spec h a) b) c

/-- Composing any non-odd map with a non-odd map cannot yield an odd permutation. -/
theorem compMap_not_odd (f g : Map3) (hf : isOddPerm f = false) (hg : isOddPerm g = false) :
    isOddPerm (compMap f g) = false := by
  have h : forAllMap3 (fun f => forAllMap3 (fun g =>
      isOddPerm f || isOddPerm g || !isOddPerm (compMap f g))) = true := by decide
  have hfg := forAllMap3_spec (forAllMap3_spec h f) g
  simp [hf, hg] at hfg
  exact hfg

/-- Map describing the 18-kernel subsequence q ↦ seq(18^k * q + r). -/
def kerMap : Nat → Nat → Map3
  | 0, _ => idMap
  | k + 1, r => compMap (colMap (r % 18)) (kerMap k (r / 18))

theorem seq_kerMap (k r q : Nat) (hr : r < 18 ^ k) :
    seq (18 ^ k * q + r) = applyMap (kerMap k r) (seq q) := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    simp [kerMap, idMap, applyMap]
    cases seq q <;> rfl
  | succ k ih =>
    have hsplit : 18 ^ (k + 1) * q + r = 18 * (18 ^ k * q + r / 18) + r % 18 := by
      rw [Nat.pow_succ, Nat.mul_comm (18 ^ k) 18, Nat.mul_assoc]
      have hdm := Nat.div_add_mod r 18
      omega
    rw [hsplit, seq_18 _ _ (Nat.mod_lt r (by omega))]
    have hdiv_lt : r / 18 < 18 ^ k := by
      have : 18 ^ (k + 1) = 18 ^ k * 18 := Nat.pow_succ 18 k
      omega
    rw [ih (r / 18) hdiv_lt, kerMap, applyMap_comp, applyMap_colMap]

/-- Every element of the 18-kernel is a non-odd map in T₃. -/
theorem kerMap_not_odd (k r : Nat) : isOddPerm (kerMap k r) = false := by
  induction k generalizing r with
  | zero => simp [kerMap, idMap, isOddPerm]
  | succ k ih =>
    exact compMap_not_odd _ _ (colMap_not_odd (r % 18)) (ih (r / 18))

/-- All 27 elements of T₃. -/
def allMap3 : List Map3 :=
  Sym.all.flatMap fun a => Sym.all.flatMap fun b => Sym.all.map fun c => (a, b, c)

/-- The 24 non-odd maps T₃ \ (S₃ \ A₃). -/
def ker24List : List Map3 :=
  allMap3.filter (fun g => !isOddPerm g)

theorem ker24List_length : ker24List.length = 24 := by decide
theorem ker24List_nodup : ker24List.Nodup := by decide

theorem mem_allMap3 (g : Map3) : g ∈ allMap3 := by
  rcases g with ⟨a, b, c⟩
  simp [allMap3, Sym.mem_all]

theorem kerMap_mem_ker24 (k r : Nat) : kerMap k r ∈ ker24List := by
  simp [ker24List, mem_allMap3, kerMap_not_odd]

/-- Two-digit realization checker (depth 18 × 18) for kerMap 2 (18 * d1 + d0) = g. -/
def kerMapRealized (g : Map3) : Bool :=
  existsNat 18 (fun d1 => existsNat 18 (fun d0 => kerMap 2 (18 * d1 + d0) == g))

theorem ker24_all_realized : ker24List.all kerMapRealized = true := by decide

/-- Converse: every non-odd map g ∈ T₃ \ (S₃ \ A₃) occurs in the 18-kernel of x. -/
theorem ker24_surjective (g : Map3) (hg : isOddPerm g = false) :
    ∃ r < 18 ^ 2, ∀ q, seq (18 ^ 2 * q + r) = applyMap g (seq q) := by
  have hmem : g ∈ ker24List := by simp [ker24List, mem_allMap3, hg]
  have hall := List.all_eq_true.mp ker24_all_realized g hmem
  obtain ⟨d1, hd1, hinner⟩ := existsNat_spec hall
  obtain ⟨d0, hd0, hreq⟩ := existsNat_spec hinner
  have heq : kerMap 2 (18 * d1 + d0) = g := beq_iff_eq.mp hreq
  refine ⟨18 * d1 + d0, by omega, fun q => ?_⟩
  rw [seq_kerMap 2 (18 * d1 + d0) q (by omega), heq]

/-- Distinct maps in Map3 produce distinct subsequences of x (since 1, 2, 3 occur at 0, 1, 2). -/
theorem applyMap_seq_injective {g₁ g₂ : Map3}
    (h : ∀ q, applyMap g₁ (seq q) = applyMap g₂ (seq q)) : g₁ = g₂ := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [seq_0] at h0; rw [seq_1] at h1; rw [seq_2] at h2
  rcases g₁ with ⟨a1, b1, c1⟩
  rcases g₂ with ⟨a2, b2, c2⟩
  simp [applyMap] at h0 h1 h2
  simp [h0, h1, h2]

/-- Bundled exact characterization of the 18-kernel of `x`:
    the 24-element duplicate-free list `ker24List = T₃ \ (S₃ \ A₃)` enumerates *precisely* the
    distinct subsequences `q ↦ seq (18^k * q + r)` (`r < 18^k`), with distinct maps yielding
    distinct sequences. -/
theorem kernel18_size_24 :
    ker24List.length = 24 ∧ ker24List.Nodup ∧
    (∀ k r, r < 18 ^ k → ∃ g ∈ ker24List, ∀ q, seq (18 ^ k * q + r) = applyMap g (seq q)) ∧
    (∀ g ∈ ker24List, ∃ k r, r < 18 ^ k ∧ ∀ q, seq (18 ^ k * q + r) = applyMap g (seq q)) ∧
    (∀ g₁ g₂, (∀ q, applyMap g₁ (seq q) = applyMap g₂ (seq q)) → g₁ = g₂) := by
  refine ⟨ker24List_length, ker24List_nodup, ?_, ?_, fun _ _ h => applyMap_seq_injective h⟩
  · intro k r hr
    exact ⟨kerMap k r, kerMap_mem_ker24 k r, fun q => seq_kerMap k r q hr⟩
  · intro g hg
    have hnot : isOddPerm g = false := by
      simp only [ker24List, List.mem_filter, Bool.not_eq_true'] at hg
      exact hg.2
    obtain ⟨r, hr, hq⟩ := ker24_surjective g hnot
    exact ⟨2, r, hr, hq⟩

/-! ### Cayley digraph of D₃ = S₃ generated by `rot` and `rev` -/

abbrev Perm3 := Sym × Sym × Sym

def rot3 (p : Perm3) : Perm3 := (p.2.1, p.2.2, p.1)
def rev3 (p : Perm3) : Perm3 := (p.2.2, p.2.1, p.1)
def idPerm3 : Perm3 := (.s1, .s2, .s3)

/-- DFS enumerating all Hamiltonian paths from `idPerm3` in Cay(D₃, {rot3, rev3}). -/
def hamPathsD3Aux : Nat → List Perm3 → List (List Perm3)
  | 0, path => [path.reverse]
  | fuel + 1, path =>
    match path with
    | [] => []
    | cur :: _ =>
      let nexts := [rot3 cur, rev3 cur].filter (fun q => !path.contains q)
      nexts.flatMap (fun q => hamPathsD3Aux fuel (q :: path))

def hamPathsD3 : List (List Perm3) := hamPathsD3Aux 5 [idPerm3]

def flattenPerms3 (ps : List Perm3) : List Sym :=
  ps.flatMap (fun p => [p.1, p.2.1, p.2.2])

def closesCycleD3 (ps : List Perm3) : Bool :=
  match ps.getLast? with
  | some last => (rot3 last == idPerm3) || (rev3 last == idPerm3)
  | none => false

/-- There are exactly 3 Hamiltonian paths from 123 in Cay(D₃, {rot, rev}),
    every one closes into a Hamiltonian cycle, and flattening them gives A, B, C. -/
theorem hamPathsD3_count : hamPathsD3.length = 3 := by decide
theorem hamPathsD3_all_close : hamPathsD3.all closesCycleD3 = true := by decide
theorem hamPathsD3_eq_phiBlocks :
    hamPathsD3.map flattenPerms3 = [phiBlock .s1, phiBlock .s2, phiBlock .s3] := by decide

/-! ### Formal Specification (Soundness, Completeness, Nodup) of Cayley Hamiltonian-Path DFS on S₃ -/

/-- A triple in `Perm3` is a permutation of `{1, 2, 3}`. -/
def isPerm3 (p : Perm3) : Prop := p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2

/-- Explicit list of all 6 permutations of `{1, 2, 3}`. -/
def allPerm3 : List Perm3 :=
  [(.s1, .s2, .s3), (.s1, .s3, .s2), (.s2, .s1, .s3),
   (.s2, .s3, .s1), (.s3, .s1, .s2), (.s3, .s2, .s1)]

theorem allPerm3_length : allPerm3.length = 6 := by decide
theorem allPerm3_nodup : allPerm3.Nodup := by decide

theorem mem_allPerm3_iff (p : Perm3) : p ∈ allPerm3 ↔ isPerm3 p := by
  rcases p with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp [allPerm3, isPerm3]

/-- Directed edge `u → v` in the Cayley digraph `Cay(S₃, gens)`. -/
def IsCayleyStep (gens : List (Perm3 → Perm3)) (u v : Perm3) : Prop :=
  ∃ g ∈ gens, g u = v

/-- Directed walk in `Cay(S₃, gens)`. -/
def IsCayleyWalk (gens : List (Perm3 → Perm3)) : List Perm3 → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => IsCayleyStep gens u v ∧ IsCayleyWalk gens (v :: rest)

/-- A Hamiltonian path in `Cay(S₃, gens)` starting at `idPerm3`:
    a duplicate-free 6-vertex directed walk starting at `(1, 2, 3)`. -/
def IsHamPathS3 (gens : List (Perm3 → Perm3)) (ps : List Perm3) : Prop :=
  ps.length = 6 ∧ ps.head? = some idPerm3 ∧ ps.Nodup ∧ IsCayleyWalk gens ps

/-- A Hamiltonian cycle in `Cay(S₃, gens)` starting at `idPerm3`:
    a Hamiltonian path whose last vertex has a directed edge back to `idPerm3`. -/
def IsHamCycleS3 (gens : List (Perm3 → Perm3)) (ps : List Perm3) : Prop :=
  IsHamPathS3 gens ps ∧ ∃ last, ps.getLast? = some last ∧ IsCayleyStep gens last idPerm3

private theorem isCayleyWalk_append_singleton (gens : List (Perm3 → Perm3))
    (ws : List Perm3) (cur q : Perm3) (hlast : ws.getLast? = some cur) :
    IsCayleyWalk gens (ws ++ [q]) ↔ IsCayleyWalk gens ws ∧ IsCayleyStep gens cur q := by
  induction ws with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [IsCayleyWalk]
    | cons b rest' =>
      have hlast' : (b :: rest').getLast? = some cur := by simpa using hlast
      simp only [List.cons_append, IsCayleyWalk]
      rw [← List.cons_append, ih hlast', and_assoc]

private theorem isCayleyWalk_split (gens : List (Perm3 → Perm3)) (u v : List Perm3)
    (cur q : Perm3) (hlast : u.getLast? = some cur) :
    IsCayleyWalk gens (u ++ q :: v) ↔
    IsCayleyWalk gens u ∧ IsCayleyStep gens cur q ∧ IsCayleyWalk gens (q :: v) := by
  induction u with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [IsCayleyWalk]
    | cons b rest' =>
      have hlast' : (b :: rest').getLast? = some cur := by simpa using hlast
      simp only [List.cons_append, IsCayleyWalk]
      rw [← List.cons_append, ih hlast', and_assoc]

theorem isCayleyWalk_isPerm3 (gens : List (Perm3 → Perm3))
    (hpres : ∀ g ∈ gens, ∀ p, isPerm3 p → isPerm3 (g p))
    (ws : List Perm3) (hw : IsCayleyWalk gens ws) (hhead : ∀ a, ws.head? = some a → isPerm3 a) :
    ∀ p ∈ ws, isPerm3 p := by
  induction ws with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    have ha : isPerm3 a := hhead a rfl
    cases rest with
    | nil =>
      intro p hp; cases List.mem_singleton.mp hp; exact ha
    | cons b rest' =>
      obtain ⟨⟨g, hg, hgab⟩, hwalk⟩ := hw
      have hb : isPerm3 b := by rw [← hgab]; exact hpres g hg a ha
      intro p hp
      rcases List.mem_cons.mp hp with rfl | htail
      · exact ha
      · exact ih hwalk (fun x hx => by simp at hx; subst hx; exact hb) p htail

private theorem nodup_subset_len_eq {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l2.length ≤ l1.length →
    ∀ x ∈ l2, x ∈ l1 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ hlen x hx
    cases l2 with
    | nil => cases hx
    | cons _ _ => simp at hlen
  | cons a t ih =>
    intro l2 hnd hsub hlen x hx
    rw [List.nodup_cons] at hnd
    by_cases hxa : x = a
    · subst hxa; exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      have hsub' : ∀ y ∈ t, y ∈ l2.erase a := by
        intro y hy
        have hne : y ≠ a := fun h => hnd.1 (h ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem a hy))
      have ha_mem : a ∈ l2 := hsub a List.mem_cons_self
      have hlen' : (l2.erase a).length ≤ t.length := by
        rw [List.length_erase_of_mem ha_mem]; simp at hlen; omega
      exact ih (l2.erase a) hnd.2 hsub' hlen' x ((List.mem_erase_of_ne hxa).mpr hx)

/-- Every `IsHamPathS3` path under `isPerm3`-preserving generators visits ALL 6 permutations of `S₃`. -/
theorem isHamPathS3_visits_all (gens : List (Perm3 → Perm3))
    (hpres : ∀ g ∈ gens, ∀ p, isPerm3 p → isPerm3 (g p))
    {ps : List Perm3} (hp : IsHamPathS3 gens ps) :
    ∀ p, isPerm3 p → p ∈ ps := by
  obtain ⟨hlen, hhead, hnd, hwalk⟩ := hp
  have hall : ∀ q ∈ ps, q ∈ allPerm3 := fun q hq =>
    (mem_allPerm3_iff q).mpr (isCayleyWalk_isPerm3 gens hpres ps hwalk
      (fun a ha => by rw [hhead] at ha; injection ha with ha; subst ha; unfold isPerm3 idPerm3; decide) q hq)
  intro p hperm
  exact nodup_subset_len_eq ps allPerm3 hnd hall (by rw [allPerm3_length, hlen]; exact Nat.le_refl 6) p
    ((mem_allPerm3_iff p).mpr hperm)

/-- Generic DFS enumerating all simple directed walks of length `fuel + path.length` extending `path`. -/
def hamPathsGenAux (gens : List (Perm3 → Perm3)) : Nat → List Perm3 → List (List Perm3)
  | 0, path => [path.reverse]
  | fuel + 1, path =>
    match path with
    | [] => []
    | cur :: _ =>
      let nexts := (gens.map (fun g => g cur)).eraseDups.filter (fun q => !path.contains q)
      nexts.flatMap (fun q => hamPathsGenAux gens fuel (q :: path))

def hamPathsGen (gens : List (Perm3 → Perm3)) : List (List Perm3) :=
  hamPathsGenAux gens 5 [idPerm3]

def hamCyclesGen (gens : List (Perm3 → Perm3)) : List (List Perm3) :=
  (hamPathsGen gens).filter (fun ps =>
    match ps.getLast? with
    | some last => gens.any (fun g => g last == idPerm3)
    | none => false)

private theorem nodup_filter_list {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.Nodup → (l.filter p).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    split
    · rw [List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih hnd.2⟩
    · exact ih hnd.2

private theorem nodup_reverse_list {α : Type} :
    ∀ (l : List α), l.Nodup → l.reverse.Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨ih hnd.2, by simp, ?_⟩
    intro x hx y hy heq
    subst heq
    have hya : x = a := List.mem_singleton.mp hy
    subst hya
    exact hnd.1 (List.mem_reverse.mp hx)

private theorem nodup_eraseDups_perm3 (l : List Perm3) : l.eraseDups.Nodup := by
  have hloop : ∀ (n : Nat) (ys acc : List Perm3), ys.length ≤ n → acc.Nodup →
      (List.eraseDupsBy.loop (· == ·) ys acc).Nodup := by
    intro n
    induction n with
    | zero =>
      intro ys acc hlen hnd
      cases ys with
      | nil => exact nodup_reverse_list acc hnd
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro ys acc hlen hnd
      cases ys with
      | nil => exact nodup_reverse_list acc hnd
      | cons y ys =>
        unfold List.eraseDupsBy.loop
        split
        · exact ih ys acc (by simp at hlen; omega) hnd
        · rename_i hnot
          apply ih ys (y :: acc) (by simp at hlen; omega)
          rw [List.nodup_cons]
          refine ⟨?_, hnd⟩
          intro hy
          have ht := List.any_eq_true.mpr ⟨y, hy, beq_self_eq_true y⟩
          rw [hnot] at ht; cases ht
  exact hloop l.length l [] (Nat.le_refl _) List.nodup_nil

private theorem mem_nexts_iff (gens : List (Perm3 → Perm3)) (cur : Perm3) (rest : List Perm3) (q : Perm3) :
    q ∈ ((gens.map (fun g => g cur)).eraseDups.filter (fun q => !(cur :: rest).contains q)) ↔
    IsCayleyStep gens cur q ∧ q ∉ (cur :: rest) := by
  rw [List.mem_filter, List.mem_eraseDups, List.mem_map]
  have hnot : (!(cur :: rest).contains q) = true ↔ q ∉ (cur :: rest) := by
    constructor
    · intro h hm
      have hc : (cur :: rest).contains q = true := List.contains_iff_mem.mpr hm
      rw [hc] at h; cases h
    · intro hnm
      cases hc : (cur :: rest).contains q with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hc) hnm
  rw [hnot]; rfl

private theorem hamPathsGenAux_mem_iff (gens : List (Perm3 → Perm3)) :
    ∀ (fuel : Nat) (cur : Perm3) (rest : List Perm3),
      (cur :: rest).Nodup → IsCayleyWalk gens (cur :: rest).reverse →
      ∀ ps, ps ∈ hamPathsGenAux gens fuel (cur :: rest) ↔
        ∃ ext : List Perm3, ext.length = fuel ∧ ps = (cur :: rest).reverse ++ ext ∧
          ((cur :: rest).reverse ++ ext).Nodup ∧ IsCayleyWalk gens ((cur :: rest).reverse ++ ext) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur rest hnd hwalk ps
    simp only [hamPathsGenAux, List.mem_singleton]
    constructor
    · intro hps
      exact ⟨[], rfl, by simpa using hps, by simpa using nodup_reverse_list _ hnd, by simpa using hwalk⟩
    · rintro ⟨ext, hlen, hps, _, _⟩
      cases ext with
      | nil => simpa using hps
      | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro cur rest hnd hwalk ps
    simp only [hamPathsGenAux, List.mem_flatMap]
    have hlast : (cur :: rest).reverse.getLast? = some cur := by
      rw [List.reverse_cons, List.getLast?_concat]
    constructor
    · rintro ⟨q, hq_next, hps_mem⟩
      obtain ⟨hstep, hnotmem⟩ := (mem_nexts_iff gens cur rest q).mp hq_next
      have hnd' : (q :: cur :: rest).Nodup := List.nodup_cons.mpr ⟨hnotmem, hnd⟩
      have hrev' : (q :: cur :: rest).reverse = (cur :: rest).reverse ++ [q] := List.reverse_cons
      have hwalk' : IsCayleyWalk gens (q :: cur :: rest).reverse := by
        rw [hrev']
        exact (isCayleyWalk_append_singleton gens _ cur q hlast).mpr ⟨hwalk, hstep⟩
      obtain ⟨ext', hlen', hps', hnd_full, hwalk_full⟩ := (ih q (cur :: rest) hnd' hwalk' ps).mp hps_mem
      rw [hrev', List.append_assoc] at hps' hnd_full hwalk_full
      exact ⟨q :: ext', by simp [hlen'], by simpa using hps', by simpa using hnd_full, by simpa using hwalk_full⟩
    · rintro ⟨ext, hlen, hps, hnd_full, hwalk_full⟩
      cases ext with
      | nil => simp at hlen
      | cons q ext' =>
        have hlen' : ext'.length = fuel := by simp at hlen; omega
        have hstep : IsCayleyStep gens cur q :=
          ((isCayleyWalk_split gens _ ext' cur q hlast).mp hwalk_full).2.1
        have hnotmem : q ∉ (cur :: rest) := by
          intro hq
          rw [List.nodup_append] at hnd_full
          exact hnd_full.2.2 q (List.mem_reverse.mpr hq) q List.mem_cons_self rfl
        have hq_next : q ∈ ((gens.map (fun g => g cur)).eraseDups.filter (fun q => !(cur :: rest).contains q)) :=
          (mem_nexts_iff gens cur rest q).mpr ⟨hstep, hnotmem⟩
        have hnd' : (q :: cur :: rest).Nodup := List.nodup_cons.mpr ⟨hnotmem, hnd⟩
        have hrev' : (q :: cur :: rest).reverse = (cur :: rest).reverse ++ [q] := List.reverse_cons
        have hwalk' : IsCayleyWalk gens (q :: cur :: rest).reverse := by
          rw [hrev']
          exact (isCayleyWalk_append_singleton gens _ cur q hlast).mpr ⟨hwalk, hstep⟩
        refine ⟨q, hq_next, (ih q (cur :: rest) hnd' hwalk' ps).mpr ⟨ext', hlen', ?_, ?_, ?_⟩⟩
        · rw [hrev', List.append_assoc]; simpa using hps
        · rw [hrev', List.append_assoc]; simpa using hnd_full
        · rw [hrev', List.append_assoc]; simpa using hwalk_full

private theorem hamPathsGenAux_nodup (gens : List (Perm3 → Perm3)) :
    ∀ (fuel : Nat) (cur : Perm3) (rest : List Perm3),
      (cur :: rest).Nodup → IsCayleyWalk gens (cur :: rest).reverse →
      (hamPathsGenAux gens fuel (cur :: rest)).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; simp [hamPathsGenAux]
  | succ fuel ih =>
    intro cur rest hnd hwalk
    simp only [hamPathsGenAux]
    let nexts := (gens.map (fun g => g cur)).eraseDups.filter (fun q => !(cur :: rest).contains q)
    have hnexts_nd : nexts.Nodup := nodup_filter_list _ _ (nodup_eraseDups_perm3 _)
    have hlast : (cur :: rest).reverse.getLast? = some cur := by
      rw [List.reverse_cons, List.getLast?_concat]
    have hflat : ∀ (qs : List Perm3), qs.Nodup → (∀ q ∈ qs, q ∈ nexts) →
        (qs.flatMap (fun q => hamPathsGenAux gens fuel (q :: cur :: rest))).Nodup := by
      intro qs
      induction qs with
      | nil => intro _ _; simp
      | cons q qs ihq =>
        intro hqnd hqsub
        rw [List.nodup_cons] at hqnd
        rw [List.flatMap_cons, List.nodup_append]
        have hq_in := hqsub q List.mem_cons_self
        obtain ⟨hstep, hnotmem⟩ := (mem_nexts_iff gens cur rest q).mp hq_in
        have hnd' : (q :: cur :: rest).Nodup := List.nodup_cons.mpr ⟨hnotmem, hnd⟩
        have hrev' : (q :: cur :: rest).reverse = (cur :: rest).reverse ++ [q] := List.reverse_cons
        have hwalk' : IsCayleyWalk gens (q :: cur :: rest).reverse := by
          rw [hrev']; exact (isCayleyWalk_append_singleton gens _ cur q hlast).mpr ⟨hwalk, hstep⟩
        refine ⟨ih q (cur :: rest) hnd' hwalk',
                ihq hqnd.2 (fun q' hq' => hqsub q' (List.mem_cons_of_mem q hq')), ?_⟩
        intro ps1 hps1 ps2 hps2 heq
        subst heq
        rw [List.mem_flatMap] at hps2
        obtain ⟨q2, hq2_mem, hps2⟩ := hps2
        obtain ⟨hstep2, hnotmem2⟩ := (mem_nexts_iff gens cur rest q2).mp (hqsub q2 (List.mem_cons_of_mem q hq2_mem))
        have hnd2 : (q2 :: cur :: rest).Nodup := List.nodup_cons.mpr ⟨hnotmem2, hnd⟩
        have hrev2 : (q2 :: cur :: rest).reverse = (cur :: rest).reverse ++ [q2] := List.reverse_cons
        have hwalk2 : IsCayleyWalk gens (q2 :: cur :: rest).reverse := by
          rw [hrev2]; exact (isCayleyWalk_append_singleton gens _ cur q2 hlast).mpr ⟨hwalk, hstep2⟩
        obtain ⟨ext1, _, h1, _, _⟩ := (hamPathsGenAux_mem_iff gens fuel q (cur :: rest) hnd' hwalk' ps1).mp hps1
        obtain ⟨ext2, _, h2, _, _⟩ := (hamPathsGenAux_mem_iff gens fuel q2 (cur :: rest) hnd2 hwalk2 ps1).mp hps2
        rw [hrev', List.append_assoc] at h1
        rw [hrev2, List.append_assoc] at h2
        have hcat : (cur :: rest).reverse ++ q :: ext1 = (cur :: rest).reverse ++ q2 :: ext2 := by
          simpa using h1.symm.trans h2
        have htail := List.append_cancel_left hcat
        injection htail with hqeq _
        subst hqeq
        exact hqnd.1 hq2_mem
    exact hflat nexts hnexts_nd (fun _ h => h)

/-- **DFS Specification Theorem (Soundness, Completeness, No Duplicates):**
    `hamPathsGen gens` is a duplicate-free enumeration of *precisely* the 6-vertex simple walks
    `IsHamPathS3 gens` from `idPerm3`. When every generator in `gens` preserves `isPerm3`,
    `isHamPathS3_visits_all` certifies that every such path visits precisely the 6 elements of `S₃`. -/
theorem hamPathsGen_spec (gens : List (Perm3 → Perm3)) :
    (hamPathsGen gens).Nodup ∧ ∀ ps, ps ∈ hamPathsGen gens ↔ IsHamPathS3 gens ps := by
  have hnd0 : ([idPerm3] : List Perm3).Nodup := by simp
  have hwalk0 : IsCayleyWalk gens ([idPerm3] : List Perm3).reverse := by simp [IsCayleyWalk]
  refine ⟨hamPathsGenAux_nodup gens 5 idPerm3 [] hnd0 hwalk0, fun ps => ?_⟩
  rw [hamPathsGen, hamPathsGenAux_mem_iff gens 5 idPerm3 [] hnd0 hwalk0 ps]
  simp only [List.reverse_singleton, List.singleton_append, IsHamPathS3]
  constructor
  · rintro ⟨ext, hlen, rfl, hnd, hwalk⟩
    exact ⟨by simp [hlen], rfl, hnd, hwalk⟩
  · rintro ⟨hlen, hhead, hnd, hwalk⟩
    cases ps with
    | nil => simp at hhead
    | cons a ext =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨ext, by simp at hlen; omega, rfl, hnd, hwalk⟩

/-- **DFS Specification Theorem for Hamiltonian Cycles:**
    `hamCyclesGen gens` is a duplicate-free enumeration of *precisely* the Hamiltonian cycles
    `IsHamCycleS3 gens` from `idPerm3` in `Cay(S₃, gens)`. -/
theorem hamCyclesGen_spec (gens : List (Perm3 → Perm3)) :
    (hamCyclesGen gens).Nodup ∧ ∀ ps, ps ∈ hamCyclesGen gens ↔ IsHamCycleS3 gens ps := by
  obtain ⟨hnd, hmem⟩ := hamPathsGen_spec gens
  refine ⟨nodup_filter_list _ _ hnd, fun ps => ?_⟩
  unfold hamCyclesGen
  rw [List.mem_filter, hmem]
  unfold IsHamCycleS3
  constructor
  · rintro ⟨hp, hclose⟩
    cases hlast : ps.getLast? with
    | none => rw [hlast] at hclose; simp at hclose
    | some last =>
      rw [hlast] at hclose
      rw [List.any_eq_true] at hclose
      obtain ⟨g, hg, hgeq⟩ := hclose
      exact ⟨hp, last, rfl, g, hg, beq_iff_eq.mp hgeq⟩
  · rintro ⟨hp, last, hlast, g, hg, hgeq⟩
    refine ⟨hp, ?_⟩
    rw [hlast, List.any_eq_true]
    exact ⟨g, hg, beq_iff_eq.mpr hgeq⟩

/-- Exact characterization of `hamPathsD3`: the 3 blocks `A, B, C` come from the *exact* set of all
    Hamiltonian paths (and cycles) from `123` in `Cay(D₃, {rot, rev})`. -/
theorem hamPathsD3_spec :
    hamPathsD3.Nodup ∧
    (∀ ps, ps ∈ hamPathsD3 ↔ IsHamPathS3 [rot3, rev3] ps) ∧
    (∀ ps, ps ∈ hamPathsD3 ↔ IsHamCycleS3 [rot3, rev3] ps) := by
  have heq1 : hamPathsD3 = hamPathsGen [rot3, rev3] := by decide
  have heq2 : hamPathsD3 = hamCyclesGen [rot3, rev3] := by decide
  have ⟨hnd, hp⟩ := hamPathsGen_spec [rot3, rev3]
  have ⟨_, hc⟩ := hamCyclesGen_spec [rot3, rev3]
  exact ⟨heq1 ▸ hnd, fun ps => heq1 ▸ hp ps, fun ps => heq2 ▸ hc ps⟩

theorem rot3_preserves_perm3 (p : Perm3) (hp : isPerm3 p) : isPerm3 (rot3 p) := by
  rcases p with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp_all [isPerm3, rot3]

theorem rev3_preserves_perm3 (p : Perm3) (hp : isPerm3 p) : isPerm3 (rev3 p) := by
  rcases p with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp_all [isPerm3, rev3]

/-- Every path in `hamPathsD3` visits precisely the 6 permutations of `S₃`. -/
theorem hamPathsD3_visits_all_S3 {ps : List Perm3} (hps : ps ∈ hamPathsD3) :
    ∀ p : Perm3, isPerm3 p ↔ p ∈ ps := by
  have hp : IsHamPathS3 [rot3, rev3] ps := (hamPathsD3_spec.2.1 ps).mp hps
  have hpres : ∀ g ∈ ([rot3, rev3] : List (Perm3 → Perm3)), ∀ p, isPerm3 p → isPerm3 (g p) := by
    intro g hg p hpp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact rot3_preserves_perm3 p hpp
    · exact rev3_preserves_perm3 p hpp
  intro p
  refine ⟨isHamPathS3_visits_all [rot3, rev3] hpres hp p, ?_⟩
  exact isCayleyWalk_isPerm3 [rot3, rev3] hpres ps hp.2.2.2
    (fun a ha => by rw [hp.2.1] at ha; cases ha; simp [isPerm3, idPerm3]) p

/-! ### Factors and windows of x -/

/-- The length-L window of x starting at index i. -/
def window (i L : Nat) : List Sym :=
  (List.range L).map (fun t => seq (i + t))

theorem window_length (i L : Nat) : (window i L).length = L := by
  simp [window]

theorem window_getElem (i L t : Nat) (ht : t < L) :
    (window i L)[t]'(by rw [window_length]; exact ht) = seq (i + t) := by
  simp [window]

/-- Word w occurs at position i in x. -/
def OccursAt (w : List Sym) (i : Nat) : Prop :=
  window i w.length = w

/-- Word w is a factor (subword) of x. -/
def IsFactor (w : List Sym) : Prop :=
  ∃ i, OccursAt w i

theorem occursAt_iff (w : List Sym) (i : Nat) :
    OccursAt w i ↔ ∀ t (ht : t < w.length), seq (i + t) = w[t] := by
  unfold OccursAt
  constructor
  · intro h t ht
    have hget := congrArg (fun l => l[t]?) h
    simp [window, ht] at hget
    exact hget
  · intro h
    apply List.ext_getElem
    · simp [window]
    · intro t ht1 ht2
      simp [window]
      exact h t ht2

/-- Every aligned triple of x is a permutation of {1, 2, 3}. -/
theorem aligned_triple_perm (j : Nat) :
    let a := seq (3 * j)
    let b := seq (3 * j + 1)
    let c := seq (3 * j + 2)
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hchk : forAllNat 6 (fun t => forAllSym (fun s =>
      let a := col (3 * t) s
      let b := col (3 * t + 1) s
      let c := col (3 * t + 2) s
      a != b && b != c && a != c)) = true := by decide
  have ht := forAllNat_spec hchk (j % 6) (Nat.mod_lt j (by omega))
  have hs := forAllSym_spec ht (seq (j / 6))
  have hs0 : seq (3 * j) = col (3 * (j % 6)) (seq (j / 6)) := by
    have heq : 3 * j = 18 * (j / 6) + 3 * (j % 6) := by omega
    rw [heq]; exact seq_18 _ _ (by omega)
  have hs1 : seq (3 * j + 1) = col (3 * (j % 6) + 1) (seq (j / 6)) := by
    have heq : 3 * j + 1 = 18 * (j / 6) + (3 * (j % 6) + 1) := by omega
    rw [heq]; exact seq_18 _ _ (by omega)
  have hs2 : seq (3 * j + 2) = col (3 * (j % 6) + 2) (seq (j / 6)) := by
    have heq : 3 * j + 2 = 18 * (j / 6) + (3 * (j % 6) + 2) := by omega
    rw [heq]; exact seq_18 _ _ (by omega)
  simp only [hs0, hs1, hs2]
  simp only [Bool.and_eq_true, bne_iff_ne] at hs
  exact ⟨hs.1.1, hs.1.2, hs.2⟩

end DihedralSeq
