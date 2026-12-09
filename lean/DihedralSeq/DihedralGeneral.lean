/-
  DihedralSeq/DihedralGeneral.lean
  Section 9: The Dihedral Generalization D_n (n ≥ 3).

  Formalizes:
  1. Theorem 9.1: Exact classification of all Hamiltonian paths and cycles from
     12…n in Cay(D_n, {s, R}) for every n ≥ 3 (exact count n, every path closes,
     move words are the n cyclic shifts of (s^(n-1) R)^2).
  2. Exact closed-form column map colDn n r k and (2n²)-uniform fixed point seqDn
     for every n ≥ 3, agreeing with Basic.seq at n = 3.
  3. Universal properties for ALL n ≥ 3:
     - Block injectivity and exact `0, 1, ..., n-1` occurrence iff (2n²) ∣ i.
     - Aperiodicity (not eventually periodic).
     - Regular (2n²)-adic Toeplitz periodicity + exponential unfixed-density decay
       (≤ ((2n-1)/(2n))^k → 0) and height h = 1 (gcd(2n-1, 2n²) = 1).
     - Block H_0 is a palindrome of length 2n², H_0 H_0 gives a palindrome of length 4n²,
       and Θ_n-invariance of L(x_n).
     - Exact mod-(2n²) synchronization length = n² - n + 1 for all n ≥ 4
       (combining with n = 3 in SyncAndSymmetry gives exact sync length for all n ≥ 3!).
  4. Even vs. odd n dichotomy and the four unique properties of n = 3:
     - Exact constant column count: n + 2 (odd n) vs n + 4 (even n).
     - Exact permutation column count: n + 2 (odd n) vs 0 (even n).
     - Direct self-copy column exists iff n = 3.
     - Zero odd palindromes of length ≥ 3 AND exact longest palindrome = 4n² for ALL n ≥ 4!
     - Length 3n - 2 is NOT 1-balanced for any n ≥ 4 (unique to n = 3).
     - Universal critical exponent lower bound ce(x_n) ≥ (5n² - n - 2) / (2n² - 1)
       for all n ≥ 4 (while ce(x_3) = 239/102 < 40/17).
  5. Exact critical exponents for D_4 and D_5:
     - ce(x_4) = 74/31 (upper bound + tightness).
     - ce(x_5) = 118/49 (upper bound + tightness).
-/

import DihedralSeq.SyncAndSymmetry

namespace DihedralSeq

/-! ### Small pure-Lean arithmetic & control-flow helpers (zero Mathlib) -/

private theorem ite_true_of {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · rename_i hn; exact absurd h hn

private theorem ite_false_of {P : Prop} [Decidable P] {α : Type} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · rename_i hp; exact absurd hp h
  · rfl

private theorem two_nn_ge (n : Nat) (hn : n ≥ 3) : 2 * n * n ≥ 18 := by
  have h1 : 2 * 3 ≤ 2 * n := Nat.mul_le_mul_left 2 hn
  have h2 : (2 * 3) * 3 ≤ (2 * n) * n := Nat.mul_le_mul h1 hn
  omega

private theorem two_nn_ge4 (n : Nat) (hn : n ≥ 4) : 2 * n * n ≥ 32 := by
  have h1 : 2 * 4 ≤ 2 * n := Nat.mul_le_mul_left 2 hn
  have h2 : (2 * 4) * 4 ≤ (2 * n) * n := Nat.mul_le_mul h1 hn
  omega

private theorem nn_ge (n : Nat) (hn : n ≥ 3) : n * n ≥ 3 * n := by
  have := Nat.mul_le_mul_right n hn; omega

private theorem nn_ge4 (n : Nat) (hn : n ≥ 4) : n * n ≥ 4 * n := by
  have := Nat.mul_le_mul_right n hn; omega

private theorem n_dvd_two_nn (n : Nat) : n ∣ 2 * n * n :=
  ⟨2 * n, by rw [Nat.mul_comm n (2 * n)]⟩

private theorem two_nn_pos {n : Nat} (hn : n ≥ 3) : 0 < 2 * n * n := by
  have := two_nn_ge n hn; omega

private theorem div_n_lt_2n {n r : Nat} (hr : r < 2 * n * n) : r / n < 2 * n :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n (2 * n)]; exact hr)

private theorem two_nn_eq_nn_add_nn (n : Nat) : 2 * n * n = n * n + n * n := by
  rw [Nat.two_mul, Nat.add_mul]

private theorem sL_ge_n_add_3 {n : Nat} (hn : n ≥ 4) : n + 3 ≤ n * n - n + 1 := by
  have := nn_ge4 n hn; omega

/-! ### Part 1: Theorem 9.1 — Hamiltonian Paths and Cycles in Cay(D_n, {s, R}) -/

/-- Vertices of Cay(D_n, {s, R}):
    - `(false, a)` represents the cyclic rotation `s^a(0, 1, ..., n-1)` (in cycle C_0).
    - `(true, a)` represents the reflection `R(s^a(0, 1, ..., n-1))` (in cycle C_1). -/
abbrev VertDn (n : Nat) := Bool × Fin n

/-- Entry `j` (`0 ≤ j < n`) of the permutation at vertex `v` in `D_n`. -/
def vertEntry (n : Nat) (v : VertDn n) (j : Nat) : Nat :=
  if v.1 then (v.2.val + n - 1 - j) % n else (v.2.val + j) % n

/-- Generator `s` (left rotation of the permutation). -/
def stepS (n : Nat) (hn : n ≥ 3) (v : VertDn n) : VertDn n :=
  if v.1 then (true, ⟨(v.2.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩)
  else (false, ⟨(v.2.val + 1) % n, Nat.mod_lt _ (by omega)⟩)

/-- Generator `R` (reversal of the permutation). -/
def stepR (n : Nat) (v : VertDn n) : VertDn n :=
  (!v.1, v.2)

/-- Apply move `mv`: `false` = `s`, `true` = `R`. -/
def stepDn (n : Nat) (hn : n ≥ 3) (mv : Bool) (v : VertDn n) : VertDn n :=
  if mv then stepR n v else stepS n hn v

theorem vertEntry_stepS (n : Nat) (hn : n ≥ 3) (v : VertDn n) (j : Nat) (hj : j < n) :
    vertEntry n (stepS n hn v) j = vertEntry n v ((j + 1) % n) := by
  rcases v with ⟨b, ⟨a, ha⟩⟩
  cases b
  · simp only [stepS, vertEntry, Bool.false_eq_true, ↓reduceIte]
    by_cases hjn : j + 1 < n
    · rw [Nat.mod_eq_of_lt hjn]
      have h1 : ((a + 1) % n + j) % n = (a + 1 + j) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]; congr 1; omega
    · have hj1 : j + 1 = n := by omega
      rw [hj1, Nat.mod_self, Nat.add_zero]
      have h1 : ((a + 1) % n + j) % n = (a + 1 + j) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : a + 1 + j = a + n := by omega
      rw [h2, Nat.add_mod_right, Nat.add_zero]
  · simp only [stepS, vertEntry, ↓reduceIte]
    by_cases hjn : j + 1 < n
    · rw [Nat.mod_eq_of_lt hjn]
      have h1 : (a + n - 1) % n + n - 1 - j = (a + n - 1) % n + (n - 1 - j) := by omega
      have h2 : a + n - 1 - (j + 1) + n = (a + n - 1) + (n - 1 - j) := by omega
      rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← h2, Nat.add_mod_right]
    · have hj1 : j + 1 = n := by omega
      rw [hj1, Nat.mod_self]
      have h1 : (a + n - 1) % n + n - 1 - j = (a + n - 1) % n := by omega
      have h2 : a + n - 1 - 0 = a + n - 1 := by omega
      rw [h1, h2, Nat.mod_mod]

theorem vertEntry_stepR (n : Nat) (v : VertDn n) (j : Nat) (hj : j < n) :
    vertEntry n (stepR n v) j = vertEntry n v (n - 1 - j) := by
  rcases v with ⟨b, ⟨a, ha⟩⟩
  cases b <;> simp only [stepR, vertEntry, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · congr 1; omega
  · congr 1; omega

/-- Faithfulness of `VertDn n` as permutations of `{0, ..., n - 1}` for every `n ≥ 3`:
    distinct vertices in `D_n` yield distinct permutations (`vertEntry`). -/
theorem vertEntry_injective (n : Nat) (hn : n ≥ 3) (v1 v2 : VertDn n)
    (h : ∀ j < n, vertEntry n v1 j = vertEntry n v2 j) : v1 = v2 := by
  rcases v1 with ⟨b1, ⟨a1, ha1⟩⟩
  rcases v2 with ⟨b2, ⟨a2, ha2⟩⟩
  cases b1 <;> cases b2
  · have h0 := h 0 (by omega)
    simp only [vertEntry, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mod_eq_of_lt ha1,
      Nat.mod_eq_of_lt ha2] at h0
    subst h0; rfl
  · have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    simp only [vertEntry, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero,
      Nat.mod_eq_of_lt ha1] at h0 h1
    have hsum : (a1 + 1) % n = a2 := by
      rw [h0, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : a2 + n - 1 + 1 = a2 + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha2]
    rw [hsum] at h1
    have hsub2 : a2 + n - 1 - 1 = a2 + n - 2 := by omega
    rw [hsub2] at h1
    -- `a2 = (a2 + n - 2) % n` is impossible for `n ≥ 3`!
    by_cases hlt : a2 < 2
    · have : a2 + n - 2 < n := by omega
      rw [Nat.mod_eq_of_lt this] at h1; omega
    · have : a2 + n - 2 = (a2 - 2) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
  · have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    simp only [vertEntry, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero,
      Nat.mod_eq_of_lt ha2] at h0 h1
    have hsum : (a2 + 1) % n = a1 := by
      rw [← h0, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : a1 + n - 1 + 1 = a1 + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha1]
    rw [hsum] at h1
    have hsub2 : a1 + n - 1 - 1 = a1 + n - 2 := by omega
    rw [hsub2] at h1
    by_cases hlt : a1 < 2
    · have : a1 + n - 2 < n := by omega
      rw [Nat.mod_eq_of_lt this] at h1; omega
    · have : a1 + n - 2 = (a1 - 2) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
  · have hlast := h (n - 1) (by omega)
    simp only [vertEntry, ↓reduceIte] at hlast
    have e1 : a1 + n - 1 - (n - 1) = a1 := by omega
    have e2 : a2 + n - 1 - (n - 1) = a2 := by omega
    rw [e1, e2, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hlast
    subst hlast; rfl

/-- Start vertex `(false, 0)` corresponding to the identity permutation `0, 1, ..., n-1`. -/
def startVert (n : Nat) (hn : n ≥ 3) : VertDn n :=
  (false, ⟨0, by omega⟩)

/-- Vertex reached from `v` after applying a list of moves `ms`. -/
def walkEnd (n : Nat) (hn : n ≥ 3) : VertDn n → List Bool → VertDn n
  | v, [] => v
  | v, mv :: ms => walkEnd n hn (stepDn n hn mv v) ms

/-- Sequence of vertices visited starting from `v` along move list `ms`. -/
def walkVertsFrom (n : Nat) (hn : n ≥ 3) : VertDn n → List Bool → List (VertDn n)
  | v, [] => [v]
  | v, mv :: ms => v :: walkVertsFrom n hn (stepDn n hn mv v) ms

def walkVerts (n : Nat) (hn : n ≥ 3) (ms : List Bool) : List (VertDn n) :=
  walkVertsFrom n hn (startVert n hn) ms

theorem walkVertsFrom_length (n : Nat) (hn : n ≥ 3) (v : VertDn n) (ms : List Bool) :
    (walkVertsFrom n hn v ms).length = ms.length + 1 := by
  induction ms generalizing v with
  | nil => rfl
  | cons mv ms ih => simp [walkVertsFrom, ih]

/-- Distinct move lists produce distinct vertex walks (since `stepS` preserves coset while `stepR` flips it). -/
theorem walkVertsFrom_injective (n : Nat) (hn : n ≥ 3) (v : VertDn n) (ms1 ms2 : List Bool)
    (h : walkVertsFrom n hn v ms1 = walkVertsFrom n hn v ms2) : ms1 = ms2 := by
  induction ms1 generalizing v ms2 with
  | nil =>
    cases ms2 with
    | nil => rfl
    | cons m2 t2 =>
      exfalso
      have hl := congrArg List.length h
      simp [walkVertsFrom_length] at hl
  | cons m1 t1 ih =>
    cases ms2 with
    | nil =>
      exfalso
      have hl := congrArg List.length h
      simp [walkVertsFrom_length] at hl
    | cons m2 t2 =>
      simp only [walkVertsFrom, List.cons.injEq] at h
      have hhd : stepDn n hn m1 v = stepDn n hn m2 v := by
        cases t1 <;> cases t2 <;> simp [walkVertsFrom] at h
        · exact h
        · exact h.1
        · exact h.1
        · exact h.1
      have hm : m1 = m2 := by
        cases m1 <;> cases m2
        · rfl
        · exfalso
          have hf := congrArg Prod.fst hhd
          rcases v with ⟨b, a⟩
          cases b <;> simp [stepDn, stepS, stepR] at hf
        · exfalso
          have hf := congrArg Prod.fst hhd
          rcases v with ⟨b, a⟩
          cases b <;> simp [stepDn, stepS, stepR] at hf
        · rfl
      subst hm
      congr 1
      exact ih (stepDn n hn m1 v) t2 h.2

theorem walkVerts_injective (n : Nat) (hn : n ≥ 3) (ms1 ms2 : List Bool)
    (h : walkVerts n hn ms1 = walkVerts n hn ms2) : ms1 = ms2 :=
  walkVertsFrom_injective n hn (startVert n hn) ms1 ms2 h

theorem walkVertsFrom_append (n : Nat) (hn : n ≥ 3) (v : VertDn n) (ms1 ms2 : List Bool) :
    walkVertsFrom n hn v (ms1 ++ ms2) =
      (walkVertsFrom n hn v ms1).dropLast ++ walkVertsFrom n hn (walkEnd n hn v ms1) ms2 := by
  induction ms1 generalizing v with
  | nil => simp [walkVertsFrom, walkEnd]
  | cons mv ms1 ih =>
    simp only [List.cons_append, walkVertsFrom, walkEnd]
    have hne : walkVertsFrom n hn (stepDn n hn mv v) ms1 ≠ [] := by
      cases ms1 <;> simp [walkVertsFrom]
    rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ih]

theorem walkEnd_append (n : Nat) (hn : n ≥ 3) (v : VertDn n) (ms1 ms2 : List Bool) :
    walkEnd n hn v (ms1 ++ ms2) = walkEnd n hn (walkEnd n hn v ms1) ms2 := by
  induction ms1 generalizing v with
  | nil => rfl
  | cons mv ms1 ih => simp [walkEnd, ih]

theorem walkVertsFrom_append_cons (n : Nat) (hn : n ≥ 3) (v : VertDn n)
    (ms1 : List Bool) (mv : Bool) (ms2 : List Bool) :
    walkVertsFrom n hn v (ms1 ++ mv :: ms2) =
      walkVertsFrom n hn v ms1 ++ walkVertsFrom n hn (stepDn n hn mv (walkEnd n hn v ms1)) ms2 := by
  induction ms1 generalizing v with
  | nil => rfl
  | cons m1 tl ih => simp only [List.cons_append, walkVertsFrom, walkEnd, ih]

theorem walkEnd_replicate_s_false (n : Nat) (hn : n ≥ 3) (a m : Nat) (ha : a < n) :
    walkEnd n hn (false, ⟨a, ha⟩) (List.replicate m false) =
      (false, ⟨(a + m) % n, Nat.mod_lt _ (by omega)⟩) := by
  induction m generalizing a with
  | zero =>
    simp only [List.replicate_zero, walkEnd, Nat.add_zero, Nat.mod_eq_of_lt ha]
  | succ m ih =>
    simp only [List.replicate_succ, walkEnd, stepDn, stepS, Bool.false_eq_true, ↓reduceIte]
    rw [ih ((a + 1) % n) (Nat.mod_lt _ (by omega))]
    congr 1; apply Fin.ext; dsimp
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega

theorem walkEnd_replicate_s_true (n : Nat) (hn : n ≥ 3) (a m : Nat) (ha : a < n) (hm : m ≤ n) :
    walkEnd n hn (true, ⟨a, ha⟩) (List.replicate m false) =
      (true, ⟨(a + n - m) % n, Nat.mod_lt _ (by omega)⟩) := by
  induction m generalizing a with
  | zero =>
    simp only [List.replicate_zero, walkEnd, Nat.sub_zero]
    congr 1; apply Fin.ext; dsimp
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  | succ m ih =>
    simp only [List.replicate_succ, walkEnd, stepDn, stepS, Bool.false_eq_true, ↓reduceIte]
    rw [ih ((a + n - 1) % n) (Nat.mod_lt _ (by omega)) (by omega)]
    congr 1; apply Fin.ext; dsimp
    have h1 : (a + n - 1) % n + n - m = (a + n - 1) % n + (n - m) := by omega
    have h2 : a + n - (m + 1) + n = (a + n - 1) + (n - m) := by omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← h2, Nat.add_mod_right]

theorem mem_walkVertsFrom_replicate_false (n : Nat) (hn : n ≥ 3) (a m : Nat) (ha : a < n) :
    ∀ x, x ∈ walkVertsFrom n hn (false, ⟨a, ha⟩) (List.replicate m false) ↔
      ∃ i ≤ m, x = (false, ⟨(a + i) % n, Nat.mod_lt _ (by omega)⟩) := by
  induction m generalizing a with
  | zero =>
    intro x; simp only [List.replicate_zero, walkVertsFrom, List.mem_singleton]
    constructor
    · intro hx; exact ⟨0, Nat.le_refl 0, by rw [hx]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt ha]⟩
    · rintro ⟨i, hi, rfl⟩; have : i = 0 := by omega
      subst this; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt ha]
  | succ m ih =>
    intro x
    simp only [List.replicate_succ, walkVertsFrom, List.mem_cons, stepDn, stepS,
      Bool.false_eq_true, ↓reduceIte]
    rw [ih ((a + 1) % n) (Nat.mod_lt _ (by omega))]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by omega, by congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt ha]⟩
      · refine ⟨i + 1, by omega, ?_⟩
        congr 1; apply Fin.ext; dsimp
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => left; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt ha]
      | succ i =>
        right; refine ⟨i, by omega, ?_⟩
        congr 1; apply Fin.ext; dsimp
        have h1 : ((a + 1) % n + i) % n = (a + 1 + i) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]; congr 1; omega

theorem mem_walkVertsFrom_replicate_true (n : Nat) (hn : n ≥ 3) (a m : Nat) (ha : a < n)
    (hm : m ≤ n) :
    ∀ x, x ∈ walkVertsFrom n hn (true, ⟨a, ha⟩) (List.replicate m false) ↔
      ∃ i ≤ m, x = (true, ⟨(a + n - i) % n, Nat.mod_lt _ (by omega)⟩) := by
  induction m generalizing a with
  | zero =>
    intro x; simp only [List.replicate_zero, walkVertsFrom, List.mem_singleton]
    constructor
    · intro hx; refine ⟨0, Nat.le_refl 0, ?_⟩
      rw [hx]; congr 1; apply Fin.ext; dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · rintro ⟨i, hi, rfl⟩; have : i = 0 := by omega
      subst this; congr 1; apply Fin.ext; dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  | succ m ih =>
    intro x
    simp only [List.replicate_succ, walkVertsFrom, List.mem_cons, stepDn, stepS,
      Bool.false_eq_true, ↓reduceIte]
    rw [ih ((a + n - 1) % n) (Nat.mod_lt _ (by omega)) (by omega)]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by omega, by congr 1; apply Fin.ext; dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]⟩
      · refine ⟨i + 1, by omega, ?_⟩
        congr 1; apply Fin.ext; dsimp
        have h1 : (a + n - 1) % n + n - i = (a + n - 1) % n + (n - i) := by omega
        have h2 : a + n - (i + 1) + n = (a + n - 1) + (n - i) := by omega
        rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← h2, Nat.add_mod_right]
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => left; congr 1; apply Fin.ext; dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      | succ i =>
        right; refine ⟨i, by omega, ?_⟩
        congr 1; apply Fin.ext; dsimp
        have h1 : (a + n - 1) % n + n - i = (a + n - 1) % n + (n - i) := by omega
        have h2 : a + n - (i + 1) + n = (a + n - 1) + (n - i) := by omega
        rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← h2, Nat.add_mod_right]

theorem nodup_walkVertsFrom_replicate_false (n : Nat) (hn : n ≥ 3) (a m : Nat) (ha : a < n)
    (hm : m < n) :
    (walkVertsFrom n hn (false, ⟨a, ha⟩) (List.replicate m false)).Nodup := by
  induction m generalizing a with
  | zero => simp [walkVertsFrom]
  | succ m ih =>
    simp only [List.replicate_succ, walkVertsFrom, stepDn, stepS, Bool.false_eq_true, ↓reduceIte,
      List.nodup_cons]
    refine ⟨?_, ih ((a + 1) % n) (Nat.mod_lt _ (by omega)) (by omega)⟩
    intro hmem
    rw [mem_walkVertsFrom_replicate_false] at hmem
    obtain ⟨i, hi, heq⟩ := hmem
    have hval := congrArg (fun x : VertDn n => x.2.val) heq
    dsimp at hval
    have hmod : ((a + 1) % n + i) % n = (a + 1 + i) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod] at hval
    by_cases hlt : a + 1 + i < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hsub : a + 1 + i - n < n := by omega
      have h2 : (a + 1 + i) % n = a + 1 + i - n := by
        have hw : a + 1 + i = (a + 1 + i - n) + n := by omega
        conv => lhs; rw [hw]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      rw [h2] at hval; omega

theorem nodup_walkVertsFrom_replicate_true (n : Nat) (hn : n ≥ 3) (a m : Nat) (ha : a < n)
    (hm : m < n) :
    (walkVertsFrom n hn (true, ⟨a, ha⟩) (List.replicate m false)).Nodup := by
  induction m generalizing a with
  | zero => simp [walkVertsFrom]
  | succ m ih =>
    simp only [List.replicate_succ, walkVertsFrom, stepDn, stepS, Bool.false_eq_true, ↓reduceIte,
      List.nodup_cons]
    refine ⟨?_, ih ((a + n - 1) % n) (Nat.mod_lt _ (by omega)) (by omega)⟩
    intro hmem
    rw [mem_walkVertsFrom_replicate_true _ _ _ _ _ (by omega)] at hmem
    obtain ⟨i, hi, heq⟩ := hmem
    have hval := congrArg (fun x : VertDn n => x.2.val) heq
    dsimp at hval
    have h1 : (a + n - 1) % n + n - i = (a + n - 1) % n + (n - i) := by omega
    have h2 : a + n - (i + 1) + n = (a + n - 1) + (n - i) := by omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← h2, Nat.add_mod_right] at hval
    by_cases hlt : a + n - (i + 1) < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hsub : a + n - (i + 1) - n < n := by omega
      have h3 : (a + n - (i + 1)) % n = a + n - (i + 1) - n := by
        have hw : a + n - (i + 1) = (a + n - (i + 1) - n) + n := by omega
        conv => lhs; rw [hw]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      rw [h3] at hval; omega

/-- Helper: splitting any `ms : List Bool` at its first `true` (first `R` move). -/
def countLeadingFalse : List Bool → Nat
  | [] => 0
  | false :: rest => countLeadingFalse rest + 1
  | true :: _ => 0

theorem split_first_true (ms : List Bool) :
    ms = List.replicate (countLeadingFalse ms) false ∨
      ∃ rest, ms = List.replicate (countLeadingFalse ms) false ++ true :: rest := by
  induction ms with
  | nil => left; rfl
  | cons b tl ih =>
    cases b
    · rcases ih with h | ⟨rest, h⟩
      · left; simp only [countLeadingFalse, List.replicate_succ]; exact congrArg (false :: ·) h
      · right; refine ⟨rest, ?_⟩
        simp only [countLeadingFalse, List.replicate_succ, List.cons_append]
        exact congrArg (false :: ·) h
    · right; exact ⟨tl, rfl⟩

/-- Helper: in any walk from `(false, c)` with `c < n` that avoids all `(true, x)` for
    `c ≤ x < n` and avoids `(false, 0)` (when `c > 0`), the path is trapped on
    `(false, c) → (false, c+1) → ... → (false, n-1)`, so `ms = List.replicate ms.length false`
    and `ms.length ≤ n - 1 - c`. -/
theorem trapped_on_C0 (n : Nat) (hn : n ≥ 3) (c : Nat) (hc : 0 < c) (hcn : c < n)
    (ms : List Bool)
    (hnodup : (walkVertsFrom n hn (false, ⟨c, hcn⟩) ms).Nodup)
    (hno0 : (false, ⟨0, by omega⟩) ∉ walkVertsFrom n hn (false, ⟨c, hcn⟩) ms)
    (hnoC1 : ∀ x (hx : x < n), c ≤ x → (true, ⟨x, hx⟩) ∉ walkVertsFrom n hn (false, ⟨c, hcn⟩) ms) :
    ms = List.replicate ms.length false ∧ ms.length ≤ n - 1 - c := by
  induction ms generalizing c with
  | nil => exact ⟨rfl, by simp⟩
  | cons mv tl ih =>
    cases mv
    · -- mv = false (move s: (false, c) → (false, (c+1) % n))
      simp only [walkVertsFrom, stepDn, stepS, Bool.false_eq_true, ↓reduceIte, List.nodup_cons,
        List.mem_cons, not_or] at hnodup hno0 hnoC1
      by_cases hlast : c + 1 = n
      · -- (c + 1) % n = 0, contradicting hno0!
        exfalso
        have hzero : ((c + 1) % n) = 0 := by rw [hlast, Nat.mod_self]
        have hmem : (false, (⟨(c + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) ∈
            walkVertsFrom n hn (false, ⟨(c + 1) % n, Nat.mod_lt _ (by omega)⟩) tl := by
          cases tl <;> simp [walkVertsFrom]
        have heq : (false, (⟨(c + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) =
            (false, (⟨0, by omega⟩ : Fin n)) := by
          congr 1; apply Fin.ext; exact hzero
        have hmem' : (false, (⟨0, by omega⟩ : Fin n)) ∈
            walkVertsFrom n hn (false, ⟨(c + 1) % n, Nat.mod_lt _ (by omega)⟩) tl := by
          rw [← heq]; exact hmem
        exact hno0.2 hmem'
      · have hc1 : c + 1 < n := by omega
        have hmod : (c + 1) % n = c + 1 := Nat.mod_eq_of_lt hc1
        have hcast : (false, (⟨(c + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) =
            (false, (⟨c + 1, hc1⟩ : Fin n)) := by
          congr 1; apply Fin.ext; exact hmod
        rw [hcast] at hnodup hno0 hnoC1
        have ⟨htl, hlen⟩ := ih (c + 1) (by omega) hc1 hnodup.2 hno0.2 (fun x hx hcx => (hnoC1 x hx (by omega)).2)
        refine ⟨?_, by simp; omega⟩
        simp only [List.length_cons, List.replicate_succ]
        exact congrArg (false :: ·) htl
    · -- mv = true (move R: (false, c) → (true, c)), forbidden by hnoC1!
      exfalso
      simp only [walkVertsFrom, stepDn, stepR, Bool.not_false, ↓reduceIte] at hnoC1
      have hmem : (true, ⟨c, hcn⟩) ∈ walkVertsFrom n hn (true, ⟨c, hcn⟩) tl := by
        cases tl <;> simp [walkVertsFrom]
      exact hnoC1 c hcn (Nat.le_refl c) (List.mem_cons_of_mem _ hmem)

/-- A move list `ms` of length `2*n - 1` is a Hamiltonian path from `(false, 0)` in `Cay(D_n, {s, R})`. -/
def IsHamPathDn (n : Nat) (hn : n ≥ 3) (ms : List Bool) : Prop :=
  ms.length = 2 * n - 1 ∧ (walkVerts n hn ms).Nodup

/-- Canonical Hamiltonian path move words (length `2*n - 1`), indexed by `a ∈ {0, ..., n - 1}`
    (the number of initial `s`-moves before the first `R`, corresponding to `k = n - a` in §9). -/
def canonPathMoves (n a : Nat) : List Bool :=
  if a = n - 1 then
    List.replicate (n - 1) false ++ [true] ++ List.replicate (n - 1) false
  else
    List.replicate a false ++ [true] ++ List.replicate (n - 1) false ++ [true] ++
      List.replicate (n - 2 - a) false

/-- Closing move of the canonical Hamiltonian path `canonPathMoves n a` (`R` if `a = n - 1`, else `s`). -/
def canonCloseMove (n a : Nat) : Bool :=
  a == n - 1

theorem canonPathMoves_length (n a : Nat) (hn : n ≥ 3) (ha : a < n) :
    (canonPathMoves n a).length = 2 * n - 1 := by
  unfold canonPathMoves
  split <;> simp <;> omega

theorem canonPathMoves_isHamPath (n a : Nat) (hn : n ≥ 3) (ha : a < n) :
    IsHamPathDn n hn (canonPathMoves n a) := by
  refine ⟨canonPathMoves_length n a hn ha, ?_⟩
  unfold walkVerts canonPathMoves
  split
  · rename_i heq
    have hsplit : List.replicate (n - 1) false ++ [true] ++ List.replicate (n - 1) false =
        List.replicate (n - 1) false ++ true :: List.replicate (n - 1) false := by simp
    rw [hsplit, walkVertsFrom_append_cons]
    have hend : walkEnd n hn (startVert n hn) (List.replicate (n - 1) false) =
        (false, ⟨n - 1, by omega⟩) := by
      unfold startVert
      rw [walkEnd_replicate_s_false n hn 0 (n - 1) (by omega)]
      congr 1; apply Fin.ext; dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hend]
    simp only [stepDn, stepR, Bool.not_false, ↓reduceIte]
    rw [List.nodup_append]
    refine ⟨nodup_walkVertsFrom_replicate_false n hn 0 (n - 1) (by omega) (by omega),
            nodup_walkVertsFrom_replicate_true n hn (n - 1) (n - 1) (by omega) (by omega), ?_⟩
    intro x hx y hy hxy
    unfold startVert at hx
    rw [mem_walkVertsFrom_replicate_false] at hx
    rw [mem_walkVertsFrom_replicate_true _ _ _ _ _ (by omega)] at hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    cases hxy
  · rename_i hne
    have ha1 : a < n - 1 := by omega
    have hsplit : List.replicate a false ++ [true] ++ List.replicate (n - 1) false ++ [true] ++
        List.replicate (n - 2 - a) false =
        (List.replicate a false ++ true :: List.replicate (n - 1) false) ++
          true :: List.replicate (n - 2 - a) false := by simp [List.append_assoc]
    rw [hsplit, walkVertsFrom_append_cons, walkVertsFrom_append_cons]
    have hend1 : walkEnd n hn (startVert n hn) (List.replicate a false) = (false, ⟨a, ha⟩) := by
      unfold startVert
      rw [walkEnd_replicate_s_false n hn 0 a (by omega)]
      congr 1; apply Fin.ext; dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt ha]
    have hend2 : walkEnd n hn (startVert n hn) (List.replicate a false ++ true :: List.replicate (n - 1) false) =
        (true, ⟨a + 1, by omega⟩) := by
      rw [walkEnd_append, hend1]
      simp only [walkEnd, stepDn, stepR, Bool.not_false, ↓reduceIte]
      rw [walkEnd_replicate_s_true n hn a (n - 1) ha (by omega)]
      congr 1; apply Fin.ext; dsimp
      have : a + n - (n - 1) = a + 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hend1, hend2]
    simp only [stepDn, stepR, Bool.not_false, Bool.not_true, ↓reduceIte]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨nodup_walkVertsFrom_replicate_false n hn 0 a (by omega) ha,
             nodup_walkVertsFrom_replicate_true n hn a (n - 1) ha (by omega), ?_⟩,
            nodup_walkVertsFrom_replicate_false n hn (a + 1) (n - 2 - a) (by omega) (by omega), ?_⟩
    · intro x hx y hy hxy
      unfold startVert at hx
      rw [mem_walkVertsFrom_replicate_false] at hx
      rw [mem_walkVertsFrom_replicate_true _ _ _ _ _ (by omega)] at hy
      obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy; cases hxy
    · intro x hx y hy hxy
      rw [mem_walkVertsFrom_replicate_false] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      rw [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · unfold startVert at hx1
        rw [mem_walkVertsFrom_replicate_false] at hx1
        obtain ⟨i, hi, heq⟩ := hx1
        rw [hxy] at heq
        have hval := congrArg (fun v : VertDn n => v.2.val) heq
        dsimp at hval
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · rw [mem_walkVertsFrom_replicate_true _ _ _ _ _ (by omega)] at hx2
        obtain ⟨_, _, heq⟩ := hx2
        rw [hxy] at heq
        have hft : false = true := congrArg Prod.fst heq
        cases hft

theorem canonPathMoves_closes (n a : Nat) (hn : n ≥ 3) (ha : a < n) :
    stepDn n hn (canonCloseMove n a) (walkEnd n hn (startVert n hn) (canonPathMoves n a)) =
      startVert n hn := by
  unfold canonPathMoves canonCloseMove
  split
  · rename_i heq
    have hbeq : (a == n - 1) = true := by simp [heq]
    rw [hbeq, walkEnd_append, walkEnd_append]
    unfold startVert
    rw [walkEnd_replicate_s_false n hn 0 (n - 1) (by omega)]
    have h0 : (0 + (n - 1)) % n = n - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    simp only [walkEnd, stepDn, stepR, Bool.not_false, ↓reduceIte]
    rw [walkEnd_replicate_s_true n hn ((0 + (n - 1)) % n) (n - 1) (Nat.mod_lt _ (by omega)) (by omega)]
    simp only [Bool.not_true]
    congr 1; apply Fin.ext; dsimp
    rw [h0]
    have : n - 1 + n - (n - 1) = n := by omega
    rw [this, Nat.mod_self]
  · rename_i hne
    have hbeq : (a == n - 1) = false := by simp [hne]
    rw [hbeq, walkEnd_append, walkEnd_append, walkEnd_append, walkEnd_append]
    unfold startVert
    rw [walkEnd_replicate_s_false n hn 0 a (by omega)]
    simp only [walkEnd, stepDn, stepR, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [walkEnd_replicate_s_true n hn ((0 + a) % n) (n - 1) (Nat.mod_lt _ (by omega)) (by omega)]
    simp only [Bool.not_true]
    rw [walkEnd_replicate_s_false n hn (((0 + a) % n + n - (n - 1)) % n) (n - 2 - a) (Nat.mod_lt _ (by omega))]
    simp only [stepS, Bool.false_eq_true, ↓reduceIte]
    congr 1; apply Fin.ext; dsimp
    have h1 : (0 + a) % n = a := by rw [Nat.zero_add, Nat.mod_eq_of_lt ha]
    have h2 : (a + n - (n - 1)) % n = a + 1 := by
      have : a + n - (n - 1) = a + 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    have h3 : (a + 1 + (n - 2 - a)) % n = n - 1 := by
      have : a + 1 + (n - 2 - a) = n - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [h3]
    have h4 : n - 1 + 1 = n := by omega
    rw [h4, Nat.mod_self]

/-- **Theorem 9.1 (Classification of Hamiltonian Paths in Cay(D_n, {s, R}))**:
    For every `n ≥ 3`, a move list `ms` of length `2*n - 1` is a Hamiltonian path from `12…n`
    in `Cay(D_n, {s, R})` if and only if `ms = canonPathMoves n a` for some `a < n`. -/
theorem isHamPathDn_iff (n : Nat) (hn : n ≥ 3) (ms : List Bool) :
    IsHamPathDn n hn ms ↔ ∃ a < n, ms = canonPathMoves n a := by
  constructor
  · rintro ⟨hlen, hnodup⟩
    let a := countLeadingFalse ms
    rcases split_first_true ms with hnoR | ⟨rest1, hms1⟩
    · exfalso
      rw [hnoR] at hlen hnodup
      have ha_eq : a = 2 * n - 1 := by simp at hlen; exact hlen
      change (walkVerts n hn (List.replicate a false)).Nodup at hnodup
      rw [ha_eq] at hnodup
      unfold walkVerts at hnodup
      have hstep : 2 * n - 1 = (2 * n - 2) + 1 := by omega
      rw [hstep, List.replicate_succ, walkVertsFrom, List.nodup_cons] at hnodup
      apply hnodup.1
      simp only [stepDn, stepS, startVert, Bool.false_eq_true, ↓reduceIte]
      rw [mem_walkVertsFrom_replicate_false]
      refine ⟨n - 1, by omega, ?_⟩
      congr 1; apply Fin.ext; dsimp
      have h1 : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : 1 + (n - 1) = n := by omega
      rw [this, Nat.mod_self]
    · have ha_lt : a < n := by
        apply Classical.byContradiction; intro hge
        have hle : n ≤ a := by omega
        have hms_rw : ms = false :: (List.replicate (a - 1) false ++ true :: rest1) := by
          rw [hms1]
          have : a = (a - 1) + 1 := by omega
          conv => lhs; change List.replicate a false ++ true :: rest1; rw [this, List.replicate_succ, List.cons_append]
        unfold walkVerts at hnodup
        rw [hms_rw, walkVertsFrom, List.nodup_cons] at hnodup
        apply hnodup.1
        simp only [stepDn, stepS, startVert, Bool.false_eq_true, ↓reduceIte]
        rw [walkVertsFrom_append_cons, List.mem_append]
        left
        rw [mem_walkVertsFrom_replicate_false]
        refine ⟨n - 1, by omega, ?_⟩
        congr 1; apply Fin.ext; dsimp
        have h1 : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have : 1 + (n - 1) = n := by omega
        rw [this, Nat.mod_self]
      have hend_a : walkEnd n hn (startVert n hn) (List.replicate a false) = (false, ⟨a, ha_lt⟩) := by
        unfold startVert
        rw [walkEnd_replicate_s_false n hn 0 a (by omega)]
        congr 1; apply Fin.ext; dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt ha_lt]
      let b := countLeadingFalse rest1
      have hrep_add : ∀ k1 k2, List.replicate (k1 + k2) false =
          List.replicate k1 false ++ List.replicate k2 false := by
        intro k1 k2
        induction k1 with
        | zero => simp
        | succ k1 ih => simp only [Nat.succ_add, List.replicate_succ, List.cons_append, ih]
      rcases split_first_true rest1 with hnoR2 | ⟨rest2, hrest1⟩
      · have hb_eq : b = 2 * n - 2 - a := by
          rw [hms1, hnoR2] at hlen; simp at hlen; omega
        have hb_lt : b < n := by
          apply Classical.byContradiction; intro hge
          have hle : n ≤ b := by omega
          unfold walkVerts at hnodup
          rw [hms1, hnoR2, walkVertsFrom_append_cons, hend_a] at hnodup
          simp only [stepDn, stepR, Bool.not_false, ↓reduceIte] at hnodup
          rw [List.nodup_append] at hnodup
          have hC1 := hnodup.2.1
          have hb_pos : b = (b - 1) + 1 := by omega
          change (walkVertsFrom n hn (true, ⟨a, ha_lt⟩) (List.replicate b false)).Nodup at hC1
          rw [hb_pos, List.replicate_succ, walkVertsFrom, List.nodup_cons] at hC1
          apply hC1.1
          simp only [stepDn, stepS, Bool.false_eq_true, ↓reduceIte]
          have hsplit_b : List.replicate (b - 1) false =
              List.replicate (n - 1) false ++ List.replicate (b - n) false := by
            rw [← hrep_add]; congr 1; omega
          rw [hsplit_b, walkVertsFrom_append, List.mem_append]; right
          have hend_n1 : walkEnd n hn (true, ⟨(a + n - 1) % n, Nat.mod_lt _ (by omega)⟩)
              (List.replicate (n - 1) false) = (true, ⟨a, ha_lt⟩) := by
            rw [walkEnd_replicate_s_true n hn ((a + n - 1) % n) (n - 1) (Nat.mod_lt _ (by omega)) (by omega)]
            congr 1; apply Fin.ext; dsimp
            have h1 : (a + n - 1) % n + n - (n - 1) = (a + n - 1) % n + 1 := by omega
            rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h2 : a + n - 1 + 1 = a + n := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
          rw [hend_n1]
          cases h : List.replicate (b - n) false <;> simp [walkVertsFrom]
        have ha_eq : a = n - 1 := by omega
        have hb_eq' : b = n - 1 := by omega
        refine ⟨a, ha_lt, ?_⟩
        rw [hms1, hnoR2]
        change List.replicate a false ++ true :: List.replicate b false = canonPathMoves n a
        rw [hb_eq']
        unfold canonPathMoves
        simp [ha_eq]
      · have hb_lt : b < n := by
          apply Classical.byContradiction; intro hge
          have hle : n ≤ b := by omega
          unfold walkVerts at hnodup
          rw [hms1, hrest1, walkVertsFrom_append_cons, hend_a] at hnodup
          simp only [stepDn, stepR, Bool.not_false, ↓reduceIte] at hnodup
          rw [List.nodup_append] at hnodup
          have hC1 := hnodup.2.1
          rw [walkVertsFrom_append_cons, List.nodup_append] at hC1
          have hC1a := hC1.1
          have hb_pos : b = (b - 1) + 1 := by omega
          change (walkVertsFrom n hn (true, ⟨a, ha_lt⟩) (List.replicate b false)).Nodup at hC1a
          rw [hb_pos, List.replicate_succ, walkVertsFrom, List.nodup_cons] at hC1a
          apply hC1a.1
          simp only [stepDn, stepS, Bool.false_eq_true, ↓reduceIte]
          have hsplit_b : List.replicate (b - 1) false =
              List.replicate (n - 1) false ++ List.replicate (b - n) false := by
            rw [← hrep_add]; congr 1; omega
          rw [hsplit_b, walkVertsFrom_append, List.mem_append]; right
          have hend_n1 : walkEnd n hn (true, ⟨(a + n - 1) % n, Nat.mod_lt _ (by omega)⟩)
              (List.replicate (n - 1) false) = (true, ⟨a, ha_lt⟩) := by
            rw [walkEnd_replicate_s_true n hn ((a + n - 1) % n) (n - 1) (Nat.mod_lt _ (by omega)) (by omega)]
            congr 1; apply Fin.ext; dsimp
            have h1 : (a + n - 1) % n + n - (n - 1) = (a + n - 1) % n + 1 := by omega
            rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h2 : a + n - 1 + 1 = a + n := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
          rw [hend_n1]
          cases h : List.replicate (b - n) false <;> simp [walkVertsFrom]
        unfold walkVerts at hnodup
        rw [hms1, hrest1, walkVertsFrom_append_cons, hend_a] at hnodup
        simp only [stepDn, stepR, Bool.not_false, ↓reduceIte] at hnodup
        rw [walkVertsFrom_append_cons] at hnodup
        have hend_b : walkEnd n hn (true, ⟨a, ha_lt⟩) (List.replicate b false) =
            (true, ⟨(a + n - b) % n, Nat.mod_lt _ (by omega)⟩) :=
          walkEnd_replicate_s_true n hn a b ha_lt (by omega)
        change (walkVertsFrom n hn (startVert n hn) (List.replicate a false) ++
          (walkVertsFrom n hn (true, ⟨a, ha_lt⟩) (List.replicate b false) ++
           walkVertsFrom n hn (stepDn n hn true (walkEnd n hn (true, ⟨a, ha_lt⟩) (List.replicate b false))) rest2)).Nodup at hnodup
        rw [hend_b] at hnodup
        simp only [stepDn, stepR, Bool.not_true, ↓reduceIte] at hnodup
        let c := (a + n - b) % n
        have hcn : c < n := Nat.mod_lt _ (by omega)
        rw [List.nodup_append, List.nodup_append] at hnodup
        have hP3_nodup : (walkVertsFrom n hn (false, ⟨c, hcn⟩) rest2).Nodup := hnodup.2.1.2.1
        have hP1_P3 : ∀ x ∈ walkVertsFrom n hn (startVert n hn) (List.replicate a false),
            ∀ y ∈ walkVertsFrom n hn (false, ⟨c, hcn⟩) rest2, x ≠ y := by
          intro x hx y hy; exact hnodup.2.2 x hx y (List.mem_append_right _ hy)
        have hP2_P3 : ∀ x ∈ walkVertsFrom n hn (true, ⟨a, ha_lt⟩) (List.replicate b false),
            ∀ y ∈ walkVertsFrom n hn (false, ⟨c, hcn⟩) rest2, x ≠ y := hnodup.2.1.2.2
        have hc_mem_P3 : (false, (⟨c, hcn⟩ : Fin n)) ∈ walkVertsFrom n hn (false, ⟨c, hcn⟩) rest2 := by
          cases rest2 <;> simp [walkVertsFrom]
        have hc_gt_a : a < c := by
          apply Classical.byContradiction; intro hle
          have hca : c ≤ a := by omega
          have hc_in_P1 : (false, (⟨c, hcn⟩ : Fin n)) ∈
              walkVertsFrom n hn (startVert n hn) (List.replicate a false) := by
            unfold startVert; rw [mem_walkVertsFrom_replicate_false]
            refine ⟨c, hca, ?_⟩
            congr 1; apply Fin.ext; dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt hcn]
          exact hP1_P3 _ hc_in_P1 _ hc_mem_P3 rfl
        have hb_gt_a : a < b := by
          apply Classical.byContradiction; intro hle
          have h1 : a + n - b = (a - b) + n := by omega
          have hc_eq : c = a - b := by
            show (a + n - b) % n = a - b
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        have hc_eq : c = a + n - b := Nat.mod_eq_of_lt (by omega)
        have hnoC1 : ∀ x (hx : x < n), c ≤ x →
            (true, ⟨x, hx⟩) ∉ walkVertsFrom n hn (false, ⟨c, hcn⟩) rest2 := by
          intro x hx hcx hmem
          have hx_in_P2 : (true, (⟨x, hx⟩ : Fin n)) ∈
              walkVertsFrom n hn (true, ⟨a, ha_lt⟩) (List.replicate b false) := by
            rw [mem_walkVertsFrom_replicate_true _ _ _ _ _ (by omega)]
            refine ⟨a + n - x, by omega, ?_⟩
            congr 1; apply Fin.ext; dsimp
            have : a + n - (a + n - x) = x := by omega
            rw [this, Nat.mod_eq_of_lt hx]
          exact hP2_P3 _ hx_in_P2 _ hmem rfl
        have hno0 : (false, ⟨0, by omega⟩) ∉ walkVertsFrom n hn (false, ⟨c, hcn⟩) rest2 := by
          intro hmem
          have h0_in_P1 : (false, (⟨0, by omega⟩ : Fin n)) ∈
              walkVertsFrom n hn (startVert n hn) (List.replicate a false) := by
            unfold startVert; rw [mem_walkVertsFrom_replicate_false]
            exact ⟨0, by omega, by simp⟩
          exact hP1_P3 _ h0_in_P1 _ hmem rfl
        have ⟨hrest2_eq, hrest2_len⟩ :=
          trapped_on_C0 n hn c (by omega) hcn rest2 hP3_nodup hno0 hnoC1
        have htot : a + 1 + b + 1 + rest2.length = 2 * n - 1 := by
          rw [hms1, hrest1] at hlen; simp at hlen; omega
        have hb_eq : b = n - 1 := by omega
        have hrest2_len_eq : rest2.length = n - 2 - a := by omega
        have ha_ne : a ≠ n - 1 := by omega
        refine ⟨a, ha_lt, ?_⟩
        rw [hms1, hrest1]
        change List.replicate a false ++ true :: (List.replicate b false ++ true :: rest2) = canonPathMoves n a
        rw [hb_eq, hrest2_eq, hrest2_len_eq]
        unfold canonPathMoves
        simp [ha_ne]
  · rintro ⟨a, ha, rfl⟩
    exact canonPathMoves_isHamPath n a hn ha

/-- Every Hamiltonian path from `12…n` in `Cay(D_n, {s, R})` closes into a Hamiltonian cycle. -/
theorem isHamPathDn_all_close (n : Nat) (hn : n ≥ 3) (ms : List Bool)
    (h : IsHamPathDn n hn ms) :
    ∃ mv : Bool, stepDn n hn mv (walkEnd n hn (startVert n hn) ms) = startVert n hn := by
  rw [isHamPathDn_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨canonCloseMove n a, canonPathMoves_closes n a hn ha⟩

/-- Distinct `a1 ≠ a2 < n` yield distinct canonical Hamiltonian paths (exact count = `n`). -/
theorem canonPathMoves_injective (n : Nat) (_hn : n ≥ 3) (a1 a2 : Nat)
    (h1 : a1 < n) (h2 : a2 < n) (heq : canonPathMoves n a1 = canonPathMoves n a2) :
    a1 = a2 := by
  have hcf : ∀ a < n, countLeadingFalse (canonPathMoves n a) = a := by
    intro a ha
    have haux : ∀ k tl, countLeadingFalse (List.replicate k false ++ true :: tl) = k := by
      intro k tl
      induction k with
      | zero => rfl
      | succ k ih => simp only [List.replicate_succ, List.cons_append, countLeadingFalse, ih]
    unfold canonPathMoves
    split
    · rename_i hlast
      have : List.replicate (n - 1) false ++ [true] ++ List.replicate (n - 1) false =
          List.replicate (n - 1) false ++ true :: List.replicate (n - 1) false := by simp
      rw [this, haux]; omega
    · have : List.replicate a false ++ [true] ++ List.replicate (n - 1) false ++ [true] ++
          List.replicate (n - 2 - a) false =
          List.replicate a false ++ true :: (List.replicate (n - 1) false ++ true ::
            List.replicate (n - 2 - a) false) := by simp [List.append_assoc]
      rw [this, haux]
  have := congrArg countLeadingFalse heq
  rw [hcf a1 h1, hcf a2 h2] at this
  exact this

/-! ### Part 2: The Closed-Form Column Map `colDn`, Fixed Point `seqDn`, and Bridge to Theorem 9.1 -/

/-- Exact closed-form column map for the canonical `(2n²)`-uniform substitution `φ_n` on
    `{0, 1, ..., n - 1}` (corresponding to `{1, ..., n}` shifted by 1), for `r < 2*n^2`
    and `k < n` (`H_k` corresponds to `a = n - 1 - k` initial `s`-moves). -/
def colDn (n r k : Nat) : Nat :=
  let t := (r % (2 * n * n)) / n
  let j := r % n
  if n - k ≤ t ∧ t ≤ 2 * n - 1 - k then
    (4 * n - 2 - 2 * k - t - j) % n
  else
    (t + j) % n

theorem colDn_lt (n r k : Nat) (hn : n ≥ 3) : colDn n r k < n := by
  unfold colDn; dsimp only
  split <;> exact Nat.mod_lt _ (by omega)

/-- Stepping through `t` moves of the canonical Hamiltonian cycle `canonPathMoves n (n - 1 - k)`
    (starting at `(false, 0)`) visits the vertex whose `j`-th entry is `colDn n (t * n + j) k`! -/
theorem walkEnd_canon_eq_colDn (n : Nat) (hn : n ≥ 3) (k t j : Nat)
    (hk : k < n) (ht : t < 2 * n) (hj : j < n) :
    vertEntry n (walkEnd n hn (startVert n hn) ((canonPathMoves n (n - 1 - k)).take t)) j =
      colDn n (t * n + j) k := by
  have htr : (t * n + j) % (2 * n * n) = t * n + j := by
    apply Nat.mod_eq_of_lt
    have : t * n + n ≤ 2 * n * n := by
      have h1 : (t + 1) * n ≤ (2 * n) * n := Nat.mul_le_mul_right n (by omega)
      have h2 : (t + 1) * n = t * n + n := by rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  have hdiv : (t * n + j) / n = t := by
    rw [Nat.mul_comm t n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (t * n + j) % n = j := by
    rw [Nat.mul_comm t n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  -- Simplify RHS colDn
  have hrhs : colDn n (t * n + j) k =
      if n - k ≤ t ∧ t ≤ 2 * n - 1 - k then (4 * n - 2 - 2 * k - t - j) % n
      else (t + j) % n := by
    unfold colDn; dsimp only; rw [htr, hdiv, hmod]
  rw [hrhs]
  let a := n - 1 - k
  have ha : a < n := by omega
  have htake_rep : ∀ m s, (List.replicate m false).take s = List.replicate (min m s) false := by
    intro m s
    induction m generalizing s with
    | zero => simp
    | succ m ih =>
      cases s with
      | zero => simp
      | succ s => simp [List.replicate_succ, ih, Nat.succ_min_succ]
  -- Split into three ranges of `t`: `t ≤ a`, `a + 1 ≤ t ≤ a + n`, and `a + n + 1 ≤ t < 2 * n`
  by_cases h1 : t ≤ a
  · have hcond : ¬ (n - k ≤ t ∧ t ≤ 2 * n - 1 - k) := by omega
    rw [ite_false_of hcond]
    have htake : (canonPathMoves n a).take t = List.replicate t false := by
      unfold canonPathMoves
      split
      · rename_i heq
        have hlen : (List.replicate (n - 1) false).length = n - 1 := List.length_replicate
        rw [List.append_assoc, List.take_append_of_le_length (by omega), htake_rep]
        congr 1; omega
      · rw [List.append_assoc, List.append_assoc, List.append_assoc,
            List.take_append_of_le_length (by simp; omega), htake_rep]
        congr 1; omega
    change vertEntry n (walkEnd n hn (startVert n hn) ((canonPathMoves n a).take t)) j = _
    rw [htake]; unfold startVert
    rw [walkEnd_replicate_s_false n hn 0 t (by omega)]
    simp only [vertEntry, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  · by_cases h2 : t ≤ a + n
    · have hcond : n - k ≤ t ∧ t ≤ 2 * n - 1 - k := by omega
      rw [ite_true_of hcond]
      have htake : (canonPathMoves n a).take t =
          List.replicate a false ++ [true] ++ List.replicate (t - a - 1) false := by
        unfold canonPathMoves
        split
        · rename_i heq
          have ha_eq : a = n - 1 := heq
          rw [List.take_append, List.take_append, htake_rep, htake_rep]
          simp only [List.length_append, List.length_replicate, List.length_singleton]
          have hm1 : min (n - 1) t = n - 1 := by omega
          have hm2 : t - (n - 1) = (t - (n - 1) - 1) + 1 := by omega
          have hm3 : min (n - 1) (t - (n - 1 + 1)) = t - a - 1 := by omega
          have ht1 : ([true] : List Bool).take ((t - (n - 1) - 1) + 1) = [true] := by simp
          rw [hm1, hm2, ht1, hm3, ha_eq]
        · have hre : List.replicate a false ++ [true] ++ List.replicate (n - 1) false ++ [true] ++
              List.replicate (n - 2 - a) false =
              (List.replicate a false ++ [true] ++ List.replicate (n - 1) false) ++
              ([true] ++ List.replicate (n - 2 - a) false) := by simp [List.append_assoc]
          rw [hre, List.take_append_of_le_length (by simp; omega),
              List.take_append, List.take_append, htake_rep, htake_rep]
          simp only [List.length_append, List.length_replicate, List.length_singleton]
          have hm1 : min a t = a := by omega
          have hm2 : t - a = (t - a - 1) + 1 := by omega
          have hm3 : min (n - 1) (t - (a + 1)) = t - a - 1 := by omega
          have ht1 : ([true] : List Bool).take ((t - a - 1) + 1) = [true] := by simp
          rw [hm1, hm2, ht1, hm3, Nat.add_sub_cancel]
      change vertEntry n (walkEnd n hn (startVert n hn) ((canonPathMoves n a).take t)) j = _
      rw [htake, walkEnd_append, walkEnd_append]
      unfold startVert
      rw [walkEnd_replicate_s_false n hn 0 a (by omega)]
      simp only [walkEnd, stepDn, stepR, Bool.not_false, ↓reduceIte]
      rw [walkEnd_replicate_s_true n hn ((0 + a) % n) (t - a - 1) (Nat.mod_lt _ (by omega)) (by omega)]
      simp only [vertEntry, ↓reduceIte]
      have h0a : (0 + a) % n = a := by rw [Nat.zero_add, Nat.mod_eq_of_lt ha]
      rw [h0a]
      have hsub1 : (a + n - (t - a - 1)) % n + n - 1 - j =
          (a + n - (t - a - 1)) % n + (n - 1 - j) := by omega
      rw [hsub1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq_nat : (a + n - (t - a - 1)) + (n - 1 - j) = 4 * n - 2 - 2 * k - t - j := by omega
      rw [heq_nat]
    · have ha_ne : a ≠ n - 1 := by omega
      have hcond : ¬ (n - k ≤ t ∧ t ≤ 2 * n - 1 - k) := by omega
      rw [ite_false_of hcond]
      have htake : (canonPathMoves n a).take t =
          List.replicate a false ++ [true] ++ List.replicate (n - 1) false ++ [true] ++
            List.replicate (t - a - n - 1) false := by
        unfold canonPathMoves
        rw [ite_false_of ha_ne]
        rw [List.take_append, List.take_append, List.take_append, List.take_append,
            htake_rep, htake_rep, htake_rep]
        simp only [List.length_append, List.length_replicate, List.length_singleton]
        have hm1 : min a t = a := by omega
        have hm2 : t - a = (t - a - 1) + 1 := by omega
        have hm3 : min (n - 1) (t - (a + 1)) = n - 1 := by omega
        have hm4 : t - (a + 1 + (n - 1)) = (t - a - n - 1) + 1 := by omega
        have hm5 : min (n - 2 - a) (t - (a + 1 + (n - 1) + 1)) = t - a - n - 1 := by omega
        have ht1 : ([true] : List Bool).take ((t - a - 1) + 1) = [true] := by simp
        have ht2 : ([true] : List Bool).take ((t - a - n - 1) + 1) = [true] := by simp
        rw [hm1, hm2, ht1, hm3, hm4, ht2, hm5]; congr 2; omega
      change vertEntry n (walkEnd n hn (startVert n hn) ((canonPathMoves n a).take t)) j = _
      rw [htake, walkEnd_append, walkEnd_append, walkEnd_append, walkEnd_append]
      unfold startVert
      rw [walkEnd_replicate_s_false n hn 0 a (by omega)]
      simp only [walkEnd, stepDn, stepR, Bool.not_false, ↓reduceIte]
      rw [walkEnd_replicate_s_true n hn ((0 + a) % n) (n - 1) (Nat.mod_lt _ (by omega)) (by omega)]
      simp only [Bool.not_true]
      rw [walkEnd_replicate_s_false n hn (((0 + a) % n + n - (n - 1)) % n) (t - a - n - 1)
          (Nat.mod_lt _ (by omega))]
      simp only [vertEntry, Bool.false_eq_true, ↓reduceIte]
      have h0a : (0 + a) % n = a := by rw [Nat.zero_add, Nat.mod_eq_of_lt ha]
      have ha1 : (a + n - (n - 1)) % n = a + 1 := by
        have : a + n - (n - 1) = a + 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [h0a, ha1]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : a + 1 + (t - a - n - 1) + j + n = t + j := by omega
      rw [← Nat.add_mod_right (a + 1 + (t - a - n - 1) + j) n, hsum]

/-- The canonical `(2n²)`-uniform infinite fixed point `x_n` over `{0, ..., n - 1}` for `n ≥ 3`. -/
def seqDn (n : Nat) (hn : n ≥ 3) (m : Nat) : Nat :=
  if h : m = 0 then 0
  else
    have : m / (2 * n * n) < m := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by have := two_nn_ge n hn; omega)
    colDn n (m % (2 * n * n)) (seqDn n hn (m / (2 * n * n)))
termination_by m

theorem seqDn_zero (n : Nat) (hn : n ≥ 3) : seqDn n hn 0 = 0 := by
  unfold seqDn; simp

theorem seqDn_lt (n : Nat) (hn : n ≥ 3) (m : Nat) : seqDn n hn m < n := by
  unfold seqDn
  split
  · omega
  · exact colDn_lt n _ _ hn

theorem seqDn_div_mod (n : Nat) (hn : n ≥ 3) (m : Nat) :
    seqDn n hn m = colDn n (m % (2 * n * n)) (seqDn n hn (m / (2 * n * n))) := by
  by_cases hm : m = 0
  · subst hm
    rw [seqDn_zero, Nat.zero_mod, Nat.zero_div, seqDn_zero]
    unfold colDn; dsimp only
    have h0 : 0 % (2 * n * n) = 0 := Nat.zero_mod _
    have h1 : 0 / n = 0 := Nat.zero_div _
    have h2 : 0 % n = 0 := Nat.zero_mod _
    rw [h0, h1, h2]
    have hneg : ¬ (n - 0 ≤ 0 ∧ 0 ≤ 2 * n - 1 - 0) := by omega
    rw [ite_false_of hneg]; simp
  · conv => lhs; unfold seqDn
    simp [hm]

theorem seqDn_step (n : Nat) (hn : n ≥ 3) (q r : Nat) (hr : r < 2 * n * n) :
    seqDn n hn (2 * n * n * q + r) = colDn n r (seqDn n hn q) := by
  rw [seqDn_div_mod]
  have hpos : 0 < 2 * n * n := by have := two_nn_ge n hn; omega
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr, Nat.add_zero]

/-- `colDn 3` agrees identically with `Basic.col` (under `Sym.toNat : {s1,s2,s3} ≃ {0,1,2}`). -/
theorem colDn_3_eq_col (r : Nat) (a : Sym) :
    colDn 3 r a.toNat = (col r a).toNat := by
  have hmod : r % (2 * 3 * 3) = r % 18 := rfl
  have h1 : colDn 3 r a.toNat = colDn 3 (r % 18) a.toNat := by
    unfold colDn; dsimp only
    rw [hmod, Nat.mod_mod]
    have h3 : r % 18 % 3 = r % 3 := by
      have : r = 18 * (r / 18) + r % 18 := (Nat.div_add_mod r 18).symm
      omega
    rw [h3]
  have h2 : col r a = col (r % 18) a := by unfold col; simp
  rw [h1, h2]
  have hlt : r % 18 < 18 := Nat.mod_lt r (by omega)
  have hdec : forAllNat 18 (fun i => forAllSym (fun s => colDn 3 i s.toNat == (col i s).toNat)) = true := by
    decide
  have := forAllSym_spec (forAllNat_spec hdec (r % 18) hlt) a
  exact eq_of_beq this

/-- At `n = 3`, `seqDn 3` coincides identically with `Basic.seq` (mapped via `Sym.toNat`). -/
theorem seqDn_3_eq_seq (m : Nat) : seqDn 3 (by omega) m = (seq m).toNat := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m = 0
    · subst hm; rw [seqDn_zero]; unfold seq; simp [Sym.toNat]
    · rw [seqDn_div_mod, seq_div_mod, ← colDn_3_eq_col]
      have hlt : m / 18 < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega)
      have heq : 2 * 3 * 3 = 18 := rfl
      rw [heq, ih (m / 18) hlt]

/-! ### Part 3: Universal Properties of `x_n` for ALL `n ≥ 3` -/

/-- Helper evaluation of `colDn` at `(t * n + j)` with `t < 2 * n`, `j < n`. -/
theorem colDn_tj (n t j k : Nat) (hn : n ≥ 3) (ht : t < 2 * n) (hj : j < n) :
    colDn n (t * n + j) k =
      if n - k ≤ t ∧ t ≤ 2 * n - 1 - k then (4 * n - 2 - 2 * k - t - j) % n
      else (t + j) % n := by
  unfold colDn; dsimp only
  have hbound : t * n + j < 2 * n * n := by
    have h1 : (t + 1) * n ≤ 2 * n * n := Nat.mul_le_mul_right n (by omega)
    have h2 : (t + 1) * n = t * n + n := by rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [Nat.mod_eq_of_lt hbound,
      Nat.mul_comm t n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- First `n` columns (`0 ≤ r < n`) are constant: `colDn n r k = r` for all `k < n`. -/
theorem colDn_const_prefix (n r k : Nat) (hn : n ≥ 3) (hr : r < n) (hk : k < n) :
    colDn n r k = r := by
  have := colDn_tj n 0 r k hn (by omega) hr
  simp only [Nat.zero_mul, Nat.zero_add] at this
  rw [this]
  split
  · omega
  · exact Nat.mod_eq_of_lt hr

/-- Column `2*n - 1` (`t = 1, j = n - 1`) is constant `0` for ALL `n ≥ 3` and `k < n`. -/
theorem colDn_const_2nm1 (n k : Nat) (hn : n ≥ 3) (hk : k < n) :
    colDn n (2 * n - 1) k = 0 := by
  have heq : 2 * n - 1 = 1 * n + (n - 1) := by omega
  rw [heq, colDn_tj n 1 (n - 1) k hn (by omega) (by omega)]
  split
  · rename_i hc
    have hkn : k = n - 1 := by omega
    subst hkn
    have hval : 4 * n - 2 - 2 * (n - 1) - 1 - (n - 1) = n := by omega
    rw [hval, Nat.mod_self]
  · have hval : 1 + (n - 1) = n := by omega
    rw [hval, Nat.mod_self]

/-- Column `2*n^2 - n` (`t = 2*n - 1, j = 0`) is constant `n - 1` for ALL `n ≥ 3` and `k < n`. -/
theorem colDn_const_lastPermStart (n k : Nat) (hn : n ≥ 3) (hk : k < n) :
    colDn n (2 * n * n - n) k = n - 1 := by
  have heq : 2 * n * n - n = (2 * n - 1) * n + 0 := by
    have : (2 * n - 1) * n + n = 2 * n * n := by
      have h1 : (2 * n - 1 + 1) * n = (2 * n - 1) * n + n := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : 2 * n - 1 + 1 = 2 * n := by omega
      rw [h2] at h1; exact h1.symm
    omega
  rw [heq, colDn_tj n (2 * n - 1) 0 k hn (by omega) (by omega)]
  split
  · rename_i hc
    have hk0 : k = 0 := by omega
    subst hk0
    have hval : 4 * n - 2 - 2 * 0 - (2 * n - 1) - 0 = (n - 1) + n := by omega
    rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hval : 2 * n - 1 + 0 = (n - 1) + n := by omega
    rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Block injectivity for ALL `n ≥ 3`: distinct letters `k1 ≠ k2 < n` have distinct `φ_n`-blocks. -/
theorem colDn_injective (n : Nat) (hn : n ≥ 3) (k1 k2 : Nat) (h1 : k1 < n) (h2 : k2 < n)
    (heq : ∀ r < 2 * n * n, colDn n r k1 = colDn n r k2) : k1 = k2 := by
  -- Evaluate at `t = n - k1`, `j = 0` (the start of C_1 for k1):
  -- For k1: value is `(3n - 2 - k1) % n = (n - 2 - k1) % n`.
  -- If k2 < k1, `t = n - k1 < n - k2`, so k2 is in C_0 with value `(n - k1) % n`!
  -- Difference mod n is 2 ≢ 0 (mod n) since n ≥ 3!
  have hcore : ∀ a b, a < n → b < n → b < a →
      (∀ r < 2 * n * n, colDn n r a = colDn n r b) → False := by
    intro k1 k2 h1 h2 hlt heq
    have ht : n - k1 < 2 * n := by omega
    have hr : (n - k1) * n + 0 < 2 * n * n := by
      have hle : (n - k1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
      have hpos : n * n > 0 := Nat.mul_pos (by omega) (by omega)
      have h2 := two_nn_eq_nn_add_nn n
      omega
    have hval := heq ((n - k1) * n + 0) hr
    rw [colDn_tj n (n - k1) 0 k1 hn ht (by omega),
        colDn_tj n (n - k1) 0 k2 hn ht (by omega)] at hval
    have hc1 : n - k1 ≤ n - k1 ∧ n - k1 ≤ 2 * n - 1 - k1 := by omega
    have hc2 : ¬ (n - k2 ≤ n - k1 ∧ n - k1 ≤ 2 * n - 1 - k2) := by omega
    rw [ite_true_of hc1, ite_false_of hc2] at hval
    have hL : 4 * n - 2 - 2 * k1 - (n - k1) - 0 = 3 * n - 2 - k1 := by omega
    have hR : n - k1 + 0 = n - k1 := by omega
    rw [hL, hR] at hval
    have hmod : ((3 * n - 2 - k1) + 2) % n = ((n - k1) + 2) % n := by
      rw [Nat.add_mod, hval, ← Nat.add_mod]
    have h3n : 3 * n - 2 - k1 + 2 = (n - k1) + 2 * n := by omega
    rw [h3n, show (n - k1) + 2 * n = (n - k1) + n * 2 by omega, Nat.add_mul_mod_self_left] at hmod
    have hsub : n - k1 < n := by omega
    rw [Nat.mod_eq_of_lt hsub] at hmod
    by_cases h2' : n - k1 + 2 < n
    · rw [Nat.mod_eq_of_lt h2'] at hmod; omega
    · have hsub2 : n - k1 + 2 - n < n := by omega
      have hwr : n - k1 + 2 = (n - k1 + 2 - n) + n := by omega
      rw [hwr, Nat.add_mod_right, Nat.mod_eq_of_lt hsub2] at hmod; omega
  apply Classical.byContradiction; intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hcore k2 k1 h2 h1 hlt (fun r hr => (heq r hr).symm)
  · exact hcore k1 k2 h1 h2 hgt heq

/-- Helper: cyclic difference `(seqDn (m + 1) + n - seqDn m) % n` at any position `m`.
    Inside a permutation (`(m + 1) % n ≠ 0`), the difference is `+1` (in C_0) or `n - 1` (in C_1).
    Across a permutation boundary (`(m + 1) % n = 0`), the difference is `0` (across R),
    `2` (C_0 → C_0), or `n - 2` (C_1 → C_1). -/
def inC1 (n : Nat) (hn : n ≥ 3) (m : Nat) : Bool :=
  let q := m / (2 * n * n)
  let t := (m % (2 * n * n)) / n
  let k := seqDn n hn q
  decide (n - k ≤ t ∧ t ≤ 2 * n - 1 - k)

theorem seqDn_at_tj (n : Nat) (hn : n ≥ 3) (m : Nat) :
    let q := m / (2 * n * n)
    let t := (m % (2 * n * n)) / n
    let j := m % n
    let k := seqDn n hn q
    seqDn n hn m =
      if n - k ≤ t ∧ t ≤ 2 * n - 1 - k then (4 * n - 2 - 2 * k - t - j) % n
      else (t + j) % n := by
  have h := seqDn_div_mod n hn m
  rw [h]; unfold colDn; dsimp only
  have hmod_n : m % (2 * n * n) % n = m % n := Nat.mod_mod_of_dvd m (n_dvd_two_nn n)
  rw [Nat.mod_mod, hmod_n]

/-- Helper for `seqDn (m + 1)` vs `seqDn m`: exact step difference `(seqDn (m+1) + n - seqDn m) % n`. -/
theorem seqDn_step_diff (n : Nat) (hn : n ≥ 3) (m : Nat) :
    let d := (seqDn n hn (m + 1) + n - seqDn n hn m) % n
    if (m + 1) % n ≠ 0 then
      d = if inC1 n hn m then n - 1 else 1
    else
      if inC1 n hn m ≠ inC1 n hn (m + 1) then d = 0
      else d = if inC1 n hn m then n - 2 else 2 := by
  let Lb := 2 * n * n
  let q := m / Lb
  let r := m % Lb
  let t := r / n
  let j := m % n
  have hr : r < Lb := Nat.mod_lt m (two_nn_pos hn)
  have ht : t < 2 * n := div_n_lt_2n hr
  have hj : j < n := Nat.mod_lt m (by omega)
  have hrmod : r % n = j := Nat.mod_mod_of_dvd m (n_dvd_two_nn n)
  have hr_eq : r = t * n + j := by
    have := Nat.div_add_mod r n; rw [hrmod, Nat.mul_comm] at this; exact this.symm
  have hm_eq : m = Lb * q + r := (Nat.div_add_mod m Lb).symm
  have hk_lt : seqDn n hn q < n := seqDn_lt n hn q
  have hval_m : seqDn n hn m =
      if n - seqDn n hn q ≤ t ∧ t ≤ 2 * n - 1 - seqDn n hn q then
        (4 * n - 2 - 2 * seqDn n hn q - t - j) % n
      else (t + j) % n := seqDn_at_tj n hn m
  have hm1_mod_j : (m + 1) % n = (j + 1) % n := by
    have h1 : m = n * (m / n) + j := (Nat.div_add_mod m n).symm
    conv => lhs; rw [h1, Nat.add_assoc, Nat.mul_add_mod]
  have hsub_mod : ∀ a b : Nat, b ≥ a → ((b % n) + n - (a % n)) % n = (b - a) % n := by
    intro a b hab
    have ha : a % n < n := Nat.mod_lt a (by omega)
    have hb : b % n < n := Nat.mod_lt b (by omega)
    have h1 : (b % n + n - a % n + a % n) % n = b % n := by
      have : b % n + n - a % n + a % n = b % n + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_mod]
    have h2 : ((b - a) % n + a % n) % n = b % n := by
      rw [← Nat.add_mod, show b - a + a = b by omega]
    let x := (b % n + n - a % n) % n
    let y := (b - a) % n
    have hx : x < n := Nat.mod_lt _ (by omega)
    have hy : y < n := Nat.mod_lt _ (by omega)
    have hxy : (x + a % n) % n = (y + a % n) % n := by
      calc (x + a % n) % n = (b % n + n - a % n + a % n) % n := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = b % n := h1
        _ = (y + a % n) % n := h2.symm
    by_cases hxa : x + a % n < n <;> by_cases hya : y + a % n < n
    · rw [Nat.mod_eq_of_lt hxa, Nat.mod_eq_of_lt hya] at hxy; omega
    · rw [Nat.mod_eq_of_lt hxa] at hxy
      have hsub : y + a % n - n < n := by omega
      have hw : y + a % n = (y + a % n - n) + n := by omega
      rw [hw, Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at hxy; omega
    · rw [Nat.mod_eq_of_lt hya] at hxy
      have hsub : x + a % n - n < n := by omega
      have hw : x + a % n = (x + a % n - n) + n := by omega
      rw [hw, Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at hxy; omega
    · have hsubx : x + a % n - n < n := by omega
      have hsuby : y + a % n - n < n := by omega
      have hwx : x + a % n = (x + a % n - n) + n := by omega
      have hwy : y + a % n = (y + a % n - n) + n := by omega
      rw [hwx, hwy, Nat.add_mod_right, Nat.add_mod_right,
          Nat.mod_eq_of_lt hsubx, Nat.mod_eq_of_lt hsuby] at hxy; omega
  split
  · rename_i hjne
    have hj1 : j + 1 < n := by
      by_cases hlt : j + 1 < n
      · exact hlt
      · exfalso; apply hjne; rw [hm1_mod_j, show j + 1 = n by omega, Nat.mod_self]
    have hr1 : r + 1 < Lb := by
      have h1 : (t + 1) * n ≤ (2 * n) * n := Nat.mul_le_mul_right n (by omega)
      have h2 : (t + 1) * n = t * n + n := by rw [Nat.add_mul, Nat.one_mul]
      change r + 1 < 2 * n * n; omega
    have hm1_div : (m + 1) / Lb = q := by
      rw [hm_eq, Nat.add_assoc, Nat.mul_add_div (two_nn_pos hn), Nat.div_eq_of_lt hr1, Nat.add_zero]
    have hm1_mod : (m + 1) % Lb = r + 1 := by
      rw [hm_eq, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
    have ht1 : (r + 1) / n = t := by
      rw [hr_eq, Nat.add_assoc, Nat.mul_comm t n, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt hj1, Nat.add_zero]
    have hj1_mod : (m + 1) % n = j + 1 := by rw [hm1_mod_j, Nat.mod_eq_of_lt hj1]
    have hval_m1 := seqDn_at_tj n hn (m + 1)
    dsimp only at hval_m1
    rw [hm1_div, hm1_mod, ht1, hj1_mod] at hval_m1
    have hc1_m : inC1 n hn m = decide (n - seqDn n hn q ≤ t ∧ t ≤ 2 * n - 1 - seqDn n hn q) := rfl
    rw [hc1_m]
    by_cases hc : n - seqDn n hn q ≤ t ∧ t ≤ 2 * n - 1 - seqDn n hn q
    · rw [ite_true_of hc] at hval_m hval_m1
      rw [decide_eq_true hc]; simp only [↓reduceIte]
      rw [hval_m, hval_m1]
      have hA : 4 * n - 2 - 2 * seqDn n hn q - t - (j + 1) + n =
          (4 * n - 2 - 2 * seqDn n hn q - t - j) + (n - 1) := by omega
      have hmodA : (4 * n - 2 - 2 * seqDn n hn q - t - (j + 1)) % n =
          ((4 * n - 2 - 2 * seqDn n hn q - t - j) + (n - 1)) % n := by
        rw [← Nat.add_mod_right _ n, hA]
      rw [hmodA, hsub_mod _ _ (by omega)]
      have : 4 * n - 2 - 2 * seqDn n hn q - t - j + (n - 1) -
          (4 * n - 2 - 2 * seqDn n hn q - t - j) = n - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_false_of hc] at hval_m hval_m1
      rw [decide_eq_false hc]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hval_m, hval_m1, hsub_mod _ _ (by omega)]
      have : t + (j + 1) - (t + j) = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  · rename_i hjeq
    have hjeq : (m + 1) % n = 0 := Classical.byContradiction hjeq
    have hj_eq : j = n - 1 := by
      by_cases hlt : j + 1 < n
      · rw [hm1_mod_j, Nat.mod_eq_of_lt hlt] at hjeq; omega
      · omega
    have hr1_eq : r + 1 = (t + 1) * n := by
      have : (t + 1) * n = t * n + n := by rw [Nat.add_mul, Nat.one_mul]
      omega
    by_cases hwrap : t + 1 < 2 * n
    · have hr1_lt : r + 1 < Lb := by
        have h1 : (t + 1) * n ≤ (2 * n - 1) * n := Nat.mul_le_mul_right n (by omega)
        have h2 : (2 * n - 1) * n + n = 2 * n * n := by
          have h := Nat.add_mul (2 * n - 1) 1 n
          rw [Nat.one_mul, show 2 * n - 1 + 1 = 2 * n by omega] at h; exact h.symm
        change r + 1 < 2 * n * n; omega
      have hm1_div : (m + 1) / Lb = q := by
        rw [hm_eq, Nat.add_assoc, Nat.mul_add_div (two_nn_pos hn), Nat.div_eq_of_lt hr1_lt, Nat.add_zero]
      have hm1_mod : (m + 1) % Lb = r + 1 := by
        rw [hm_eq, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1_lt]
      have ht1 : (r + 1) / n = t + 1 := by rw [hr1_eq, Nat.mul_div_cancel _ (by omega)]
      have hval_m1 := seqDn_at_tj n hn (m + 1)
      dsimp only at hval_m1
      rw [hm1_div, hm1_mod, ht1, hjeq] at hval_m1
      have hc1_m : inC1 n hn m = decide (n - seqDn n hn q ≤ t ∧ t ≤ 2 * n - 1 - seqDn n hn q) := rfl
      have hc1_m1 : inC1 n hn (m + 1) =
          decide (n - seqDn n hn q ≤ t + 1 ∧ t + 1 ≤ 2 * n - 1 - seqDn n hn q) := by
        unfold inC1; dsimp only; rw [hm1_div, hm1_mod, ht1]
      rw [hc1_m, hc1_m1]
      by_cases hA : n - seqDn n hn q ≤ t ∧ t ≤ 2 * n - 1 - seqDn n hn q <;>
        by_cases hB : n - seqDn n hn q ≤ t + 1 ∧ t + 1 ≤ 2 * n - 1 - seqDn n hn q
      · rw [decide_eq_true hA, decide_eq_true hB]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        rw [ite_true_of hA] at hval_m; rw [ite_true_of hB] at hval_m1
        rw [hval_m, hval_m1, hj_eq]
        have hmod : (4 * n - 2 - 2 * seqDn n hn q - (t + 1) - 0) % n =
            ((4 * n - 2 - 2 * seqDn n hn q - t - (n - 1)) + (n - 2)) % n := by
          have : 4 * n - 2 - 2 * seqDn n hn q - (t + 1) - 0 =
              (4 * n - 2 - 2 * seqDn n hn q - t - (n - 1)) + (n - 2) := by omega
          rw [this]
        rw [hmod, hsub_mod _ _ (by omega)]
        have : 4 * n - 2 - 2 * seqDn n hn q - t - (n - 1) + (n - 2) -
            (4 * n - 2 - 2 * seqDn n hn q - t - (n - 1)) = n - 2 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      · rw [decide_eq_true hA, decide_eq_false hB]
        simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte]
        rw [ite_true_of hA] at hval_m; rw [ite_false_of hB] at hval_m1
        rw [hval_m, hval_m1, hj_eq]
        have ht_eq : t = 2 * n - 1 - seqDn n hn q := by omega
        have heq_vals : (t + 1 + 0) % n =
            (4 * n - 2 - 2 * seqDn n hn q - t - (n - 1)) % n := by
          have h1 : t + 1 + 0 = (n - seqDn n hn q) + n := by omega
          have h2 : 4 * n - 2 - 2 * seqDn n hn q - t - (n - 1) = n - seqDn n hn q := by omega
          rw [h1, h2, Nat.add_mod_right]
        rw [heq_vals, hsub_mod _ _ (Nat.le_refl _), Nat.sub_self, Nat.zero_mod]
      · rw [decide_eq_false hA, decide_eq_true hB]
        simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
        rw [ite_false_of hA] at hval_m; rw [ite_true_of hB] at hval_m1
        rw [hval_m, hval_m1, hj_eq]
        have ht_eq : t + 1 = n - seqDn n hn q := by omega
        have heq_vals : (4 * n - 2 - 2 * seqDn n hn q - (t + 1) - 0) % n =
            (t + (n - 1)) % n := by
          have h1 : 4 * n - 2 - 2 * seqDn n hn q - (t + 1) - 0 = (t + (n - 1)) + n := by omega
          rw [h1, Nat.add_mod_right]
        rw [heq_vals, hsub_mod _ _ (Nat.le_refl _), Nat.sub_self, Nat.zero_mod]
      · rw [decide_eq_false hA, decide_eq_false hB]
        simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [ite_false_of hA] at hval_m; rw [ite_false_of hB] at hval_m1
        rw [hval_m, hval_m1, hj_eq]
        have hmod : (t + 1 + 0) % n = (t + (n - 1) + 2) % n := by
          have : t + (n - 1) + 2 = (t + 1 + 0) + n := by omega
          rw [this, Nat.add_mod_right]
        rw [hmod, hsub_mod _ _ (by omega)]
        have : t + (n - 1) + 2 - (t + (n - 1)) = 2 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    · have ht_eq : t = 2 * n - 1 := by omega
      have hr1_eq' : r + 1 = Lb := by
        have h1 : t + 1 = 2 * n := by omega
        rw [hr1_eq, h1]
      have hm1_eq : m + 1 = Lb * (q + 1) := by
        rw [hm_eq, Nat.add_assoc, hr1_eq', Nat.mul_add, Nat.mul_one]
      have hm1_div : (m + 1) / Lb = q + 1 := by
        rw [hm1_eq, Nat.mul_div_cancel_left _ (two_nn_pos hn)]
      have hm1_mod : (m + 1) % Lb = 0 := by rw [hm1_eq, Nat.mul_mod_right]
      have hc1_m1 : inC1 n hn (m + 1) = false := by
        unfold inC1; dsimp only; rw [hm1_div, hm1_mod, Nat.zero_div]
        have hk1 : seqDn n hn (q + 1) < n := seqDn_lt n hn (q + 1)
        simp only [decide_eq_false_iff_not]; omega
      have hval_m1 : seqDn n hn (m + 1) = 0 := by
        have hrew : m + 1 = 2 * n * n * (q + 1) + 0 := by rw [hm1_eq, Nat.add_zero] ; rfl
        rw [hrew, seqDn_step n hn (q + 1) 0 (two_nn_pos hn),
            colDn_const_prefix n 0 _ hn (by omega) (seqDn_lt n hn (q + 1))]
      have hc1_m : inC1 n hn m = decide (seqDn n hn q = 0) := by
        have h1 : inC1 n hn m = decide (n - seqDn n hn q ≤ t ∧ t ≤ 2 * n - 1 - seqDn n hn q) := rfl
        rw [h1, ht_eq]
        by_cases hk0 : seqDn n hn q = 0
        · rw [decide_eq_true hk0, decide_eq_true ⟨by omega, by omega⟩]
        · rw [decide_eq_false hk0, decide_eq_false (by omega)]
      rw [hc1_m, hc1_m1, hval_m1]
      by_cases hk0 : seqDn n hn q = 0
      · rw [decide_eq_true hk0]; simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte]
        have hcond : n - seqDn n hn q ≤ t ∧ t ≤ 2 * n - 1 - seqDn n hn q := by omega
        rw [ite_true_of hcond] at hval_m
        rw [hval_m, hk0, ht_eq, hj_eq]
        have hval : (4 * n - 2 - 2 * 0 - (2 * n - 1) - (n - 1)) % n = 0 := by
          have : 4 * n - 2 - 2 * 0 - (2 * n - 1) - (n - 1) = n := by omega
          rw [this, Nat.mod_self]
        rw [hval]; simp
      · rw [decide_eq_false hk0]; simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hcond : ¬ (n - seqDn n hn q ≤ t ∧ t ≤ 2 * n - 1 - seqDn n hn q) := by omega
        rw [ite_false_of hcond] at hval_m
        rw [hval_m, ht_eq, hj_eq]
        have hval : (2 * n - 1 + (n - 1)) % n = n - 2 := by
          have : 2 * n - 1 + (n - 1) = (n - 2) + n * 2 := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hval]
        have : 0 + n - (n - 2) = 2 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]

/-- **Universal `0, 1, ..., n - 1` uniqueness for ALL `n ≥ 3`**:
    The identity permutation `0, 1, ..., n - 1` occurs at index `i` in `x_n` if and only if
    `(2 * n * n) ∣ i`. -/
theorem seqDn_id_iff (n : Nat) (hn : n ≥ 3) (i : Nat) :
    (∀ j < n, seqDn n hn (i + j) = j) ↔ (2 * n * n) ∣ i := by
  constructor
  · intro hid
    -- Every adjacent difference for `j < n - 1` is `+1`!
    -- For `n ≥ 4`, `1 ∉ {0, 2, n - 2, n - 1}` immediately forces:
    --   (1) no permutation boundary inside `[i, i + n - 1]`, so `i % n = 0`;
    --   (2) `inC1 n hn i = false` (C_0);
    --   (3) `t = 0` (since `t = n` is always in C_1!).
    -- For `n = 3`, `n - 2 = 1` could happen across a `C_1 → C_1` boundary, so handle `n = 3` cleanly via `seqDn_3_eq_seq` or check directly!
    by_cases hn3 : n = 3
    · subst hn3
      -- At n = 3: `seqDn 3 _ m = (seq m).toNat`
      -- Direct check on `colDn 3`: `0, 1, 2` inside `H_a ++ H_b` occurs ONLY at `r = 0`!
      let r := i % 18
      let q := i / 18
      have h0 : seqDn 3 hn (18 * q + r) = 0 := by
        have := hid 0 (by omega); rwa [Nat.add_zero, show i = 18 * q + r from (Nat.div_add_mod i 18).symm] at this
      have h1 : seqDn 3 hn (18 * q + (r + 1)) = 1 := by
        have := hid 1 (by omega); rwa [show i + 1 = 18 * q + (r + 1) by omega] at this
      have h2 : seqDn 3 hn (18 * q + (r + 2)) = 2 := by
        have := hid 2 (by omega); rwa [show i + 2 = 18 * q + (r + 2) by omega] at this
      have hdec : forAllNat 3 (fun a => forAllNat 3 (fun b => forAllNat 18 (fun p =>
          let get := fun idx => if idx < 18 then colDn 3 idx a else colDn 3 (idx - 18) b
          !(get p == 0 && get (p + 1) == 1 && get (p + 2) == 2) || (p == 0)))) = true := by
        decide
      have hspec := forAllNat_spec (forAllNat_spec (forAllNat_spec hdec (seqDn 3 hn q)
          (seqDn_lt 3 hn q)) (seqDn 3 hn (q + 1)) (seqDn_lt 3 hn (q + 1))) r (Nat.mod_lt i (by omega))
      dsimp only at hspec
      have hg0 : (if r < 18 then colDn 3 r (seqDn 3 hn q) else colDn 3 (r - 18) (seqDn 3 hn (q + 1))) = 0 := by
        rw [ite_true_of (Nat.mod_lt i (by omega)), ← seqDn_step 3 hn q r (Nat.mod_lt i (by omega))]; exact h0
      have hg1 : (if r + 1 < 18 then colDn 3 (r + 1) (seqDn 3 hn q)
          else colDn 3 (r + 1 - 18) (seqDn 3 hn (q + 1))) = 1 := by
        split
        · rename_i hlt; rw [← seqDn_step 3 hn q (r + 1) hlt]; exact h1
        · rename_i hge
          have hrew : 18 * q + (r + 1) = 18 * (q + 1) + (r + 1 - 18) := by omega
          rw [hrew] at h1; rw [← seqDn_step 3 hn (q + 1) (r + 1 - 18) (by omega)]; exact h1
      have hg2 : (if r + 2 < 18 then colDn 3 (r + 2) (seqDn 3 hn q)
          else colDn 3 (r + 2 - 18) (seqDn 3 hn (q + 1))) = 2 := by
        split
        · rename_i hlt; rw [← seqDn_step 3 hn q (r + 2) hlt]; exact h2
        · rename_i hge
          have hrew : 18 * q + (r + 2) = 18 * (q + 1) + (r + 2 - 18) := by omega
          rw [hrew] at h2; rw [← seqDn_step 3 hn (q + 1) (r + 2 - 18) (by omega)]; exact h2
      rw [hg0, hg1, hg2] at hspec
      have hr0 : r = 0 := by simpa using hspec
      exact Nat.dvd_of_mod_eq_zero hr0
    · -- General case: `n ≥ 4`!
      have hn4 : n ≥ 4 := by omega
      -- Step 1: For every `j < n - 1`, `(seqDn (i + j + 1) + n - seqDn (i + j)) % n = 1`.
      -- By `seqDn_step_diff`, since `1 ∉ {0, 2, n - 2, n - 1}`, `(i + j + 1) % n ≠ 0` AND `inC1 (i + j) = false`!
      have hnobdy : ∀ j < n - 1, (i + j + 1) % n ≠ 0 ∧ inC1 n hn (i + j) = false := by
        intro j hj
        have hd := seqDn_step_diff n hn (i + j)
        dsimp only at hd
        have hv1 : seqDn n hn (i + j) = j := hid j (by omega)
        have hv2 : seqDn n hn (i + j + 1) = j + 1 := by
          rw [Nat.add_assoc]; exact hid (j + 1) (by omega)
        rw [hv1, hv2] at hd
        have hdiff1 : (j + 1 + n - j) % n = 1 := by
          have : j + 1 + n - j = 1 + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hdiff1] at hd
        split at hd
        · rename_i hne
          refine ⟨hne, ?_⟩
          cases hc : inC1 n hn (i + j)
          · rfl
          · rw [hc] at hd; simp at hd; omega
        · exfalso
          split at hd
          · omega
          · cases hc : inC1 n hn (i + j)
            · rw [hc] at hd; simp at hd
            · rw [hc] at hd; simp at hd; omega
      have himod : i % n = 0 := by
        apply Classical.byContradiction; intro hne
        have himod_lt : i % n < n := Nat.mod_lt i (by omega)
        have hj : n - 1 - i % n < n - 1 := by omega
        have := (hnobdy (n - 1 - i % n) hj).1
        have hzero : (i + (n - 1 - i % n) + 1) % n = 0 := by
          have h1 : i = n * (i / n) + i % n := (Nat.div_add_mod i n).symm
          have h2 : i + (n - 1 - i % n) + 1 = n * (i / n + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [h2, Nat.mul_mod_right]
        exact this hzero
      have hc0 : inC1 n hn i = false := by
        have := (hnobdy 0 (by omega)).2; simpa using this
      let t := (i % (2 * n * n)) / n
      have hval0 : seqDn n hn i =
          if n - seqDn n hn (i / (2 * n * n)) ≤ t ∧ t ≤ 2 * n - 1 - seqDn n hn (i / (2 * n * n)) then
            (4 * n - 2 - 2 * seqDn n hn (i / (2 * n * n)) - t - i % n) % n
          else (t + i % n) % n := seqDn_at_tj n hn i
      have hc0' : ¬ (n - seqDn n hn (i / (2 * n * n)) ≤ t ∧
          t ≤ 2 * n - 1 - seqDn n hn (i / (2 * n * n))) := by
        unfold inC1 at hc0; dsimp only at hc0; exact of_decide_eq_false hc0
      rw [ite_false_of hc0', himod, Nat.add_zero] at hval0
      have hi0 : seqDn n hn i = 0 := by simpa using hid 0 (by omega)
      rw [hi0] at hval0
      have ht_lt : t < 2 * n := div_n_lt_2n (Nat.mod_lt i (two_nn_pos hn))
      have hk_lt : seqDn n hn (i / (2 * n * n)) < n := seqDn_lt n hn _
      have ht_ne_n : t ≠ n := by
        intro htn; exact hc0' ⟨by omega, by omega⟩
      have ht0 : t = 0 := by
        by_cases hlt : t < n
        · rw [Nat.mod_eq_of_lt hlt] at hval0; omega
        · have hw : t = (t - n) + n := by omega
          rw [hw, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval0; omega
      -- Since `t = (i % (2*n*n)) / n = 0` and `(i % (2*n*n)) % n = i % n = 0`, `i % (2*n*n) = 0`!
      have hmod0 : i % (2 * n * n) = 0 := by
        have h1 := Nat.div_add_mod (i % (2 * n * n)) n
        have h2 : i % (2 * n * n) % n = i % n := Nat.mod_mod_of_dvd i (n_dvd_two_nn n)
        rw [h2, himod, show (i % (2 * n * n)) / n = 0 from ht0] at h1; omega
      exact Nat.dvd_of_mod_eq_zero hmod0
  · rintro ⟨q, rfl⟩ j hj
    rw [seqDn_step n hn q j (by have := nn_ge n hn; have := two_nn_eq_nn_add_nn n; omega), colDn_const_prefix n j _ hn hj (seqDn_lt n hn q)]

/-- **Universal Aperiodicity for ALL `n ≥ 3`**: `x_n` is not eventually periodic. -/
theorem seqDn_not_eventually_periodic (n : Nat) (hn : n ≥ 3) :
    ¬ ∃ N p, p > 0 ∧ ∀ m ≥ N, seqDn n hn (m + p) = seqDn n hn m := by
  rintro ⟨N, p, hp, hper⟩
  -- Strong induction / infinite descent on `p > 0`:
  -- Choose `M = 2*n*n * N ≥ N`. Then `0..n-1` occurs at `M`, hence also at `M + p`,
  -- so `(2*n*n) ∣ (M + p)`, hence `(2*n*n) ∣ p`! Write `p = 2*n*n * p'`, and block injectivity
  -- gives `∀ m ≥ N, seqDn (m + p') = seqDn m` with `0 < p' < p`!
  suffices ∀ p, p > 0 → ¬ ∃ N, ∀ m ≥ N, seqDn n hn (m + p) = seqDn n hn m from
    this p hp ⟨N, hper⟩
  intro p0
  induction p0 using Nat.strongRecOn with
  | ind p ih =>
    rintro hp ⟨N, hper⟩
    let Lb := 2 * n * n
    have hLb : Lb ≥ 18 := two_nn_ge n hn
    -- At `M = Lb * N ≥ N`, `seqDn` has `0..n-1`
    have hM_ge : Lb * N ≥ N := Nat.le_mul_of_pos_left N (by omega)
    have hM_id : ∀ j < n, seqDn n hn (Lb * N + j) = j :=
      (seqDn_id_iff n hn (Lb * N)).mpr ⟨N, rfl⟩
    have hMp_id : ∀ j < n, seqDn n hn (Lb * N + p + j) = j := by
      intro j hj
      have hrew : Lb * N + p + j = (Lb * N + j) + p := by omega
      rw [hrew, hper (Lb * N + j) (by omega), hM_id j hj]
    have hdvd_Mp : Lb ∣ (Lb * N + p) := (seqDn_id_iff n hn _).mp hMp_id
    have hdvd_p : Lb ∣ p := (Nat.dvd_add_right ⟨N, rfl⟩).mp hdvd_Mp
    obtain ⟨p', hp'⟩ := hdvd_p
    have hp'_pos : p' > 0 := by cases p' with | zero => simp at hp'; omega | succ _ => omega
    have hp'_lt : p' < p := by rw [hp']; have h1 : 1 * p' < Lb * p' := Nat.mul_lt_mul_of_pos_right (by omega) hp'_pos; omega
    apply ih p' hp'_lt hp'_pos
    refine ⟨N, fun m hm => ?_⟩
    apply colDn_injective n hn _ _ (seqDn_lt n hn _) (seqDn_lt n hn _)
    intro r hr
    rw [← seqDn_step n hn (m + p') r hr, ← seqDn_step n hn m r hr]
    have hrew : Lb * (m + p') + r = (Lb * m + r) + p := by
      rw [hp', Nat.mul_add]; omega
    rw [hrew]
    exact hper (Lb * m + r) (by have h1 : N ≤ m := hm; have h2 : m ≤ Lb * m := Nat.le_mul_of_pos_left m (by omega); omega)

/-- **Universal `(2n²)`-adic Toeplitz Periodicity for ALL `n ≥ 3`**:
    If `m < (2n²)^k`, then `x_n(m + (2n²)^(k+1) * q) = x_n(m)` for every `q`. -/
theorem seqDn_toeplitz (n : Nat) (hn : n ≥ 3) :
    ∀ k m q, m < (2 * n * n) ^ k →
      seqDn n hn (m + (2 * n * n) ^ (k + 1) * q) = seqDn n hn m := by
  intro k
  let Lb := 2 * n * n
  have hLb : 0 < Lb := two_nn_pos hn
  induction k with
  | zero =>
    intro m q hm
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp only [Nat.zero_add, Nat.pow_one, Nat.zero_add]
    have hrew : Lb * q = Lb * q + 0 := by omega
    rw [hrew, seqDn_step n hn q 0 hLb, colDn_const_prefix n 0 _ hn (by omega) (seqDn_lt n hn q), seqDn_zero]
  | succ k ih =>
    intro m q hm
    let qm := m / Lb
    let rm := m % Lb
    have hrm : rm < Lb := Nat.mod_lt m hLb
    have hqm : qm < Lb ^ k := by
      have : m < Lb ^ k * Lb := by rwa [Nat.pow_succ] at hm
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
    have hrew1 : m + Lb ^ (k + 2) * q = Lb * (qm + Lb ^ (k + 1) * q) + rm := by
      have h1 : m = Lb * qm + rm := (Nat.div_add_mod m Lb).symm
      have h2 : Lb ^ (k + 2) = Lb * Lb ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h3 : Lb * (qm + Lb ^ (k + 1) * q) = Lb * qm + Lb * (Lb ^ (k + 1) * q) := Nat.mul_add _ _ _
      rw [h3, h2, Nat.mul_assoc Lb (Lb ^ (k + 1)) q]; omega
    have hrew2 : m = Lb * qm + rm := (Nat.div_add_mod m Lb).symm
    rw [hrew1, seqDn_step n hn (qm + Lb ^ (k + 1) * q) rm hrm,
        ih qm q hqm, ← seqDn_step n hn qm rm hrm, ← hrew2]

/-- Indicator of residues mod `(2n²)^k` with NO base-`(2n²)` digit in the `n` constant prefix
    columns `{0, ..., n - 1}` (an explicit superset of the unfixed residues of `seqDn n`). -/
def noConstPrefixDigitDn (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, r => decide (n ≤ r % (2 * n * n)) && noConstPrefixDigitDn n k (r / (2 * n * n))

private theorem filter_range_mul_gen (Lb M : Nat) (p : Nat → Bool) :
    ((List.range (Lb * M)).filter p).length =
    ((List.range M).map (fun q => ((List.range Lb).filter (fun d => p (Lb * q + d))).length)).sum := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : Lb * (M + 1) = Lb * M + Lb := by rw [Nat.mul_succ]
    have hrm : List.range (M + 1) = List.range M ++ [M] := List.range_succ
    rw [hsplit, List.range_add, List.filter_append, List.length_append, ih,
        hrm, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    congr 1
    rw [List.filter_map, List.length_map]
    rfl

private theorem noConstPrefixDigitDn_count (n : Nat) (hn : n ≥ 3) (k : Nat) :
    ((List.range ((2 * n * n) ^ k)).filter (noConstPrefixDigitDn n k)).length = (2 * n * n - n) ^ k := by
  let Lb := 2 * n * n
  have hLb_gt_n : n < Lb := by have := nn_ge n hn; have := two_nn_eq_nn_add_nn n; omega
  induction k with
  | zero => simp [noConstPrefixDigitDn]
  | succ k ih =>
    have hpow : Lb ^ (k + 1) = Lb * Lb ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    change ((List.range (Lb ^ (k + 1))).filter (noConstPrefixDigitDn n (k + 1))).length = (Lb - n) ^ (k + 1)
    rw [hpow, filter_range_mul_gen]
    have hinner : ∀ q,
        ((List.range Lb).filter (fun d => noConstPrefixDigitDn n (k + 1) (Lb * q + d))).length =
        if noConstPrefixDigitDn n k q then Lb - n else 0 := by
      intro q
      have hfeq : (List.range Lb).filter (fun d => noConstPrefixDigitDn n (k + 1) (Lb * q + d)) =
          (List.range Lb).filter (fun d => decide (n ≤ d) && noConstPrefixDigitDn n k q) := by
        apply List.filter_congr
        intro d hd
        have hdLb : d < Lb := List.mem_range.mp hd
        have hmod : (Lb * q + d) % (2 * n * n) = d := by
          dsimp only [Lb]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hdLb]
        have hdiv : (Lb * q + d) / (2 * n * n) = q := by
          dsimp only [Lb]; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hdLb, Nat.add_zero]
        simp only [noConstPrefixDigitDn, hmod, hdiv]
      rw [hfeq]
      cases hq : noConstPrefixDigitDn n k q
      · simp
      · simp only [Bool.and_true, ↓reduceIte]
        have hsplit_n : List.range Lb = List.range n ++ (List.range (Lb - n)).map (n + ·) := by
          have e : Lb = n + (Lb - n) := by omega
          conv => lhs; rw [e]
          exact List.range_add
        rw [hsplit_n, List.filter_append, List.length_append]
        have h1 : (List.range n).filter (fun d => decide (n ≤ d)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro d hd
          have := List.mem_range.mp hd
          simp; omega
        have h2 : (((List.range (Lb - n)).map (n + ·)).filter (fun d => decide (n ≤ d))).length = Lb - n := by
          rw [List.filter_map, List.length_map]
          have hall : (List.range (Lb - n)).filter (fun d => decide (n ≤ n + d)) = List.range (Lb - n) := by
            apply List.filter_eq_self.mpr
            intro d _; simp
          change ((List.range (Lb - n)).filter (fun d => decide (n ≤ n + d))).length = Lb - n
          rw [hall, List.length_range]
        rw [h1, h2]; simp
    have hmap : ((List.range (Lb ^ k)).map (fun q =>
        ((List.range Lb).filter (fun d => noConstPrefixDigitDn n (k + 1) (Lb * q + d))).length)) =
        ((List.range (Lb ^ k)).map (fun q => if noConstPrefixDigitDn n k q then Lb - n else 0)) := by
      apply List.map_congr_left; intro q _; exact hinner q
    rw [hmap]
    have hsum : ∀ (xs : List Nat),
        (xs.map (fun q => if noConstPrefixDigitDn n k q then Lb - n else 0)).sum =
        (Lb - n) * (xs.filter (noConstPrefixDigitDn n k)).length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, ihx]
        cases noConstPrefixDigitDn n k x
        · simp
        · simp only [↓reduceIte, List.length_cons, Nat.mul_succ]; omega
    rw [hsum (List.range (Lb ^ k)), ih, Nat.pow_succ, Nat.mul_comm]

/-- **Universal Regular `(2n²)`-adic Toeplitz Density Theorem (ALL `n ≥ 3`)**:
    For every `n ≥ 3`, `a > 0`, and `b`, there is a level `k` and an explicit list `bad` of
    `(2n² - n)^k` residues mod `(2n²)^k` with density `< a / b` (`b * bad.length < a * (2n²)^k`)
    such that EVERY residue `r < (2n²)^k` outside `bad` is constant along `q ↦ seqDn n ((2n²)^k * q + r)`! -/
theorem seqDn_toeplitz_regular (n : Nat) (hn : n ≥ 3) (a b : Nat) (ha : a > 0) :
    ∃ k : Nat, ∃ bad : List Nat,
      (∀ r < (2 * n * n) ^ k, r ∉ bad →
        ∀ q₁ q₂ : Nat, seqDn n hn ((2 * n * n) ^ k * q₁ + r) = seqDn n hn ((2 * n * n) ^ k * q₂ + r)) ∧
      b * bad.length < a * (2 * n * n) ^ k := by
  let Lb := 2 * n * n
  have hLb : 0 < Lb := two_nn_pos hn
  have hLb_gt_n : n < Lb := by have := nn_ge n hn; have := two_nn_eq_nn_add_nn n; omega
  -- Any residue `r < Lb^k` with `noConstPrefixDigitDn n k r = false` is constant mod `Lb^k`!
  have hfixed : ∀ k r, r < Lb ^ k → noConstPrefixDigitDn n k r = false →
      ∀ q₁ q₂ : Nat, seqDn n hn (Lb ^ k * q₁ + r) = seqDn n hn (Lb ^ k * q₂ + r) := by
    intro k
    induction k with
    | zero => intro r _ hf; simp [noConstPrefixDigitDn] at hf
    | succ k ih =>
      intro r hr hf q₁ q₂
      have hmod_lt : r % Lb < Lb := Nat.mod_lt r hLb
      have hdiv_lt : r / Lb < Lb ^ k := by
        have : r < Lb ^ k * Lb := by rwa [Nat.pow_succ] at hr
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
      have hsplit : ∀ q, Lb ^ (k + 1) * q + r = Lb * (Lb ^ k * q + r / Lb) + r % Lb := by
        intro q
        rw [Nat.pow_succ, Nat.mul_comm (Lb ^ k) Lb, Nat.mul_assoc, Nat.mul_add, Nat.add_assoc,
            Nat.div_add_mod]
      rw [hsplit q₁, hsplit q₂, seqDn_step n hn _ _ hmod_lt, seqDn_step n hn _ _ hmod_lt]
      simp only [noConstPrefixDigitDn, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
      rcases hf with hlt_n | hrec
      · have hlt : r % Lb < n := by dsimp only [Lb]; omega
        rw [colDn_const_prefix n (r % Lb) _ hn hlt (seqDn_lt n hn _),
            colDn_const_prefix n (r % Lb) _ hn hlt (seqDn_lt n hn _)]
      · rw [ih (r / Lb) hdiv_lt hrec q₁ q₂]
  -- Elementary Bernoulli inequality: for any `x ≥ 1` and `m`, `x^m * (x + m) ≤ (x + 1)^m * x`!
  have hbern : ∀ x m : Nat, x ≥ 1 → x ^ m * (x + m) ≤ (x + 1) ^ m * x := by
    intro x m hx
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.pow_succ (x + 1), Nat.pow_succ x]
      have hquad : x * (x + (m + 1)) ≤ (x + m) * (x + 1) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
            Nat.mul_one, Nat.mul_one, Nat.mul_comm m x]
        omega
      calc x ^ m * x * (x + (m + 1))
          = x ^ m * (x * (x + (m + 1))) := Nat.mul_assoc _ _ _
        _ ≤ x ^ m * ((x + m) * (x + 1)) := Nat.mul_le_mul_left _ hquad
        _ = (x ^ m * (x + m)) * (x + 1) := (Nat.mul_assoc _ _ _).symm
        _ ≤ ((x + 1) ^ m * x) * (x + 1) := Nat.mul_le_mul_right (x + 1) ih
        _ = (x + 1) ^ m * (x + 1) * x := by
            rw [Nat.mul_assoc, Nat.mul_comm x (x + 1), ← Nat.mul_assoc]
  -- Factor `n` out of `Lb - n = n * (2n - 1)` and `Lb = n * (2n)`:
  let y := 2 * n - 1
  have hy1 : y ≥ 1 := by omega
  have hy_succ : y + 1 = 2 * n := by omega
  let k := b * y + 1
  let bad := (List.range (Lb ^ k)).filter (noConstPrefixDigitDn n k)
  refine ⟨k, bad, ?_, ?_⟩
  · intro r hr hnotbad q₁ q₂
    have hf : noConstPrefixDigitDn n k r = false := by
      cases hval : noConstPrefixDigitDn n k r
      · rfl
      · exact False.elim (hnotbad (List.mem_filter.mpr ⟨List.mem_range.mpr hr, hval⟩))
    exact hfixed k r hr hf q₁ q₂
  · have hlen : bad.length = (Lb - n) ^ k := noConstPrefixDigitDn_count n hn k
    rw [hlen]
    have hLb_fac : Lb = n * (y + 1) := by rw [hy_succ]; dsimp [Lb]; rw [Nat.mul_comm n (2 * n)]
    have hLbn_fac : Lb - n = n * y := by
      have : n * (y + 1) = n * y + n := by rw [Nat.mul_succ]
      omega
    have hpow_Lb : Lb ^ k = n ^ k * (y + 1) ^ k := by rw [hLb_fac, Nat.mul_pow]
    have hpow_Lbn : (Lb - n) ^ k = n ^ k * y ^ k := by rw [hLbn_fac, Nat.mul_pow]
    have hb_lt : b * y ^ k < (y + 1) ^ k := by
      have h1 := hbern y k hy1
      have h2 : b * y ^ k * y < (y + 1) ^ k * y := by
        have h3 : b * y < y + k := by dsimp [k]; omega
        calc b * y ^ k * y = y ^ k * (b * y) := by
              rw [Nat.mul_assoc, Nat.mul_comm b, Nat.mul_assoc, Nat.mul_comm y b]
          _ < y ^ k * (y + k) := Nat.mul_lt_mul_of_pos_left h3 (Nat.pow_pos (by omega))
          _ ≤ (y + 1) ^ k * y := h1
      exact Nat.lt_of_mul_lt_mul_right h2
    have hnk_pos : 0 < n ^ k := Nat.pow_pos (by omega)
    rw [hpow_Lbn, hpow_Lb]
    calc b * (n ^ k * y ^ k) = n ^ k * (b * y ^ k) := by
          rw [← Nat.mul_assoc, Nat.mul_comm b (n ^ k), Nat.mul_assoc]
      _ < n ^ k * (y + 1) ^ k := Nat.mul_lt_mul_of_pos_left hb_lt hnk_pos
      _ = 1 * (n ^ k * (y + 1) ^ k) := (Nat.one_mul _).symm
      _ ≤ a * (n ^ k * (y + 1) ^ k) := Nat.mul_le_mul_right _ ha

/-- **Universal Height `h = 1` for ALL `n ≥ 3`**:
    `0` occurs at positions `0` and `2*n - 1`, and `gcd(2*n - 1, 2*n²) = 1`. -/
theorem seqDn_height_one (n : Nat) (hn : n ≥ 3) :
    seqDn n hn 0 = 0 ∧ seqDn n hn (2 * n - 1) = 0 ∧ Nat.gcd (2 * n - 1) (2 * n * n) = 1 := by
  refine ⟨seqDn_zero n hn, ?_, ?_⟩
  · have hlt : 2 * n - 1 < 2 * n * n := by have h1 : 2 * n * 1 < 2 * n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega); omega
    have hrew : 2 * n - 1 = 2 * n * n * 0 + (2 * n - 1) := by omega
    rw [hrew, seqDn_step n hn 0 (2 * n - 1) hlt, colDn_const_2nm1 n _ hn (seqDn_lt n hn 0)]
  · -- Any `d` dividing both `2*n - 1` and `2*n*n` divides `2*n*n - (2*n - 1) * n = n`,
    -- hence divides `2*n - (2*n - 1) = 1`!
    let d := Nat.gcd (2 * n - 1) (2 * n * n)
    have hd1 : d ∣ (2 * n - 1) := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ (2 * n * n) := Nat.gcd_dvd_right _ _
    have hdn : d ∣ n := by
      have hmul : d ∣ (2 * n - 1) * n := Nat.dvd_trans hd1 (Nat.dvd_mul_right _ _)
      have hsub : 2 * n * n - (2 * n - 1) * n = n := by
        have h1 : (2 * n - 1 + 1) * n = (2 * n - 1) * n + n := by rw [Nat.add_mul, Nat.one_mul]
        have h2 : 2 * n - 1 + 1 = 2 * n := by omega
        rw [h2] at h1; omega
      rw [← hsub]; exact Nat.dvd_sub hd2 hmul
    have hd1' : d ∣ 1 := by
      have h2n : d ∣ 2 * n := Nat.dvd_trans hdn (Nat.dvd_mul_left n 2)
      have hsub : 2 * n - (2 * n - 1) = 1 := by omega
      rw [← hsub]; exact Nat.dvd_sub h2n hd1
    exact Nat.eq_one_of_dvd_one hd1'

/-- **Universal Palindromic Block `H_0` for ALL `n ≥ 3`**:
    Block `H_0` (`k = 0`) is a palindrome of length `2 * n^2`. -/
theorem colDn_block0_palindrome (n : Nat) (hn : n ≥ 3) (r : Nat) (hr : r < 2 * n * n) :
    colDn n (2 * n * n - 1 - r) 0 = colDn n r 0 := by
  let t := r / n
  let j := r % n
  have ht : t < 2 * n := div_n_lt_2n hr
  have hj : j < n := Nat.mod_lt r (by omega)
  have hr_eq : r = t * n + j := by
    have := Nat.div_add_mod r n; rw [Nat.mul_comm] at this; exact this.symm
  have hr'_eq : 2 * n * n - 1 - r = (2 * n - 1 - t) * n + (n - 1 - j) := by
    have h1 : (2 * n - 1 - t + t) * n = (2 * n - 1 - t) * n + t * n := Nat.add_mul _ _ _
    have h2 : 2 * n - 1 - t + t = 2 * n - 1 := by omega
    have h3 : (2 * n - 1) * n + n = 2 * n * n := by
      have := Nat.add_mul (2 * n - 1) 1 n; rw [Nat.one_mul] at this
      have h4 : 2 * n - 1 + 1 = 2 * n := by omega
      rw [h4] at this; exact this.symm
    rw [h2] at h1; omega
  have ht' : 2 * n - 1 - t < 2 * n := by
    have : 2 * n - 1 - t ≤ 2 * n - 1 := Nat.sub_le _ _; omega
  have hj' : n - 1 - j < n := by omega
  rw [hr'_eq, colDn_tj n (2 * n - 1 - t) (n - 1 - j) 0 hn ht' hj',
      hr_eq, colDn_tj n t j 0 hn ht hj]
  by_cases hlt : t < n
  · have hc1 : n - 0 ≤ 2 * n - 1 - t ∧ 2 * n - 1 - t ≤ 2 * n - 1 - 0 := by omega
    have hc2 : ¬ (n - 0 ≤ t ∧ t ≤ 2 * n - 1 - 0) := by omega
    rw [ite_true_of hc1, ite_false_of hc2]
    have hval : 4 * n - 2 - 2 * 0 - (2 * n - 1 - t) - (n - 1 - j) = (t + j) + n := by omega
    rw [hval, Nat.add_mod_right]
  · have hc1 : ¬ (n - 0 ≤ 2 * n - 1 - t ∧ 2 * n - 1 - t ≤ 2 * n - 1 - 0) := by omega
    have hc2 : n - 0 ≤ t ∧ t ≤ 2 * n - 1 - 0 := by omega
    rw [ite_false_of hc1, ite_true_of hc2]
    have hval : 4 * n - 2 - 2 * 0 - t - j = (2 * n - 1 - t + (n - 1 - j)) + n := by omega
    rw [hval, Nat.add_mod_right]

/-- The antimorphic involution `Θ_n(w) = (a ↦ n - 1 - a)(w)^rev` on words over `{0, ..., n - 1}`. -/
def thetaDn (n : Nat) (w : List Nat) : List Nat :=
  (w.map (fun a => n - 1 - a)).reverse

/-- Fundamental block identity for `Θ_n` (for ALL `n ≥ 3` and `k < n`):
    `Θ_n(H_k ++ [0, ..., n-1]) = H_{n - 1 - k} ++ [0, ..., n-1]`.
    Expressed index-by-index on `[0, 2*n^2 + n)`! -/
theorem colDn_theta_identity (n : Nat) (hn : n ≥ 3) (k r : Nat) (hk : k < n) (hr : r < 2 * n * n + n) :
    let val := fun a idx => if idx < 2 * n * n then colDn n idx a else idx - 2 * n * n
    n - 1 - val k (2 * n * n + n - 1 - r) = val (n - 1 - k) r := by
  dsimp only
  -- Case 1: `r < n` (first `n` entries of RHS = `r`; LHS index `2*n^2 + n - 1 - r ≥ 2*n^2`)
  by_cases hr1 : r < n
  · have hL : ¬ (2 * n * n + n - 1 - r < 2 * n * n) := by omega
    have hR : r < 2 * n * n := by have := nn_ge n hn; have := two_nn_eq_nn_add_nn n; omega
    rw [ite_false_of hL, ite_true_of hR, colDn_const_prefix n r _ hn hr1 (by omega)]
    omega
  · by_cases hr2 : r ≥ 2 * n * n
    · have hL : 2 * n * n + n - 1 - r < 2 * n * n := by have := nn_ge n hn; have := two_nn_eq_nn_add_nn n; omega
      have hL_lt : 2 * n * n + n - 1 - r < n := by omega
      have hR : ¬ (r < 2 * n * n) := by omega
      rw [ite_true_of hL, ite_false_of hR, colDn_const_prefix n _ _ hn hL_lt hk]
      omega
    · have hL : 2 * n * n + n - 1 - r < 2 * n * n := by omega
      have hR : r < 2 * n * n := by omega
      rw [ite_true_of hL, ite_true_of hR]
      let t := r / n
      let j := r % n
      have ht_lo : 1 ≤ t := by
        have := Nat.div_le_div_right (c := n) (show n ≤ r by omega)
        rwa [Nat.div_self (by omega)] at this
      have ht_hi : t < 2 * n := div_n_lt_2n hR
      have hj : j < n := Nat.mod_lt r (by omega)
      have hr_eq : r = t * n + j := by
        have := Nat.div_add_mod r n; rw [Nat.mul_comm] at this; exact this.symm
      have hr'_eq : 2 * n * n + n - 1 - r = (2 * n - t) * n + (n - 1 - j) := by
        have h1 : (2 * n - t + t) * n = (2 * n - t) * n + t * n := Nat.add_mul _ _ _
        have h2 : 2 * n - t + t = 2 * n := by omega
        rw [h2] at h1; omega
      rw [hr'_eq, colDn_tj n (2 * n - t) (n - 1 - j) k hn (by omega) (by omega),
          hr_eq, colDn_tj n t j (n - 1 - k) hn ht_hi hj]
      have hiff : (n - k ≤ 2 * n - t ∧ 2 * n - t ≤ 2 * n - 1 - k) ↔
          (n - (n - 1 - k) ≤ t ∧ t ≤ 2 * n - 1 - (n - 1 - k)) := by omega
      by_cases hc : n - k ≤ 2 * n - t ∧ 2 * n - t ≤ 2 * n - 1 - k
      · rw [ite_true_of hc, ite_true_of (hiff.mp hc)]
        let A := 4 * n - 2 - 2 * k - (2 * n - t) - (n - 1 - j)
        let B := 4 * n - 2 - 2 * (n - 1 - k) - t - j
        have hsum : A + B = 3 * n - 1 := by omega
        have hA_lt : A % n < n := Nat.mod_lt A (by omega)
        have hB_lt : B % n < n := Nat.mod_lt B (by omega)
        have hmod : (A % n + B % n) % n = n - 1 := by
          rw [← Nat.add_mod, hsum]
          have : 3 * n - 1 = (n - 1) + n * 2 := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        by_cases hlt : A % n + B % n < n
        · rw [Nat.mod_eq_of_lt hlt] at hmod; change n - 1 - A % n = B % n; omega
        · have hsub : A % n + B % n - n < n := by omega
          have hw : A % n + B % n = (A % n + B % n - n) + n := by omega
          have hmod' : ((A % n + B % n - n) + n) % n = n - 1 := by rwa [← hw]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at hmod'; omega
      · rw [ite_false_of hc, ite_false_of (fun h => hc (hiff.mpr h))]
        let A := 2 * n - t + (n - 1 - j)
        let B := t + j
        have hsum : A + B = 3 * n - 1 := by omega
        have hA_lt : A % n < n := Nat.mod_lt A (by omega)
        have hB_lt : B % n < n := Nat.mod_lt B (by omega)
        have hmod : (A % n + B % n) % n = n - 1 := by
          rw [← Nat.add_mod, hsum]
          have : 3 * n - 1 = (n - 1) + n * 2 := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        by_cases hlt : A % n + B % n < n
        · rw [Nat.mod_eq_of_lt hlt] at hmod; change n - 1 - A % n = B % n; omega
        · have hsub : A % n + B % n - n < n := by omega
          have hw : A % n + B % n = (A % n + B % n - n) + n := by omega
          have hmod' : ((A % n + B % n - n) + n) % n = n - 1 := by rwa [← hw]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at hmod'; omega

/-- Window of `seqDn n hn` of length `L` starting at `pos`. -/
def windowDn (n : Nat) (hn : n ≥ 3) (pos L : Nat) : List Nat :=
  (List.range L).map (fun i => seqDn n hn (pos + i))

def IsFactorDn (n : Nat) (hn : n ≥ 3) (w : List Nat) : Prop :=
  ∃ pos, windowDn n hn pos w.length = w

/-- Lifting `Θ_n`-duality by one level of `φ_n`:
    if `[q2, q2 + L)` is the `Θ_n`-mirror of `[q1, q1 + L)`, then `[q2 * Lb, q2 * Lb + L * Lb + n)`
    is the `Θ_n`-mirror of `[q1 * Lb, q1 * Lb + L * Lb + n)`. -/
theorem seqDn_theta_lift (n : Nat) (hn : n ≥ 3) (L q1 q2 : Nat)
    (h : ∀ u < L, n - 1 - seqDn n hn (q1 + (L - 1 - u)) = seqDn n hn (q2 + u)) :
    ∀ r < L * (2 * n * n) + n,
      n - 1 - seqDn n hn (q1 * (2 * n * n) + (L * (2 * n * n) + n - 1 - r)) =
        seqDn n hn (q2 * (2 * n * n) + r) := by
  let Lb := 2 * n * n
  have hLb : Lb ≥ 18 := two_nn_ge n hn
  have hn_lt_Lb : n < Lb := by have := nn_ge n hn; have := two_nn_eq_nn_add_nn n; omega
  intro r hr
  change r < L * Lb + n at hr
  change n - 1 - seqDn n hn (q1 * Lb + (L * Lb + n - 1 - r)) = seqDn n hn (q2 * Lb + r)
  by_cases hhi : r ≥ L * Lb
  · have hR : seqDn n hn (q2 * Lb + r) = r - L * Lb := by
      have hrew : q2 * Lb + r = Lb * (q2 + L) + (r - L * Lb) := by
        rw [Nat.mul_add, Nat.mul_comm Lb q2, Nat.mul_comm Lb L]; omega
      rw [hrew, seqDn_step n hn (q2 + L) (r - L * Lb) (by omega),
          colDn_const_prefix n (r - L * Lb) _ hn (by omega) (seqDn_lt n hn (q2 + L))]
    have hL : seqDn n hn (q1 * Lb + (L * Lb + n - 1 - r)) = L * Lb + n - 1 - r := by
      rw [Nat.mul_comm q1 Lb, seqDn_step n hn q1 _ (by omega),
          colDn_const_prefix n _ _ hn (by omega) (seqDn_lt n hn q1)]
    rw [hL, hR]; omega
  · -- Case 2: `r < L * Lb`. Write `r = u * Lb + v` with `u < L`, `v < Lb`.
    let u := r / Lb
    let v := r % Lb
    have hv : v < Lb := Nat.mod_lt r (by omega)
    have hu : u < L := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hr_eq : r = u * Lb + v := by
      have := Nat.div_add_mod r Lb; rw [Nat.mul_comm] at this; exact this.symm
    -- Subcase 2a: `v < n` (in the constant prefix `0..n-1` of block `q2 + u`,
    -- mirrored to the constant prefix `0..n-1` of block `q1 + (L - u)`)
    by_cases hvn : v < n
    · have hR : seqDn n hn (q2 * Lb + r) = v := by
        have hrew : q2 * Lb + r = Lb * (q2 + u) + v := by
          rw [Nat.mul_add, Nat.mul_comm Lb q2, Nat.mul_comm Lb u]; omega
        rw [hrew, seqDn_step n hn (q2 + u) v hv, colDn_const_prefix n v _ hn hvn (seqDn_lt n hn (q2 + u))]
      have hL : seqDn n hn (q1 * Lb + (L * Lb + n - 1 - r)) = n - 1 - v := by
        have h1 : (L - u) * Lb + u * Lb = L * Lb := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have hrew : q1 * Lb + (L * Lb + n - 1 - r) = Lb * (q1 + (L - u)) + (n - 1 - v) := by
          rw [Nat.mul_add, Nat.mul_comm Lb q1, Nat.mul_comm Lb (L - u)]; omega
        rw [hrew, seqDn_step n hn (q1 + (L - u)) (n - 1 - v) (by omega),
            colDn_const_prefix n (n - 1 - v) _ hn (by omega) (seqDn_lt n hn (q1 + (L - u)))]
      rw [hL, hR]; omega
    · -- Subcase 2b: `n ≤ v < Lb`!
      -- Apply `colDn_theta_identity` to block `k = seqDn (q1 + (L - 1 - u))` and `n - 1 - k = seqDn (q2 + u)`!
      let k := seqDn n hn (q1 + (L - 1 - u))
      have hk_lt : k < n := seqDn_lt n hn _
      have hk_dual : seqDn n hn (q2 + u) = n - 1 - k := (h u hu).symm
      have hid := colDn_theta_identity n hn k v hk_lt (by omega)
      dsimp only at hid
      have hv_lt1 : Lb + n - 1 - v < Lb := by omega
      rw [ite_true_of hv_lt1, ite_true_of hv] at hid
      have hR : seqDn n hn (q2 * Lb + r) = colDn n v (n - 1 - k) := by
        have hrew : q2 * Lb + r = Lb * (q2 + u) + v := by
          rw [Nat.mul_add, Nat.mul_comm Lb q2, Nat.mul_comm Lb u]; omega
        rw [hrew, seqDn_step n hn (q2 + u) v hv, hk_dual]
      have hL : seqDn n hn (q1 * Lb + (L * Lb + n - 1 - r)) = colDn n (Lb + n - 1 - v) k := by
        have h1 : (L - 1 - u) * Lb + u * Lb + Lb = L * Lb := by
          have : (L - 1 - u + u + 1) * Lb = L * Lb := by congr 1; omega
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this; exact this
        have hrew : q1 * Lb + (L * Lb + n - 1 - r) =
            Lb * (q1 + (L - 1 - u)) + (Lb + n - 1 - v) := by
          rw [Nat.mul_add, Nat.mul_comm Lb q1, Nat.mul_comm Lb (L - 1 - u)]; omega
        rw [hrew, seqDn_step n hn (q1 + (L - 1 - u)) (Lb + n - 1 - v) hv_lt1]
      rw [hL, hR]; exact hid

/-- **Universal `Θ_n`-Invariance of `L(x_n)` for ALL `n ≥ 3`**:
    If `w` is a factor of `x_n`, then `Θ_n(w)` is also a factor of `x_n`. -/
theorem thetaDn_isFactor (n : Nat) (hn : n ≥ 3) (w : List Nat) (hw : IsFactorDn n hn w) :
    IsFactorDn n hn (thetaDn n w) := by
  let Lb := 2 * n * n
  have hLb : Lb ≥ 18 := two_nn_ge n hn
  have hn_lt_Lb : n < Lb := by have := nn_ge n hn; have := two_nn_eq_nn_add_nn n; omega
  have hprefix_mirror : ∀ m, ∃ p1, ∀ u < Lb ^ m,
      n - 1 - seqDn n hn (p1 + (Lb ^ m - 1 - u)) = seqDn n hn u := by
    intro m
    induction m with
    | zero =>
      refine ⟨n - 1, fun u hu => ?_⟩
      have hu0 : u = 0 := by simp at hu; omega
      subst hu0; simp only [Nat.pow_zero, Nat.sub_self, Nat.add_zero]
      have h1 : seqDn n hn (n - 1) = n - 1 := by
        have hrew : n - 1 = 2 * n * n * 0 + (n - 1) := by omega
        conv => lhs; rw [hrew]
        rw [seqDn_step n hn 0 (n - 1) (by omega), colDn_const_prefix n (n - 1) _ hn (by omega) (seqDn_lt n hn 0)]
      rw [h1, seqDn_zero, Nat.sub_self]
    | succ m ih =>
      obtain ⟨p1, hp1⟩ := ih
      have hlift := seqDn_theta_lift n hn (Lb ^ m) p1 0 (by simpa using hp1)
      refine ⟨p1 * Lb + n, fun u hu => ?_⟩
      have hpow : Lb ^ (m + 1) = Lb ^ m * Lb := Nat.pow_succ Lb m
      have hstep := hlift u (by rw [← hpow]; omega)
      simp only [Nat.zero_mul, Nat.zero_add] at hstep
      rw [← hpow] at hstep
      have hidx : p1 * Lb + n + (Lb ^ (m + 1) - 1 - u) = p1 * Lb + (Lb ^ (m + 1) + n - 1 - u) := by
        omega
      rw [hidx]; exact hstep
  obtain ⟨pos, hwin⟩ := hw
  have hex_pow : ∀ N, ∃ m, N ≤ Lb ^ m := by
    intro N
    induction N with
    | zero => exact ⟨0, by simp⟩
    | succ N ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨m + 1, ?_⟩
      rw [Nat.pow_succ]
      have h1 : Lb ^ m * 2 ≤ Lb ^ m * Lb := Nat.mul_le_mul_left _ (by omega)
      have h2 : 1 ≤ Lb ^ m := Nat.one_le_pow _ _ (by omega)
      omega
  obtain ⟨m, hm⟩ := hex_pow (pos + w.length)
  obtain ⟨p1, hp1⟩ := hprefix_mirror m
  refine ⟨p1 + (Lb ^ m - pos - w.length), ?_⟩
  have hlen : (thetaDn n w).length = w.length := by simp [thetaDn]
  rw [hlen]
  apply List.ext_getElem
  · simp [windowDn, thetaDn]
  · intro i hi1 hi2
    have hi : i < w.length := by simp [windowDn] at hi1; exact hi1
    simp only [windowDn, List.getElem_map, List.getElem_range]
    have hget_theta : (thetaDn n w)[i]'hi2 = n - 1 - w[w.length - 1 - i]'(by omega) := by
      simp only [thetaDn, List.getElem_reverse, List.length_map, List.getElem_map]
    rw [hget_theta]
    have hw_get : w[w.length - 1 - i]'(by omega) = seqDn n hn (pos + (w.length - 1 - i)) := by
      have h1 : (windowDn n hn pos w.length)[w.length - 1 - i]'(by simp [windowDn]; omega) =
          seqDn n hn (pos + (w.length - 1 - i)) := by simp [windowDn]
      have h2 : (windowDn n hn pos w.length)[w.length - 1 - i]'(by simp [windowDn]; omega) =
          w[w.length - 1 - i]'(by omega) := by
        congr 1
      rw [← h2]; exact h1
    rw [hw_get]
    let u := pos + (w.length - 1 - i)
    have hu : u < Lb ^ m := by omega
    have hmir := hp1 u hu
    have hlt : seqDn n hn (p1 + (Lb ^ m - 1 - u)) < n := seqDn_lt n hn _
    have hidx_eq : p1 + (Lb ^ m - pos - w.length) + i = p1 + (Lb ^ m - 1 - u) := by omega
    rw [hidx_eq, ← hmir]; omega

/-! ### Part 3b: Universal Exact Mod-`(2n²)` Synchronization Length = `n² - n + 1` (ALL `n ≥ 4`) -/

/-- Inside a single permutation (`(u + 1) % n ≠ 0`), `inC1` is constant. -/
private theorem inC1_succ_of_not_dvd (n : Nat) (hn : n ≥ 3) (u : Nat) (hne : (u + 1) % n ≠ 0) :
    inC1 n hn (u + 1) = inC1 n hn u := by
  unfold inC1; dsimp only
  let Lb := 2 * n * n
  have hr_lt : u % Lb < Lb := Nat.mod_lt u (two_nn_pos hn)
  have hr_mod : u % Lb % n = u % n := Nat.mod_mod_of_dvd u (n_dvd_two_nn n)
  have hj_lt : u % n + 1 < n := by
    have hu_eq : u = n * (u / n) + u % n := (Nat.div_add_mod u n).symm
    have hmod : (u + 1) % n = (u % n + 1) % n := by
      conv => lhs; rw [hu_eq, Nat.add_assoc, Nat.mul_add_mod]
    have hlt : u % n < n := Nat.mod_lt u (by omega)
    by_cases h : u % n + 1 < n
    · exact h
    · exfalso; apply hne; rw [hmod, show u % n + 1 = n by omega, Nat.mod_self]
  have hr_eq : u % Lb = (u % Lb / n) * n + u % n := by
    have := Nat.div_add_mod (u % Lb) n; rw [hr_mod, Nat.mul_comm] at this; exact this.symm
  have ht_lt : u % Lb / n < 2 * n := div_n_lt_2n hr_lt
  have hr1_lt : u % Lb + 1 < Lb := by
    have h1 : (u % Lb / n + 1) * n ≤ 2 * n * n := Nat.mul_le_mul_right n (by omega)
    have h2 : (u % Lb / n + 1) * n = (u % Lb / n) * n + n := by rw [Nat.add_mul, Nat.one_mul]
    change u % Lb + 1 < 2 * n * n; omega
  have hu_eq : u = Lb * (u / Lb) + u % Lb := (Nat.div_add_mod u Lb).symm
  have hdiv1 : (u + 1) / Lb = u / Lb := by
    conv => lhs; rw [hu_eq, Nat.add_assoc, Nat.mul_add_div (two_nn_pos hn)]
    rw [Nat.div_eq_of_lt hr1_lt, Nat.add_zero]
  have hmod1 : (u + 1) % Lb = u % Lb + 1 := by
    conv => lhs; rw [hu_eq, Nat.add_assoc, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hr1_lt
  have ht1_eq : (u % Lb + 1) / n = u % Lb / n := by
    conv => lhs; rw [hr_eq, Nat.add_assoc, Nat.mul_comm _ n]
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj_lt, Nat.add_zero]
  change decide (n - seqDn n hn ((u + 1) / Lb) ≤ (u + 1) % Lb / n ∧
      (u + 1) % Lb / n ≤ 2 * n - 1 - seqDn n hn ((u + 1) / Lb)) =
    decide (n - seqDn n hn (u / Lb) ≤ u % Lb / n ∧
      u % Lb / n ≤ 2 * n - 1 - seqDn n hn (u / Lb))
  rw [hdiv1, hmod1, ht1_eq]

private theorem sync_diff_bdy (n : Nat) (hn4 : n ≥ 4) (m : Nat) :
    ((seqDn n (by omega) (m + 1) + n - seqDn n (by omega) m) % n = 1 ∨
     (seqDn n (by omega) (m + 1) + n - seqDn n (by omega) m) % n = n - 1) ↔ (m + 1) % n ≠ 0 := by
  have hd := seqDn_step_diff n (by omega) m
  dsimp only at hd
  constructor
  · intro h
    apply Classical.byContradiction; intro hz
    have hz' : (m + 1) % n = 0 := Classical.byContradiction hz
    rw [ite_false_of (fun hne => hne hz')] at hd
    split at hd
    · rcases h with h1 | h2 <;> omega
    · cases hc : inC1 n (by omega) m
      · rw [hc] at hd; simp only [Bool.false_eq_true, ↓reduceIte] at hd; rcases h with h1 | h2 <;> omega
      · rw [hc] at hd; simp only [↓reduceIte] at hd; rcases h with h1 | h2 <;> omega
  · intro hne
    rw [ite_true_of hne] at hd
    cases hc : inC1 n (by omega) m
    · rw [hc] at hd; simp only [Bool.false_eq_true, ↓reduceIte] at hd; left; exact hd
    · rw [hc] at hd; simp only [↓reduceIte] at hd; right; exact hd

private theorem sync_diff_c1 (n : Nat) (hn4 : n ≥ 4) (m : Nat) (hne : (m + 1) % n ≠ 0) :
    inC1 n (by omega) m = true ↔ (seqDn n (by omega) (m + 1) + n - seqDn n (by omega) m) % n = n - 1 := by
  have hd := seqDn_step_diff n (by omega) m
  dsimp only at hd; rw [ite_true_of hne] at hd
  cases hc : inC1 n (by omega) m
  · rw [hc] at hd; simp only [Bool.false_eq_true, ↓reduceIte] at hd
    constructor
    · intro h; cases h
    · intro h; omega
  · rw [hc] at hd; simp only [↓reduceIte] at hd
    constructor
    · intro _; exact hd
    · intro _; rfl

private theorem sync_diff_R (n : Nat) (hn4 : n ≥ 4) (m : Nat) (hz : (m + 1) % n = 0) :
    seqDn n (by omega) m = seqDn n (by omega) (m + 1) ↔ inC1 n (by omega) m ≠ inC1 n (by omega) (m + 1) := by
  have hd := seqDn_step_diff n (by omega) m
  dsimp only at hd; rw [ite_false_of (fun hne => hne hz)] at hd
  have hlt1 : seqDn n (by omega) m < n := seqDn_lt n (by omega) m
  have hlt2 : seqDn n (by omega) (m + 1) < n := seqDn_lt n (by omega) (m + 1)
  have hd0 : (seqDn n (by omega) (m + 1) + n - seqDn n (by omega) m) % n = 0 ↔
      seqDn n (by omega) m = seqDn n (by omega) (m + 1) := by
    constructor
    · intro h0
      by_cases hle : seqDn n (by omega) m ≤ seqDn n (by omega) (m + 1)
      · have h1 : seqDn n (by omega) (m + 1) + n - seqDn n (by omega) m =
            (seqDn n (by omega) (m + 1) - seqDn n (by omega) m) + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
    · intro he; rw [he]; have : seqDn n (by omega) (m + 1) + n - seqDn n (by omega) (m + 1) = n := by omega
      rw [this, Nat.mod_self]
  split at hd
  · rename_i hne
    exact ⟨fun _ => hne, fun _ => hd0.mp hd⟩
  · rename_i hsame
    have hsame' : inC1 n (by omega) m = inC1 n (by omega) (m + 1) := Classical.byContradiction hsame
    cases hc : inC1 n (by omega) m
    · rw [hc] at hd hsame'; simp only [Bool.false_eq_true, ↓reduceIte] at hd
      exact ⟨fun he => absurd (hd0.mpr he) (by omega), fun hne => False.elim (hne hsame')⟩
    · rw [hc] at hd hsame'; simp only [↓reduceIte] at hd
      exact ⟨fun he => absurd (hd0.mpr he) (by omega), fun hne => False.elim (hne hsame')⟩

private theorem sync_pos_info (n : Nat) (hn : n ≥ 3) (i j q : Nat) (hj : j < n) (hij : i % n = j) :
    let Lb := 2 * n * n
    let m := n - 1 - j
    (i + m + q * n + 1) % n = 0 ∧
    (i + m + q * n) % n = n - 1 ∧
    ((i + m + q * n) % Lb) / n = ((i % Lb) / n + q) % (2 * n) ∧
    ((i + m + q * n + 1) % Lb) / n = ((i % Lb) / n + q + 1) % (2 * n) := by
  let Lb := 2 * n * n
  let m := n - 1 - j
  have hi_eq : i = n * (i / n) + j := by rw [← hij]; exact (Nat.div_add_mod i n).symm
  have hi_mod : i % Lb = (i % Lb / n) * n + j := by
    have h1 := Nat.div_add_mod (i % Lb) n
    have h2 : i % Lb % n = j := by rw [← hij]; exact Nat.mod_mod_of_dvd i (n_dvd_two_nn n)
    rw [h2, Nat.mul_comm] at h1; exact h1.symm
  have h1 : (i + m + q * n) % n = n - 1 := by
    have hrew : i + m + q * n = n * (i / n + q) + (n - 1) := by
      rw [Nat.mul_add, Nat.mul_comm n q]; omega
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h2 : (i + m + q * n + 1) % n = 0 := by
    have hrew : i + m + q * n + 1 = n * (i / n + q + 1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm n q]; omega
    rw [hrew, Nat.mul_mod_right]
  have h3 : ((i + m + q * n) % Lb) / n = ((i % Lb) / n + q) % (2 * n) := by
    have hLb_eq : i = Lb * (i / Lb) + i % Lb := (Nat.div_add_mod i Lb).symm
    have hmod_add : (i + m + q * n) % Lb = ((i % Lb / n + q) * n + (n - 1)) % Lb := by
      have hrew : i + m + q * n = Lb * (i / Lb) + ((i % Lb / n + q) * n + (n - 1)) := by
        rw [Nat.add_mul]; omega
      rw [hrew, Nat.mul_add_mod]
    rw [hmod_add]
    let X := i % Lb / n + q
    have hX : X = (2 * n) * (X / (2 * n)) + X % (2 * n) := (Nat.div_add_mod X (2 * n)).symm
    have hrew : X * n + (n - 1) = Lb * (X / (2 * n)) + ((X % (2 * n)) * n + (n - 1)) := by
      have hXmul : X * n = Lb * (X / (2 * n)) + (X % (2 * n)) * n := by
        conv => lhs; rw [hX]
        rw [Nat.add_mul, Nat.mul_assoc]
        congr 1; change 2 * n * (X / (2 * n) * n) = 2 * n * n * (X / (2 * n))
        rw [Nat.mul_comm (X / (2 * n)) n, ← Nat.mul_assoc]
      omega
    have hlt_rem : (X % (2 * n)) * n + (n - 1) < Lb := by
      have hltX : X % (2 * n) < 2 * n := Nat.mod_lt X (by omega)
      have hmul : (X % (2 * n) + 1) * n ≤ 2 * n * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; change _ < 2 * n * n; omega
    change (X * n + (n - 1)) % Lb / n = X % (2 * n)
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem, Nat.mul_comm _ n,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have h4 : ((i + m + q * n + 1) % Lb) / n = ((i % Lb) / n + q + 1) % (2 * n) := by
    have hLb_eq : i = Lb * (i / Lb) + i % Lb := (Nat.div_add_mod i Lb).symm
    have hmod_add : (i + m + q * n + 1) % Lb = ((i % Lb / n + q + 1) * n) % Lb := by
      have hrew : i + m + q * n + 1 = Lb * (i / Lb) + (i % Lb / n + q + 1) * n := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      rw [hrew, Nat.mul_add_mod]
    rw [hmod_add]
    let X := i % Lb / n + q + 1
    have hX : X = (2 * n) * (X / (2 * n)) + X % (2 * n) := (Nat.div_add_mod X (2 * n)).symm
    have hrew : X * n = Lb * (X / (2 * n)) + (X % (2 * n)) * n := by
      conv => lhs; rw [hX]
      rw [Nat.add_mul, Nat.mul_assoc]
      congr 1; change 2 * n * (X / (2 * n) * n) = 2 * n * n * (X / (2 * n))
      rw [Nat.mul_comm (X / (2 * n)) n, ← Nat.mul_assoc]
    have hlt_rem : (X % (2 * n)) * n < Lb := by
      have hltX : X % (2 * n) < 2 * n := Nat.mod_lt X (by omega)
      have hmul : (X % (2 * n) + 1) * n ≤ 2 * n * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; change _ < 2 * n * n; omega
    change (X * n) % Lb / n = X % (2 * n)
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem, Nat.mul_div_cancel _ (by omega)]
  exact ⟨h2, h1, h3, h4⟩

private theorem sync_solve_R_C0_C1 (n : Nat) (hn : n ≥ 3) (i j q : Nat)
    (hj : j < n) (hij : i % n = j)
    (hc0 : inC1 n hn (i + (n - 1 - j) + q * n) = false)
    (hc1 : inC1 n hn (i + (n - 1 - j) + q * n + 1) = true) :
    ((i % (2 * n * n)) / n + q) % (2 * n) = (seqDn n hn (i + (n - 1 - j) + q * n) + 1) % n := by
  let Lb := 2 * n * n
  let pos := i + (n - 1 - j) + q * n
  let T := (pos % Lb) / n
  have hinf := sync_pos_info n hn i j q hj hij
  have hT_eq : T = ((i % Lb) / n + q) % (2 * n) := hinf.2.2.1
  have hT_lt2n : T < 2 * n := div_n_lt_2n (Nat.mod_lt pos (two_nn_pos hn))
  have hT_lt_n : T < n := by
    have h0' : ¬ (n - seqDn n hn (pos / Lb) ≤ T ∧ T ≤ 2 * n - 1 - seqDn n hn (pos / Lb)) :=
      of_decide_eq_false hc0
    have h1' : n - seqDn n hn ((pos + 1) / Lb) ≤ ((pos + 1) % Lb) / n ∧
        ((pos + 1) % Lb) / n ≤ 2 * n - 1 - seqDn n hn ((pos + 1) / Lb) :=
      of_decide_eq_true hc1
    have hT1_mod : ((pos + 1) % Lb) / n = (T + 1) % (2 * n) := by
      change ((i + (n - 1 - j) + q * n + 1) % Lb) / n = (T + 1) % (2 * n)
      rw [hinf.2.2.2, hT_eq]
      conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hk1_lt : seqDn n hn ((pos + 1) / Lb) < n := seqDn_lt n hn _
    have hT_ne : T + 1 ≠ 2 * n := by
      intro h2n; rw [hT1_mod, h2n, Nat.mod_self] at h1'; omega
    have hT1_lt : T + 1 < 2 * n := by omega
    have hpos_r : pos % Lb = T * n + (n - 1) := by
      have h1 := Nat.div_add_mod (pos % Lb) n
      have hm : pos % Lb % n = n - 1 := by
        rw [Nat.mod_mod_of_dvd pos (n_dvd_two_nn n)]; exact hinf.2.1
      rw [hm, Nat.mul_comm] at h1; exact h1.symm
    have hr1_lt : pos % Lb + 1 < Lb := by
      have h1 : (T + 1) * n ≤ (2 * n - 1) * n := Nat.mul_le_mul_right n (by omega)
      have h2 : (T + 1) * n = T * n + n := by rw [Nat.add_mul, Nat.one_mul]
      have h3 : (2 * n - 1) * n + n = 2 * n * n := by
        have h := Nat.add_mul (2 * n - 1) 1 n; rw [Nat.one_mul, show 2 * n - 1 + 1 = 2 * n by omega] at h; exact h.symm
      change pos % Lb + 1 < 2 * n * n; omega
    have hsame_q : (pos + 1) / Lb = pos / Lb := by
      have hdm : pos = Lb * (pos / Lb) + pos % Lb := (Nat.div_add_mod pos Lb).symm
      conv => lhs; rw [hdm, Nat.add_assoc, Nat.mul_add_div (two_nn_pos hn)]
      rw [Nat.div_eq_of_lt hr1_lt, Nat.add_zero]
    rw [hT1_mod, Nat.mod_eq_of_lt hT1_lt, hsame_q] at h1'
    omega
  have hval : seqDn n hn pos = (T + (n - 1)) % n := by
    have hv := seqDn_at_tj n hn pos
    dsimp only at hv
    have h0' : ¬ (n - seqDn n hn (pos / Lb) ≤ T ∧ T ≤ 2 * n - 1 - seqDn n hn (pos / Lb)) :=
      of_decide_eq_false hc0
    have hpos_mod : pos % n = n - 1 := hinf.2.1
    rw [ite_false_of h0', hpos_mod] at hv; exact hv
  rw [← hT_eq, hval, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : T + (n - 1) + 1 = T + n := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hT_lt_n]

private theorem sync_solve_R_C1_C0 (n : Nat) (hn : n ≥ 3) (i j q : Nat)
    (hj : j < n) (hij : i % n = j)
    (hc1 : inC1 n hn (i + (n - 1 - j) + q * n) = true)
    (hc0 : inC1 n hn (i + (n - 1 - j) + q * n + 1) = false) :
    ((i % (2 * n * n)) / n + q + 1) % (2 * n) =
      let u := seqDn n hn (i + (n - 1 - j) + q * n + 1)
      if u = 0 then 0 else n + u := by
  let Lb := 2 * n * n
  let pos := i + (n - 1 - j) + q * n
  let T' := ((pos + 1) % Lb) / n
  have hinf := sync_pos_info n hn i j q hj hij
  have hT'_eq : T' = ((i % Lb) / n + q + 1) % (2 * n) := hinf.2.2.2
  have hT'_lt2n : T' < 2 * n := div_n_lt_2n (Nat.mod_lt (pos + 1) (two_nn_pos hn))
  have hval : seqDn n hn (pos + 1) = T' % n := by
    have hv := seqDn_at_tj n hn (pos + 1)
    dsimp only at hv
    have h0' : ¬ (n - seqDn n hn ((pos + 1) / Lb) ≤ T' ∧ T' ≤ 2 * n - 1 - seqDn n hn ((pos + 1) / Lb)) :=
      of_decide_eq_false hc0
    have hpos1_mod : (pos + 1) % n = 0 := hinf.1
    rw [ite_false_of h0', hpos1_mod, Nat.add_zero] at hv; exact hv
  have hT'_range : T' = 0 ∨ n < T' := by
    by_cases hT'0 : T' = 0
    · left; exact hT'0
    · right
      have h1' : n - seqDn n hn (pos / Lb) ≤ (pos % Lb) / n ∧
          (pos % Lb) / n ≤ 2 * n - 1 - seqDn n hn (pos / Lb) := of_decide_eq_true hc1
      have h0' : ¬ (n - seqDn n hn ((pos + 1) / Lb) ≤ T' ∧ T' ≤ 2 * n - 1 - seqDn n hn ((pos + 1) / Lb)) :=
        of_decide_eq_false hc0
      have hpos1_r : (pos + 1) % Lb = T' * n := by
        have h1 := Nat.div_add_mod ((pos + 1) % Lb) n
        have hm : (pos + 1) % Lb % n = 0 := by
          rw [Nat.mod_mod_of_dvd (pos + 1) (n_dvd_two_nn n)]; exact hinf.1
        rw [hm, Nat.add_zero, Nat.mul_comm] at h1; exact h1.symm
      have hpos1_pos : 0 < (pos + 1) % Lb := by rw [hpos1_r]; exact Nat.mul_pos (by omega) (by omega)
      have hpos1_lt : (pos + 1) % Lb < Lb := Nat.mod_lt (pos + 1) (two_nn_pos hn)
      have hpos_eq : pos = Lb * ((pos + 1) / Lb) + ((pos + 1) % Lb - 1) := by
        have hdm := (Nat.div_add_mod (pos + 1) Lb).symm; omega
      have hsame_q : (pos + 1) / Lb = pos / Lb := by
        have hlt_sub : (pos + 1) % Lb - 1 < Lb := by omega
        have hLb_pos : 0 < Lb := two_nn_pos hn
        conv => rhs; rw [hpos_eq, Nat.mul_add_div hLb_pos]
        rw [Nat.div_eq_of_lt hlt_sub]; omega
      have hT_pred : (pos % Lb) / n + 1 = T' := by
        have hpos_mod : pos % Lb = (pos + 1) % Lb - 1 := by
          conv => lhs; rw [hpos_eq, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hpos_mod, hpos1_r]
        have hsub : T' * n - 1 = (T' - 1) * n + (n - 1) := by
          have h := Nat.add_mul (T' - 1) 1 n; rw [Nat.one_mul, show T' - 1 + 1 = T' by omega] at h; omega
        rw [hsub, Nat.mul_comm _ n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        omega
      rw [hsame_q] at h0'
      have hk_lt : seqDn n hn (pos / Lb) < n := seqDn_lt n hn _
      omega
  dsimp only
  change ((i % Lb) / n + q + 1) % (2 * n) = if seqDn n hn (pos + 1) = 0 then 0 else n + seqDn n hn (pos + 1)
  rw [← hT'_eq, hval]
  rcases hT'_range with h0 | hgt
  · simp [h0]
  · have hmod_T' : T' % n = T' - n := by
      have hw : T' = (T' - n) + n := by omega
      conv => lhs; rw [hw]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_T']; split <;> omega

private theorem sync_solve_pure_C0 (n : Nat) (hn4 : n ≥ 4) (i j : Nat)
    (hj : j < n) (hij : i % n = j)
    (hall0 : ∀ d ≤ n * n - n, inC1 n (by omega) (i + d) = false) :
    (i % (2 * n * n)) / n =
      let u := (seqDn n (by omega) i + n - j) % n
      if u = 0 then 0 else n + u := by
  have hn : n ≥ 3 := by omega
  let Lb := 2 * n * n
  let t := (i % Lb) / n
  have ht_lt : t < 2 * n := div_n_lt_2n (Nat.mod_lt i (two_nn_pos hn))
  have ht_range : t = 0 ∨ n < t := by
    apply Classical.byContradiction; intro hbad
    by_cases htn : t = n
    · have h0 := hall0 0 (by omega); simp only [Nat.add_zero] at h0
      have hneg : ¬ (n - seqDn n hn (i / Lb) ≤ t ∧ t ≤ 2 * n - 1 - seqDn n hn (i / Lb)) :=
        of_decide_eq_false h0
      have hk := seqDn_lt n hn (i / Lb)
      exact hneg ⟨by omega, by omega⟩
    · have ht_ge0 : 0 ≤ t := Nat.zero_le t
      have ht_ne0 : t ≠ 0 := fun h => hbad (Or.inl h)
      have ht_le_n : t ≤ n := by apply Classical.byContradiction; intro h; exact hbad (Or.inr (by omega))
      have ht_mid : 1 ≤ t ∧ t < n := ⟨by omega, by omega⟩
      let q := n - t - 1
      have hq : q < n - 1 := by omega
      have hd_le : (n - 1 - j) + q * n + 1 ≤ n * n - n := by
        have hmul : q * n ≤ (n - 2) * n := Nat.mul_le_mul_right n (by omega)
        have h1 : (n - 2) * n + n = (n - 1) * n := by
          have := Nat.add_mul (n - 2) 1 n; rw [Nat.one_mul, show n - 2 + 1 = n - 1 by omega] at this; exact this.symm
        have h2 : (n - 1) * n = n * n - n := by rw [Nat.sub_mul, Nat.one_mul]
        omega
      have h0 := hall0 ((n - 1 - j) + q * n + 1) hd_le
      have hinf := sync_pos_info n hn i j q hj hij
      have hT_n : ((i + ((n - 1 - j) + q * n + 1)) % Lb) / n = n := by
        rw [show i + ((n - 1 - j) + q * n + 1) = i + (n - 1 - j) + q * n + 1 by omega, hinf.2.2.2]
        have : (i % Lb) / n + q + 1 = n := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hneg : ¬ (n - seqDn n hn ((i + ((n - 1 - j) + q * n + 1)) / Lb) ≤
            ((i + ((n - 1 - j) + q * n + 1)) % Lb) / n ∧
          ((i + ((n - 1 - j) + q * n + 1)) % Lb) / n ≤
            2 * n - 1 - seqDn n hn ((i + ((n - 1 - j) + q * n + 1)) / Lb)) :=
        of_decide_eq_false h0
      rw [hT_n] at hneg
      have hk := seqDn_lt n hn ((i + ((n - 1 - j) + q * n + 1)) / Lb)
      exact hneg ⟨by omega, by omega⟩
  have hval : seqDn n hn i = (t + j) % n := by
    have hv := seqDn_at_tj n hn i; dsimp only at hv
    have h0 := hall0 0 (by omega); simp only [Nat.add_zero] at h0
    have hneg : ¬ (n - seqDn n hn (i / Lb) ≤ t ∧ t ≤ 2 * n - 1 - seqDn n hn (i / Lb)) :=
      of_decide_eq_false h0
    rw [ite_false_of hneg, hij] at hv; exact hv
  have hu_eq : (seqDn n hn i + n - j) % n = t % n := by
    rw [hval]
    have h1 : ((t + j) % n + n - j + j) % n = (t + j) % n := by
      have : (t + j) % n + n - j + j = (t + j) % n + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_mod]
    let x := ((t + j) % n + n - j) % n
    let y := t % n
    have hx : x < n := Nat.mod_lt _ (by omega)
    have hy : y < n := Nat.mod_lt _ (by omega)
    have hxy : (x + j) % n = (y + j) % n := by
      calc (x + j) % n = ((t + j) % n + n - j + j) % n := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (t + j) % n := h1
        _ = (y + j) % n := by conv => rhs; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    by_cases hxj : x + j < n <;> by_cases hyj : y + j < n
    · rw [Nat.mod_eq_of_lt hxj, Nat.mod_eq_of_lt hyj] at hxy; omega
    · rw [Nat.mod_eq_of_lt hxj] at hxy
      have hw : y + j = (y + j - n) + n := by omega
      have hxy' : x + j = ((y + j - n) + n) % n := by rwa [← hw]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hxy'; omega
    · rw [Nat.mod_eq_of_lt hyj] at hxy
      have hw : x + j = (x + j - n) + n := by omega
      have hxy' : ((x + j - n) + n) % n = y + j := by rwa [← hw]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hxy'; omega
    · have hwx : x + j = (x + j - n) + n := by omega
      have hwy : y + j = (y + j - n) + n := by omega
      have hxy' : ((x + j - n) + n) % n = ((y + j - n) + n) % n := by rwa [← hwx, ← hwy]
      rw [Nat.add_mod_right, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hxy'; omega
  dsimp only; rw [hu_eq]
  rcases ht_range with ht0 | htgt
  · change t = _; simp [ht0]
  · have hmod_t : t % n = t - n := by
      have hw : t = (t - n) + n := by omega
      conv => lhs; rw [hw]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    change t = _; rw [hmod_t]; split <;> omega

private theorem sync_solve_pure_C1 (n : Nat) (hn4 : n ≥ 4) (i j : Nat)
    (hj : j < n) (hij : i % n = j)
    (hall1 : ∀ d ≤ n * n - n, inC1 n (by omega) (i + d) = true) :
    (i % (2 * n * n)) / n =
      let u := (seqDn n (by omega) i + 2 + j) % n
      if u = 0 then n else u := by
  have hn : n ≥ 3 := by omega
  let Lb := 2 * n * n
  let t := (i % Lb) / n
  let k := seqDn n hn (i / Lb)
  have hk : k < n := seqDn_lt n hn _
  have ht_lt : t < 2 * n := div_n_lt_2n (Nat.mod_lt i (two_nn_pos hn))
  have hc0 : n - k ≤ t ∧ t ≤ 2 * n - 1 - k := by
    have h0 := hall1 0 (by omega); simp only [Nat.add_zero] at h0
    exact of_decide_eq_true h0
  have ht_eq : t = n - k := by
    apply Classical.byContradiction; intro hne
    let q := 2 * n - 1 - k - t
    have hq : q < n - 1 := by omega
    have hd_le : (n - 1 - j) + q * n + 1 ≤ n * n - n := by
      have hmul : q * n ≤ (n - 2) * n := Nat.mul_le_mul_right n (by omega)
      have h1 : (n - 2) * n + n = (n - 1) * n := by
        have := Nat.add_mul (n - 2) 1 n; rw [Nat.one_mul, show n - 2 + 1 = n - 1 by omega] at this; exact this.symm
      have h2 : (n - 1) * n = n * n - n := by rw [Nat.sub_mul, Nat.one_mul]
      omega
    have h1 := hall1 ((n - 1 - j) + q * n + 1) hd_le
    have hinf := sync_pos_info n hn i j q hj hij
    have hT'_mod : ((i + ((n - 1 - j) + q * n + 1)) % Lb) / n = (2 * n - k) % (2 * n) := by
      rw [show i + ((n - 1 - j) + q * n + 1) = i + (n - 1 - j) + q * n + 1 by omega, hinf.2.2.2]
      change (t + q + 1) % (2 * n) = (2 * n - k) % (2 * n)
      congr 1; omega
    have hc1 : n - seqDn n hn ((i + ((n - 1 - j) + q * n + 1)) / Lb) ≤
          ((i + ((n - 1 - j) + q * n + 1)) % Lb) / n ∧
        ((i + ((n - 1 - j) + q * n + 1)) % Lb) / n ≤
          2 * n - 1 - seqDn n hn ((i + ((n - 1 - j) + q * n + 1)) / Lb) :=
      of_decide_eq_true h1
    rw [hT'_mod] at hc1
    by_cases hk0 : k = 0
    · rw [hk0, Nat.sub_zero, Nat.mod_self] at hc1
      have hk' := seqDn_lt n hn ((i + ((n - 1 - j) + q * n + 1)) / Lb)
      omega
    · have hT'_lt : 2 * n - k < 2 * n := by omega
      rw [Nat.mod_eq_of_lt hT'_lt] at hc1
      have hsame_q : (i + ((n - 1 - j) + q * n + 1)) / Lb = i / Lb := by
        have hi_r : i % Lb = t * n + j := by
          have h := Nat.div_add_mod (i % Lb) n
          have hm : i % Lb % n = j := by rw [← hij]; exact Nat.mod_mod_of_dvd i (n_dvd_two_nn n)
          rw [hm, Nat.mul_comm] at h; exact h.symm
        have hsum_r : i % Lb + ((n - 1 - j) + q * n + 1) = (2 * n - k) * n := by
          have h2 : t + q + 1 = 2 * n - k := by omega
          have h : (2 * n - k) * n = t * n + q * n + n := by
            rw [← h2, Nat.add_mul, Nat.add_mul, Nat.one_mul]
          omega
        have hlt_Lb : i % Lb + ((n - 1 - j) + q * n + 1) < Lb := by
          rw [hsum_r]
          have h1 : (2 * n - k) * n ≤ (2 * n - 1) * n := Nat.mul_le_mul_right n (by omega)
          have h2 : (2 * n - 1) * n + n = 2 * n * n := by
            have h := Nat.add_mul (2 * n - 1) 1 n; rw [Nat.one_mul, show 2 * n - 1 + 1 = 2 * n by omega] at h; exact h.symm
          change _ < 2 * n * n; omega
        have hi_eq : i = Lb * (i / Lb) + i % Lb := (Nat.div_add_mod i Lb).symm
        conv => lhs; rw [hi_eq, Nat.add_assoc, Nat.mul_add_div (two_nn_pos hn)]
        rw [Nat.div_eq_of_lt hlt_Lb, Nat.add_zero]
      rw [hsame_q] at hc1; change n - k ≤ 2 * n - k ∧ 2 * n - k ≤ 2 * n - 1 - k at hc1; omega
  have hval : seqDn n hn i = (4 * n - 2 - 2 * k - t - j) % n := by
    have hv := seqDn_at_tj n hn i; dsimp only at hv
    rw [ite_true_of hc0, hij] at hv; exact hv
  have hmod_u : (seqDn n hn i + 2 + j) % n = t % n := by
    rw [hval, Nat.add_assoc]
    have h1 : ((4 * n - 2 - 2 * k - t - j) % n + (2 + j)) % n =
        (4 * n - 2 - 2 * k - t - j + (2 + j)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : 4 * n - 2 - 2 * k - t - j + (2 + j) = t + n * 2 := by omega
    rw [h2, Nat.add_mul_mod_self_left]
  dsimp only; change t = _; rw [hmod_u]
  by_cases htn : t = n
  · rw [htn, Nat.mod_self]; simp
  · have ht_lt_n : t < n := by omega
    rw [Nat.mod_eq_of_lt ht_lt_n]; split <;> omega

/-- **Universal Mod-`(2n²)` Synchronization Upper Bound (ALL `n ≥ 4`)**:
    Any factor of length `n² - n + 1` in `x_n` uniquely determines its starting position mod `2n²`!
    (Combined with `sync_length_7` for `n = 3` in `SyncAndSymmetry.lean`, this establishes the exact
    synchronization length `n² - n + 1` for EVERY `n ≥ 3`.) -/
theorem seqDn_sync_le (n : Nat) (hn4 : n ≥ 4) (i1 i2 : Nat)
    (heq : ∀ d < n * n - n + 1, seqDn n (by omega) (i1 + d) = seqDn n (by omega) (i2 + d)) :
    i1 % (2 * n * n) = i2 % (2 * n * n) := by
  have hn : n ≥ 3 := by omega
  let Lb := 2 * n * n
  let sL := n * n - n + 1
  have hsL : n + 3 ≤ sL := sL_ge_n_add_3 hn4
  let j1 := i1 % n
  let j2 := i2 % n
  have hj1 : j1 < n := Nat.mod_lt i1 (by omega)
  have hj2 : j2 < n := Nat.mod_lt i2 (by omega)
  have hj_eq : j1 = j2 := by
    let d0 := n - 1 - j1
    have hb1 : (i1 + d0 + 1) % n = 0 := by
      have h1 : i1 = n * (i1 / n) + j1 := (Nat.div_add_mod i1 n).symm
      have h2 : i1 + d0 + 1 = n * (i1 / n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [h2, Nat.mul_mod_right]
    have hnot1 : ¬ ((seqDn n hn (i1 + d0 + 1) + n - seqDn n hn (i1 + d0)) % n = 1 ∨
        (seqDn n hn (i1 + d0 + 1) + n - seqDn n hn (i1 + d0)) % n = n - 1) := by
      rw [sync_diff_bdy n hn4]; exact fun h => h hb1
    have hval1 : seqDn n hn (i1 + d0) = seqDn n hn (i2 + d0) := heq d0 (by omega)
    have hval2 : seqDn n hn (i1 + d0 + 1) = seqDn n hn (i2 + d0 + 1) := by
      rw [Nat.add_assoc, Nat.add_assoc]; exact heq (d0 + 1) (by omega)
    rw [hval1, hval2, sync_diff_bdy n hn4] at hnot1
    have hb2 : (i2 + d0 + 1) % n = 0 := Classical.byContradiction hnot1
    have hmod_i2 : (j2 + d0 + 1) % n = 0 := by
      have h1 : i2 = n * (i2 / n) + j2 := (Nat.div_add_mod i2 n).symm
      have h2 : i2 + d0 + 1 = n * (i2 / n) + (j2 + d0 + 1) := by omega
      rw [h2, Nat.mul_add_mod] at hb2; exact hb2
    by_cases hle : j1 ≤ j2
    · have hsub : j2 + d0 + 1 = (j2 - j1) + n := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod_i2; omega
    · have hsub : j2 + d0 + 1 = j2 + n - j1 := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)] at hmod_i2; omega
  let j := j1
  let m := n - 1 - j
  let t1 := (i1 % Lb) / n
  let t2 := (i2 % Lb) / n
  have ht1 : t1 < 2 * n := div_n_lt_2n (Nat.mod_lt i1 (two_nn_pos hn))
  have ht2 : t2 < 2 * n := div_n_lt_2n (Nat.mod_lt i2 (two_nn_pos hn))
  suffices ht_eq : t1 = t2 by
    have h1 := Nat.div_add_mod (i1 % Lb) n
    have h2 := Nat.div_add_mod (i2 % Lb) n
    have hm1 : i1 % Lb % n = j := Nat.mod_mod_of_dvd i1 (n_dvd_two_nn n)
    have hm2 : i2 % Lb % n = j := by rw [show j = i2 % n from hj_eq]; exact Nat.mod_mod_of_dvd i2 (n_dvd_two_nn n)
    change n * t1 + i1 % Lb % n = i1 % Lb at h1
    change n * t2 + i2 % Lb % n = i2 % Lb at h2
    rw [hm1] at h1; rw [hm2] at h2; rw [← h1, ← h2, ht_eq]
  have hsame_c1_at : ∀ d, d + 1 < sL → (i1 + d + 1) % n ≠ 0 →
      inC1 n hn (i1 + d) = inC1 n hn (i2 + d) := by
    intro d hd hnb1
    have hnb2 : (i2 + d + 1) % n ≠ 0 := by
      have h1 : i1 = n * (i1 / n) + j := (Nat.div_add_mod i1 n).symm
      have h2 : i2 = n * (i2 / n) + j := by rw [show j = i2 % n from hj_eq]; exact (Nat.div_add_mod i2 n).symm
      have hm1 : (i1 + d + 1) % n = (j + d + 1) % n := by
        conv => lhs; rw [h1, show n * (i1 / n) + j + d + 1 = n * (i1 / n) + (j + d + 1) by omega, Nat.mul_add_mod]
      have hm2 : (i2 + d + 1) % n = (j + d + 1) % n := by
        conv => lhs; rw [h2, show n * (i2 / n) + j + d + 1 = n * (i2 / n) + (j + d + 1) by omega, Nat.mul_add_mod]
      rwa [hm2, ← hm1]
    have hiff1 := sync_diff_c1 n hn4 (i1 + d) hnb1
    have hiff2 := sync_diff_c1 n hn4 (i2 + d) hnb2
    have e1 := heq d (by omega)
    have e2 := heq (d + 1) hd
    rw [show i1 + d + 1 = i1 + (d + 1) by omega, e1, e2] at hiff1
    rw [show i2 + d + 1 = i2 + (d + 1) by omega] at hiff2
    cases h1 : inC1 n hn (i1 + d) <;> cases h2 : inC1 n hn (i2 + d)
    · rfl
    · exact absurd (hiff1.mpr (hiff2.mp h2)) (by rw [h1]; decide)
    · exact absurd (hiff2.mpr (hiff1.mp h1)) (by rw [h2]; decide)
    · rfl
  have hpos_bound : ∀ q < n - 1, m + q * n + 1 < sL := by
    intro q hq
    have h1 : q * n ≤ (n - 2) * n := Nat.mul_le_mul_right n (by omega)
    have h2 : (n - 2) * n + n = (n - 1) * n := by
      have := Nat.add_mul (n - 2) 1 n; rw [Nat.one_mul, show n - 2 + 1 = n - 1 by omega] at this; exact this.symm
    have h3 : (n - 1) * n = n * n - n := by rw [Nat.sub_mul, Nat.one_mul]
    omega
  by_cases hR : ∃ q < n - 1, seqDn n hn (i1 + m + q * n) = seqDn n hn (i1 + m + q * n + 1)
  · obtain ⟨q, hq, hReq1⟩ := hR
    have hplt := hpos_bound q hq
    have hReq2 : seqDn n hn (i2 + m + q * n) = seqDn n hn (i2 + m + q * n + 1) := by
      have e1 : seqDn n hn (i1 + m + q * n) = seqDn n hn (i2 + m + q * n) := by
        rw [Nat.add_assoc, Nat.add_assoc]; exact heq (m + q * n) (by omega)
      have e2 : seqDn n hn (i1 + m + q * n + 1) = seqDn n hn (i2 + m + q * n + 1) := by
        rw [show i1 + m + q * n + 1 = i1 + (m + q * n + 1) by omega,
            show i2 + m + q * n + 1 = i2 + (m + q * n + 1) by omega]
        exact heq (m + q * n + 1) hplt
      rw [← e1, ← e2]; exact hReq1
    have hinfo1 := sync_pos_info n hn i1 j q hj1 rfl
    have hinfo2 := sync_pos_info n hn i2 j q hj1 hj_eq.symm
    have hflip1 : inC1 n hn (i1 + m + q * n) ≠ inC1 n hn (i1 + m + q * n + 1) :=
      (sync_diff_R n hn4 _ hinfo1.1).mp hReq1
    have hflip2 : inC1 n hn (i2 + m + q * n) ≠ inC1 n hn (i2 + m + q * n + 1) :=
      (sync_diff_R n hn4 _ hinfo2.1).mp hReq2
    have hsame_dir : inC1 n hn (i1 + m + q * n) = inC1 n hn (i2 + m + q * n) := by
      by_cases hmpos : m + q * n > 0
      · have hnb1 : (i1 + (m + q * n - 1) + 1) % n ≠ 0 := by
          rw [show i1 + (m + q * n - 1) + 1 = i1 + m + q * n by omega, hinfo1.2.1]; omega
        have hnb2 : (i2 + (m + q * n - 1) + 1) % n ≠ 0 := by
          rw [show i2 + (m + q * n - 1) + 1 = i2 + m + q * n by omega, hinfo2.2.1]; omega
        have hc1 := inC1_succ_of_not_dvd n hn (i1 + (m + q * n - 1)) hnb1
        have hc2 := inC1_succ_of_not_dvd n hn (i2 + (m + q * n - 1)) hnb2
        rw [show i1 + (m + q * n - 1) + 1 = i1 + m + q * n by omega] at hc1
        rw [show i2 + (m + q * n - 1) + 1 = i2 + m + q * n by omega] at hc2
        rw [hc1, hc2]; exact hsame_c1_at (m + q * n - 1) (by omega) hnb1
      · have hmq0 : m + q * n = 0 := by omega
        have hnb1 : (i1 + 1 + 1) % n ≠ 0 := by
          have hz : (i1 + 1) % n = 0 := by
            have := hinfo1.1; rwa [show i1 + m + q * n + 1 = i1 + 1 by omega] at this
          have h1 : i1 + 1 = n * ((i1 + 1) / n) := by have := Nat.div_add_mod (i1 + 1) n; omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        have hnext_eq := hsame_c1_at 1 (by omega) hnb1
        have h1' : i1 + m + q * n + 1 = i1 + 1 := by omega
        have h2' : i2 + m + q * n + 1 = i2 + 1 := by omega
        rw [h1'] at hflip1; rw [h2'] at hflip2
        cases ha : inC1 n hn (i1 + m + q * n) <;> cases hb : inC1 n hn (i2 + m + q * n) <;>
          cases hc : inC1 n hn (i1 + 1) <;> simp_all
    cases hdir : inC1 n hn (i1 + m + q * n)
    · have hT1 := sync_solve_R_C0_C1 n hn i1 j q hj1 rfl hdir
        (by cases h : inC1 n hn (i1 + m + q * n + 1) <;> simp_all)
      have hT2 := sync_solve_R_C0_C1 n hn i2 j q hj1 hj_eq.symm (by rw [← hsame_dir]; exact hdir)
        (by cases h : inC1 n hn (i2 + m + q * n + 1) <;> simp_all)
      have hval_eq : seqDn n hn (i1 + m + q * n) = seqDn n hn (i2 + m + q * n) := by
        rw [Nat.add_assoc, Nat.add_assoc]; exact heq (m + q * n) (by omega)
      have hmod_eq : (t1 + q) % (2 * n) = (t2 + q) % (2 * n) := by
        change ((i1 % Lb) / n + q) % (2 * n) = ((i2 % Lb) / n + q) % (2 * n)
        rw [hT1, hT2, hval_eq]
      have hcancel : (t1 + q + (2 * n - q)) % (2 * n) = (t2 + q + (2 * n - q)) % (2 * n) := by
        rw [Nat.add_mod, hmod_eq, ← Nat.add_mod]
      have h1 : t1 + q + (2 * n - q) = t1 + 2 * n := by omega
      have h2 : t2 + q + (2 * n - q) = t2 + 2 * n := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at hcancel
      exact hcancel
    · have hT1 := sync_solve_R_C1_C0 n hn i1 j q hj1 rfl hdir
        (by cases h : inC1 n hn (i1 + m + q * n + 1) <;> simp_all)
      have hT2 := sync_solve_R_C1_C0 n hn i2 j q hj1 hj_eq.symm (by rw [← hsame_dir]; exact hdir)
        (by cases h : inC1 n hn (i2 + m + q * n + 1) <;> simp_all)
      have hval_eq : seqDn n hn (i1 + m + q * n + 1) = seqDn n hn (i2 + m + q * n + 1) := by
        rw [show i1 + m + q * n + 1 = i1 + (m + q * n + 1) by omega,
            show i2 + m + q * n + 1 = i2 + (m + q * n + 1) by omega]
        exact heq (m + q * n + 1) hplt
      have hmod_eq : (t1 + q + 1) % (2 * n) = (t2 + q + 1) % (2 * n) := by
        change ((i1 % Lb) / n + q + 1) % (2 * n) = ((i2 % Lb) / n + q + 1) % (2 * n)
        rw [hT1, hT2]; dsimp only; rw [hval_eq]
      have hcancel : (t1 + q + 1 + (2 * n - (q + 1))) % (2 * n) =
          (t2 + q + 1 + (2 * n - (q + 1))) % (2 * n) := by
        rw [Nat.add_mod, hmod_eq, ← Nat.add_mod]
      have h1 : t1 + q + 1 + (2 * n - (q + 1)) = t1 + 2 * n := by omega
      have h2 : t2 + q + 1 + (2 * n - (q + 1)) = t2 + 2 * n := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at hcancel
      exact hcancel
  · have hR' : ∀ q < n - 1, seqDn n hn (i1 + m + q * n) ≠ seqDn n hn (i1 + m + q * n + 1) :=
      fun q hq he => hR ⟨q, hq, he⟩
    have hnoR1 : ∀ q < n - 1, inC1 n hn (i1 + m + q * n) = inC1 n hn (i1 + m + q * n + 1) := fun q hq =>
      Classical.byContradiction (fun hne => hR' q hq ((sync_diff_R n hn4 _ (sync_pos_info n hn i1 j q hj1 rfl).1).mpr hne))
    have hnoR2 : ∀ q < n - 1, inC1 n hn (i2 + m + q * n) = inC1 n hn (i2 + m + q * n + 1) := by
      intro q hq
      have hplt := hpos_bound q hq
      have e1 : seqDn n hn (i1 + m + q * n) = seqDn n hn (i2 + m + q * n) := by
        rw [Nat.add_assoc, Nat.add_assoc]; exact heq (m + q * n) (by omega)
      have e2 : seqDn n hn (i1 + m + q * n + 1) = seqDn n hn (i2 + m + q * n + 1) := by
        rw [show i1 + m + q * n + 1 = i1 + (m + q * n + 1) by omega,
            show i2 + m + q * n + 1 = i2 + (m + q * n + 1) by omega]
        exact heq (m + q * n + 1) hplt
      have hneq2 : seqDn n hn (i2 + m + q * n) ≠ seqDn n hn (i2 + m + q * n + 1) := by
        rw [← e1, ← e2]; exact hR' q hq
      exact Classical.byContradiction (fun hne => hneq2 ((sync_diff_R n hn4 _ (sync_pos_info n hn i2 j q hj1 hj_eq.symm).1).mpr hne))
    have hinC1_all : ∀ (i : Nat), i % n = j →
        (∀ q < n - 1, inC1 n hn (i + m + q * n) = inC1 n hn (i + m + q * n + 1)) →
        ∀ d ≤ n * n - n, inC1 n hn (i + d) = inC1 n hn i := by
      intro i hij hnoR d hd
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← ih (by omega)]
        by_cases hbd : (i + d + 1) % n = 0
        · have hi_eq : i = n * (i / n) + j := by rw [← hij]; exact (Nat.div_add_mod i n).symm
          have hd_ge_m : m ≤ d := by
            have h2 : i + d + 1 = n * (i / n) + (j + d + 1) := by omega
            rw [h2, Nat.mul_add_mod] at hbd
            apply Classical.byContradiction; intro hlt
            rw [Nat.mod_eq_of_lt (by omega)] at hbd; omega
          have hd_mod : (d - m) % n = 0 := by
            have h2 : i + d + 1 = n * (i / n + 1) + (d - m) := by rw [Nat.mul_add, Nat.mul_one]; omega
            rw [h2, Nat.mul_add_mod] at hbd; exact hbd
          let q := (d - m) / n
          have hdm : d - m = q * n := by
            have := Nat.div_add_mod (d - m) n; rw [hd_mod, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
          have hq_lt : q < n - 1 := by
            have hle : q * n < (n - 1) * n := by rw [Nat.sub_mul, Nat.one_mul]; have := nn_ge4 n hn4; omega
            exact Nat.lt_of_mul_lt_mul_right hle
          have hrew1 : i + d = i + m + q * n := by omega
          have hrew2 : i + (d + 1) = i + m + q * n + 1 := by omega
          rw [hrew1, hrew2]; exact (hnoR q hq_lt).symm
        · rw [← Nat.add_assoc]; exact inC1_succ_of_not_dvd n hn (i + d) hbd
    have hsame_c1 : inC1 n hn i1 = inC1 n hn i2 := by
      by_cases hm0 : m > 0
      · have hnb1 : (i1 + 0 + 1) % n ≠ 0 := by
          have h1 : i1 = n * (i1 / n) + j := (Nat.div_add_mod i1 n).symm
          rw [Nat.add_zero, h1, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        have := hsame_c1_at 0 (by omega) hnb1; simpa using this
      · have hnb1 : (i1 + 1 + 1) % n ≠ 0 := by
          have h1 : i1 = n * (i1 / n) + j := (Nat.div_add_mod i1 n).symm
          have h2 : i1 + 1 + 1 = n * (i1 / n + 1) + 1 := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        have h1eq := hsame_c1_at 1 (by omega) hnb1
        rw [← hinC1_all i1 rfl hnoR1 1 (by omega), ← hinC1_all i2 hj_eq.symm hnoR2 1 (by omega)]
        exact h1eq
    have e0 : seqDn n hn i1 = seqDn n hn i2 := by have := heq 0 (by omega); simpa using this
    cases hc : inC1 n hn i1
    · have h1 := sync_solve_pure_C0 n hn4 i1 j hj1 rfl (fun d hd => by rw [hinC1_all i1 rfl hnoR1 d hd]; exact hc)
      have h2 := sync_solve_pure_C0 n hn4 i2 j hj1 hj_eq.symm (fun d hd => by rw [hinC1_all i2 hj_eq.symm hnoR2 d hd, ← hsame_c1]; exact hc)
      change t1 = _ at h1; change t2 = _ at h2; rw [h1, h2]; dsimp only; rw [e0]
    · have h1 := sync_solve_pure_C1 n hn4 i1 j hj1 rfl (fun d hd => by rw [hinC1_all i1 rfl hnoR1 d hd]; exact hc)
      have h2 := sync_solve_pure_C1 n hn4 i2 j hj1 hj_eq.symm (fun d hd => by rw [hinC1_all i2 hj_eq.symm hnoR2 d hd, ← hsame_c1]; exact hc)
      change t1 = _ at h1; change t2 = _ at h2; rw [h1, h2]; dsimp only; rw [e0]

/-- **Universal Mod-`(2n²)` Synchronization Lower Bound (ALL `n ≥ 3`)**:
    Length `n² - n` does NOT synchronize mod `2n²`: block `H_0[n² + n .. 2n² - 1]` equals
    block `H_1[n² - n .. 2n² - 2n - 1]`, both of length `n² - n`, at distinct residues mod `2n²`! -/
theorem seqDn_sync_tight (n : Nat) (hn : n ≥ 3) :
    ∃ i1 i2, (∀ d < n * n - n, seqDn n hn (i1 + d) = seqDn n hn (i2 + d)) ∧
      i1 % (2 * n * n) ≠ i2 % (2 * n * n) := by
  let Lb := 2 * n * n
  have hnn : n * n ≥ 3 * n := nn_ge n hn
  have h2nn : 2 * n * n = n * n + n * n := two_nn_eq_nn_add_nn n
  refine ⟨n * n + n, Lb + (n * n - n), ?_, ?_⟩
  · intro d hd
    have hd1 : n * n + n + d < 2 * n * n := by omega
    have hd2 : n * n - n + d < 2 * n * n := by omega
    have hL : seqDn n hn (n * n + n + d) = colDn n (n * n + n + d) 0 := by
      have hrew : n * n + n + d = 2 * n * n * 0 + (n * n + n + d) := by omega
      conv => lhs; rw [hrew]
      rw [seqDn_step n hn 0 _ hd1, seqDn_zero]
    have hR : seqDn n hn (Lb + (n * n - n) + d) = colDn n (n * n - n + d) 1 := by
      have hrew : Lb + (n * n - n) + d = 2 * n * n * 1 + (n * n - n + d) := by
        change 2 * n * n + (n * n - n) + d = _; omega
      have hseq1 : seqDn n hn 1 = 1 := by
        have h1 : 1 = 2 * n * n * 0 + 1 := by omega
        conv => lhs; rw [h1]
        rw [seqDn_step n hn 0 1 (by have := two_nn_ge n hn; omega),
            colDn_const_prefix n 1 _ hn (by omega) (seqDn_lt n hn 0)]
      rw [hrew, seqDn_step n hn 1 _ hd2, hseq1]
    rw [hL, hR]
    let q := d / n
    let j := d % n
    have hj : j < n := Nat.mod_lt d (by omega)
    have hq : q < n - 1 := by
      have hmul : (n - 1) * n = n * n - n := by rw [Nat.sub_mul, Nat.one_mul]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hmul]; exact hd)
    have hd_eq : d = q * n + j := by
      have := Nat.div_add_mod d n; rw [Nat.mul_comm] at this; exact this.symm
    have h1 : n * n + n + d = (n + 1 + q) * n + j := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    have h2 : n * n - n + d = (n - 1 + q) * n + j := by
      rw [Nat.add_mul, Nat.sub_mul, Nat.one_mul]; omega
    rw [h1, h2, colDn_tj n (n + 1 + q) j 0 hn (by omega) hj,
        colDn_tj n (n - 1 + q) j 1 hn (by omega) hj]
    have hq_ge0 : 0 ≤ q := Nat.zero_le q
    have hc1 : n - 0 ≤ n + 1 + q ∧ n + 1 + q ≤ 2 * n - 1 - 0 := ⟨by omega, by omega⟩
    have hc2 : n - 1 ≤ n - 1 + q ∧ n - 1 + q ≤ 2 * n - 1 - 1 := ⟨by omega, by omega⟩
    rw [ite_true_of hc1, ite_true_of hc2]
    congr 1; omega
  · have h1 : (n * n + n) % (2 * n * n) = n * n + n := Nat.mod_eq_of_lt (by omega)
    have h2 : (2 * n * n + (n * n - n)) % (2 * n * n) = n * n - n := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    change (n * n + n) % (2 * n * n) ≠ (2 * n * n + (n * n - n)) % (2 * n * n)
    rw [h1, h2]; omega

/-- **Theorem 9.2 (Unified Universal Exact Synchronization Length for ALL `n ≥ 3`):**
    For EVERY `n ≥ 3`, the exact mod-`(2n²)` synchronization length of `x_n` is `n² - n + 1`:
    any matching factors of length `n² - n + 1` force congruence mod `2n²`, while length `n² - n`
    does not synchronize. -/
theorem seqDn_sync_exact (n : Nat) (hn : n ≥ 3) :
    (∀ i1 i2, (∀ d < n * n - n + 1, seqDn n hn (i1 + d) = seqDn n hn (i2 + d)) →
      i1 % (2 * n * n) = i2 % (2 * n * n)) ∧
    (∃ i1 i2, (∀ d < n * n - n, seqDn n hn (i1 + d) = seqDn n hn (i2 + d)) ∧
      i1 % (2 * n * n) ≠ i2 % (2 * n * n)) := by
  refine ⟨fun i1 i2 heq => ?_, seqDn_sync_tight n hn⟩
  by_cases hn4 : n ≥ 4
  · exact seqDn_sync_le n hn4 i1 i2 heq
  · have hn3 : n = 3 := by omega
    subst hn3
    exact sync_length_7 fun t ht => by
      have h := heq t ht
      rw [seqDn_3_eq_seq, seqDn_3_eq_seq] at h
      cases h1 : seq (i1 + t) <;> cases h2 : seq (i2 + t) <;> simp [h1, h2, Sym.toNat] at h <;> rfl

/-! ### Part 4: Even vs. Odd `n` Dichotomy and the Four Unique Properties of `n = 3` -/

/-- Column `r` is constant if `colDn n r k = colDn n r 0` for all `k < n`. -/
def isConstColDn (n r : Nat) : Prop :=
  ∀ k < n, colDn n r k = colDn n r 0

/-- Column `r` is a permutation if `k ↦ colDn n r k` is injective on `{0, ..., n - 1}`. -/
def isPermColDn (n r : Nat) : Prop :=
  ∀ k1 < n, ∀ k2 < n, colDn n r k1 = colDn n r k2 → k1 = k2

/-- **Exact Characterization of Constant Columns (ALL `n ≥ 3`)**:
    - For odd `n`: `r < n ∨ r = 2*n - 1 ∨ r = 2*n² - n` (`n + 2` columns).
    - For even `n`: `r < n ∨ r = 3*(n/2) - 1 ∨ r = 2*n - 1 ∨ r = 2*n² - n ∨ r = 2*n² - n/2` (`n + 4` columns). -/
theorem isConstColDn_iff (n : Nat) (hn : n ≥ 3) (r : Nat) (hr : r < 2 * n * n) :
    isConstColDn n r ↔
      if n % 2 = 1 then
        r < n ∨ r = 2 * n - 1 ∨ r = 2 * n * n - n
      else
        r < n ∨ r = 3 * (n / 2) - 1 ∨ r = 2 * n - 1 ∨
          r = 2 * n * n - n ∨ r = 2 * n * n - n / 2 := by
  let t := r / n
  let j := r % n
  have ht : t < 2 * n := div_n_lt_2n hr
  have hj : j < n := Nat.mod_lt r (by omega)
  have hr_eq : r = t * n + j := by
    have := Nat.div_add_mod r n; rw [Nat.mul_comm] at this; exact this.symm
  -- Helper: evaluate `colDn n r k` via `colDn_tj`
  have hcol : ∀ k, colDn n r k =
      if n - k ≤ t ∧ t ≤ 2 * n - 1 - k then (4 * n - 2 - 2 * k - t - j) % n
      else (t + j) % n := fun k => by rw [hr_eq]; exact colDn_tj n t j k hn ht hj
  -- Helper: for `1 ≤ t ≤ 2*n - 1`, `r` is constant iff for every `k < n` with `t ∈ C_1(k)`,
  -- `(4*n - 2 - 2*k - t - j) % n = (t + j) % n` (Wait: for `t = n`, EVERY `k` is in `C_1`, so we compare `k = 0` vs `k = 1`!)
  constructor
  · intro hconst
    -- First rule out `2 ≤ t ≤ 2 * n - 2`:
    -- Whenever there exist TWO distinct `k1, k2 < n` with `k2 = k1 + 1` BOTH in `C_1(t)`,
    -- their values differ by `2 (mod n)`, impossible since `n ≥ 3`!
    have hno_two_C1 : ∀ k < n - 1, ¬ ((n - k ≤ t ∧ t ≤ 2 * n - 1 - k) ∧
        (n - (k + 1) ≤ t ∧ t ≤ 2 * n - 1 - (k + 1))) := by
      intro k hk ⟨hc1, hc2⟩
      have h1 := hconst k (by omega)
      have h2 := hconst (k + 1) (by omega)
      have heq : colDn n r k = colDn n r (k + 1) := by rw [h1, h2]
      rw [hcol k, hcol (k + 1), ite_true_of hc1, ite_true_of hc2] at heq
      let A := 4 * n - 2 - 2 * (k + 1) - t - j
      have hB : 4 * n - 2 - 2 * k - t - j = A + 2 := by omega
      rw [hB] at heq
      -- `(A + 2) % n = A % n` is impossible for `n ≥ 3`!
      have hmod : (A % n + 2) % n = A % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact heq
      have hA : A % n < n := Nat.mod_lt A (by omega)
      by_cases hlt : A % n + 2 < n
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
      · have hsub : A % n + 2 = (A % n + 2 - n) + n := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    -- Check: if `2 ≤ t ≤ 2 * n - 2`, can we find `k < n - 1` with BOTH `k` and `k + 1` in `C_1`?
    -- Need `n - t ≤ k ≤ 2*n - 2 - t` and `0 ≤ k ≤ n - 2`!
    -- For `2 ≤ t ≤ n`: pick `k = n - t` (`0 ≤ k ≤ n - 2` and `k ≤ 2*n - 2 - t` since `n ≥ 2`)!
    -- For `n + 1 ≤ t ≤ 2*n - 2`: pick `k = 0` (`n - 0 = n < t ≤ 2*n - 2`)!
    have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 * n - 1 := by
      apply Classical.byContradiction; intro hnot
      have ht_ge0 : 0 ≤ t := Nat.zero_le t
      have ht0 : t ≠ 0 := fun h => hnot (Or.inl h)
      have ht1 : t ≠ 1 := fun h => hnot (Or.inr (Or.inl h))
      have htl : t ≠ 2 * n - 1 := fun h => hnot (Or.inr (Or.inr h))
      by_cases hle : t ≤ n
      · exact hno_two_C1 (n - t) (by omega) ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · exact hno_two_C1 0 (by omega) ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    rcases ht_cases with ht0 | ht1 | htlast
    · -- `t = 0`: `r < n`!
      rw [ht0, Nat.zero_mul, Nat.zero_add] at hr_eq
      split <;> (left; omega)
    · -- `t = 1`: `k = 0` is in `C_0` (`(1 + j) % n`), `k = n - 1` is in `C_1` (`(2*n - 1 - j) % n`).
      -- Equality gives `(2*j + 2) % n = 0`!
      rw [ht1, Nat.one_mul] at hr_eq
      have heq := hconst (n - 1) (by omega)
      rw [hcol (n - 1), hcol 0, ht1,
          ite_true_of ⟨by omega, by omega⟩, ite_false_of (by intro h; omega)] at heq
      have hL : 4 * n - 2 - 2 * (n - 1) - 1 - j = 2 * n - 1 - j := by omega
      rw [hL] at heq
      -- `(2*n - 1 - j) % n = (1 + j) % n` ⇒ `((1 + j) + (1 + j)) % n = 0`!
      have h2j : (2 * j + 2) % n = 0 := by
        have h1 : ((2 * n - 1 - j) % n + (1 + j) % n) % n = 0 := by
          rw [← Nat.add_mod]
          have : 2 * n - 1 - j + (1 + j) = n * 2 := by omega
          rw [this, Nat.mul_mod_right]
        rw [heq, ← Nat.add_mod] at h1
        have : 1 + j + (1 + j) = 2 * j + 2 := by omega
        rwa [this] at h1
      -- Since `2 ≤ 2*j + 2 ≤ 2*n`, either `2*j + 2 = n` (only possible when `n` is even, `j = n/2 - 1`)
      -- or `2*j + 2 = 2*n` (`j = n - 1`, i.e., `r = 2*n - 1`)!
      have hj_cases : j = n - 1 ∨ (n % 2 = 0 ∧ j = n / 2 - 1) := by
        by_cases hlt : 2 * j + 2 < n
        · rw [Nat.mod_eq_of_lt hlt] at h2j; omega
        · by_cases heq1 : 2 * j + 2 = n
          · right; omega
          · by_cases hlt2 : 2 * j + 2 < 2 * n
            · have : 2 * j + 2 = (2 * j + 2 - n) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2j; omega
            · left; omega
      split
      · rename_i hodd
        rcases hj_cases with hj1 | ⟨heven, _⟩
        · right; left; omega
        · omega
      · rename_i heven
        rcases hj_cases with hj1 | ⟨_, hj2⟩
        · right; right; left; omega
        · right; left; omega
    · -- `t = 2*n - 1`: `k = 0` is in `C_1` (`(2*n - 1 - j) % n`), `k = 1` is in `C_0` (`(2*n - 1 + j) % n`).
      -- Equality gives `(2 * j) % n = 0`, so `j = 0` (`r = 2*n^2 - n`) or (`n` even and `j = n/2`, `r = 2*n^2 - n/2`)!
      have heq := hconst 1 (by omega)
      rw [hcol 1, hcol 0, htlast,
          ite_false_of (by intro h; omega), ite_true_of ⟨by omega, by omega⟩] at heq
      have hR : 4 * n - 2 - 2 * 0 - (2 * n - 1) - j = 2 * n - 1 - j := by omega
      rw [hR] at heq
      have h2j : (2 * j) % n = 0 := by
        -- `(2n - 1 + j) % n = (2n - 1 - j) % n` ⇒ `((2n - 1 + j) + (1 + j)) % n = ((2n - 1 - j) + (1 + j)) % n = 0`
        have h1 : ((2 * n - 1 + j) % n + (1 + j) % n) % n = ((2 * n - 1 - j) % n + (1 + j) % n) % n := by
          rw [heq]
        rw [← Nat.add_mod, ← Nat.add_mod] at h1
        have hA : 2 * n - 1 + j + (1 + j) = 2 * j + n * 2 := by omega
        have hB : 2 * n - 1 - j + (1 + j) = n * 2 := by omega
        rw [hA, hB, Nat.add_mul_mod_self_left, Nat.mul_mod_right] at h1
        exact h1
      have hj_cases : j = 0 ∨ (n % 2 = 0 ∧ j = n / 2) := by
        by_cases hj0 : j = 0
        · left; exact hj0
        · by_cases hlt : 2 * j < n
          · rw [Nat.mod_eq_of_lt hlt] at h2j; omega
          · by_cases heqn : 2 * j = n
            · right; omega
            · have : 2 * j = (2 * j - n) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2j; omega
      have hrmul : (2 * n - 1) * n = 2 * n * n - n := by
        have h1 : (2 * n - 1 + 1) * n = (2 * n - 1) * n + n := by rw [Nat.add_mul, Nat.one_mul]
        have h2 : 2 * n - 1 + 1 = 2 * n := by omega
        rw [h2] at h1; omega
      have h2nn_ge : 2 * n * n ≥ 2 * n := by have := nn_ge n hn; have := two_nn_eq_nn_add_nn n; omega
      rw [htlast, hrmul] at hr_eq
      split
      · rename_i hodd
        rcases hj_cases with hj0 | ⟨heven, _⟩
        · right; right; omega
        · omega
      · rename_i heven
        rcases hj_cases with hj0 | ⟨_, hj2⟩
        · right; right; right; left; omega
        · right; right; right; right; omega
  · -- Reverse direction: check each listed column is indeed constant!
    have hbase : r < n ∨ r = 2 * n - 1 ∨ r = 2 * n * n - n → isConstColDn n r := by
      rintro (hrn | hr2 | hr3) k hk
      · rw [colDn_const_prefix n r k hn hrn hk, colDn_const_prefix n r 0 hn hrn (by omega)]
      · rw [hr2, colDn_const_2nm1 n k hn hk, colDn_const_2nm1 n 0 hn (by omega)]
      · rw [hr3, colDn_const_lastPermStart n k hn hk, colDn_const_lastPermStart n 0 hn (by omega)]
    split
    · intro h; exact hbase h
    · rename_i hne_odd
      have heven : n % 2 = 0 := by omega
      rintro (h1 | h2 | h3 | h4 | h5)
      · exact hbase (Or.inl h1)
      · -- `r = 3 * (n / 2) - 1 = 1 * n + (n / 2 - 1)`
        intro k hk
        have heq_r : r = 1 * n + (n / 2 - 1) := by omega
        rw [heq_r, colDn_tj n 1 (n / 2 - 1) k hn (by omega) (by omega),
            colDn_tj n 1 (n / 2 - 1) 0 hn (by omega) (by omega)]
        conv => rhs; rw [ite_false_of (by intro h; omega)]
        split
        · rename_i hc
          have hkn : k = n - 1 := by omega
          subst hkn
          have hA : 4 * n - 2 - 2 * (n - 1) - 1 - (n / 2 - 1) = (1 + (n / 2 - 1)) + n := by omega
          rw [hA, Nat.add_mod_right]
        · rfl
      · exact hbase (Or.inr (Or.inl h3))
      · exact hbase (Or.inr (Or.inr h4))
      · -- `r = 2 * n * n - n / 2 = (2 * n - 1) * n + n / 2`
        intro k hk
        have hrmul : (2 * n - 1) * n = 2 * n * n - n := by
          have h1 : (2 * n - 1 + 1) * n = (2 * n - 1) * n + n := by rw [Nat.add_mul, Nat.one_mul]
          have h2 : 2 * n - 1 + 1 = 2 * n := by omega
          rw [h2] at h1; omega
        have h2nn_ge : 2 * n * n ≥ 2 * n := by have := nn_ge n hn; have := two_nn_eq_nn_add_nn n; omega
        have heq_r : r = (2 * n - 1) * n + n / 2 := by omega
        rw [heq_r, colDn_tj n (2 * n - 1) (n / 2) k hn (by omega) (by omega),
            colDn_tj n (2 * n - 1) (n / 2) 0 hn (by omega) (by omega)]
        conv => rhs; rw [ite_true_of ⟨by omega, by omega⟩]
        split
        · rename_i hc
          have hk0 : k = 0 := by omega
          subst hk0; rfl
        · have hA : 2 * n - 1 + n / 2 = (4 * n - 2 - 2 * 0 - (2 * n - 1) - n / 2) + n := by omega
          rw [hA, Nat.add_mod_right]

/-- Explicit duplicate-free list of all constant columns of `colDn n`:
    `n + 2` columns for odd `n`, `n + 4` columns for even `n`. -/
def constColsDnList (n : Nat) : List Nat :=
  if n % 2 = 1 then
    List.range n ++ [2 * n - 1, 2 * n * n - n]
  else
    List.range n ++ [3 * (n / 2) - 1, 2 * n - 1, 2 * n * n - n, 2 * n * n - n / 2]

theorem constColsDn_count (n : Nat) (hn : n ≥ 3) :
    (constColsDnList n).Nodup ∧
    (constColsDnList n).length = (if n % 2 = 1 then n + 2 else n + 4) ∧
    ∀ r < 2 * n * n, isConstColDn n r ↔ r ∈ constColsDnList n := by
  have hnn : n * n ≥ 3 * n := nn_ge n hn
  have h2nn : 2 * n * n = n * n + n * n := two_nn_eq_nn_add_nn n
  by_cases hodd : n % 2 = 1
  · have hnd : (List.range n ++ [2 * n - 1, 2 * n * n - n]).Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_range, ?_, ?_⟩
      · simp; omega
      · intro a ha b hb
        have ha' := List.mem_range.mp ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> omega
    refine ⟨by simp [constColsDnList, hodd, hnd], by simp [constColsDnList, hodd], fun r hr => ?_⟩
    rw [isConstColDn_iff n hn r hr]
    simp [constColsDnList, hodd, List.mem_range]
  · have hn4 : n ≥ 4 := by omega
    have hnn4 : n * n ≥ 4 * n := nn_ge4 n hn4
    have hnd : (List.range n ++ [3 * (n / 2) - 1, 2 * n - 1, 2 * n * n - n, 2 * n * n - n / 2]).Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_range, ?_, ?_⟩
      · simp; omega
      · intro a ha b hb
        have ha' := List.mem_range.mp ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> omega
    refine ⟨by simp [constColsDnList, hodd, hnd], by simp [constColsDnList, hodd], fun r hr => ?_⟩
    rw [isConstColDn_iff n hn r hr]
    simp [constColsDnList, hodd, List.mem_range]

/-- **Exact Characterization of Permutation Columns (ALL `n ≥ 3`)**:
    - For even `n`: **ZERO** permutation columns!
    - For odd `n`: `r = n² - n ∨ (n² ≤ r ∧ r < n² + n) ∨ r = n² + 2*n - 1` (exact count **`n + 2`**)! -/
theorem isPermColDn_iff (n : Nat) (hn : n ≥ 3) (r : Nat) (hr : r < 2 * n * n) :
    isPermColDn n r ↔
      n % 2 = 1 ∧ (r = n * n - n ∨ (n * n ≤ r ∧ r < n * n + n) ∨ r = n * n + 2 * n - 1) := by
  let t := r / n
  let j := r % n
  have ht : t < 2 * n := div_n_lt_2n hr
  have hj : j < n := Nat.mod_lt r (by omega)
  have hr_eq : r = t * n + j := by
    have := Nat.div_add_mod r n; rw [Nat.mul_comm] at this; exact this.symm
  have hcol : ∀ k, colDn n r k =
      if n - k ≤ t ∧ t ≤ 2 * n - 1 - k then (4 * n - 2 - 2 * k - t - j) % n
      else (t + j) % n := fun k => by rw [hr_eq]; exact colDn_tj n t j k hn ht hj
  constructor
  · intro hperm
    -- Step 1: At most ONE `k < n` may lie in `C_0(t)` (otherwise two `k`'s give the same `(t + j) % n`)!
    -- Count of `k < n` in `C_0(t)`:
    --   - If `t ≤ n - 2`: BOTH `k = 0` and `k = 1` are in `C_0(t)` (since `n - 1 > t`)! Contradiction!
    --   - If `t ≥ n + 2`: BOTH `k = n - 2` and `k = n - 1` are in `C_0(t)` (since `2n - 1 - (n - 2) = n + 1 < t`)! Contradiction!
    have ht_mid : t = n - 1 ∨ t = n ∨ t = n + 1 := by
      apply Classical.byContradiction; intro hnot
      by_cases hlt : t ≤ n - 2
      · have heq : colDn n r 0 = colDn n r 1 := by
          rw [hcol 0, hcol 1, ite_false_of (by omega), ite_false_of (by omega)]
        have := hperm 0 (by omega) 1 (by omega) heq; omega
      · have heq : colDn n r (n - 2) = colDn n r (n - 1) := by
          rw [hcol (n - 2), hcol (n - 1), ite_false_of (by omega), ite_false_of (by omega)]
        have := hperm (n - 2) (by omega) (n - 1) (by omega) heq; omega
    -- Step 2: `n` MUST be odd! Because if `n = 2*m` is even (`m = n / 2 ≥ 2`),
    -- `k1` and `k2 = k1 + m` give the SAME value mod `n` when both are in `C_1(t)`!
    -- Check: for `t = n - 1`, `C_1` has `k ∈ [1, n - 1]`: for `n = 4` (`m = 2`), `k = 1` and `k = 3` are BOTH in `C_1`!
    -- In general for even `n ≥ 4`:
    --   - `t = n - 1`: `k = 1` and `k = 1 + n/2`? Wait: for `n = 4`, `1 + 2 = 3 < 4`! For ALL even `n ≥ 4`, `1 + n/2 ≤ n - 1`!
    --   - `t = n`: `k = 0` and `k = n/2` are BOTH in `C_1`!
    --   - `t = n + 1`: `k = 0` and `k = n/2` are BOTH in `C_1` (since `n/2 ≤ n - 2` for `n ≥ 4`)!
    have hodd : n % 2 = 1 := by
      apply Classical.byContradiction; intro hnot_odd
      have heven : n % 2 = 0 := by omega
      have hn4 : n ≥ 4 := by omega
      rcases ht_mid with ht1 | ht2 | ht3
      · have heq : colDn n r 1 = colDn n r (1 + n / 2) := by
          rw [hcol 1, hcol (1 + n / 2), ite_true_of (by omega), ite_true_of (by omega)]
          have hdiff : 4 * n - 2 - 2 * 1 - t - j = (4 * n - 2 - 2 * (1 + n / 2) - t - j) + n := by omega
          rw [hdiff, Nat.add_mod_right]
        have := hperm 1 (by omega) (1 + n / 2) (by omega) heq; omega
      · have heq : colDn n r 0 = colDn n r (n / 2) := by
          rw [hcol 0, hcol (n / 2), ite_true_of (by omega), ite_true_of (by omega)]
          have hdiff : 4 * n - 2 - 2 * 0 - t - j = (4 * n - 2 - 2 * (n / 2) - t - j) + n := by omega
          rw [hdiff, Nat.add_mod_right]
        have := hperm 0 (by omega) (n / 2) (by omega) heq; omega
      · have heq : colDn n r 0 = colDn n r (n / 2) := by
          rw [hcol 0, hcol (n / 2), ite_true_of (by omega), ite_true_of (by omega)]
          have hdiff : 4 * n - 2 - 2 * 0 - t - j = (4 * n - 2 - 2 * (n / 2) - t - j) + n := by omega
          rw [hdiff, Nat.add_mod_right]
        have := hperm 0 (by omega) (n / 2) (by omega) heq; omega
    refine ⟨hodd, ?_⟩
    -- Step 3: For `t = n`: ALL `r ∈ [n^2, n^2 + n)` work!
    -- For `t = n - 1`: `k = 0` is in `C_0` (`(n - 1 + j) % n`), while `k = 1..n-1` cover all residues EXCEPT
    -- the `C_1` value of `k = 0`, which is `(3*n - 1 - j) % n`!
    -- For injectivity, `C_0(0)` MUST equal that missing residue `(3*n - 1 - j) % n`, i.e., `(2*j) % n = 0`,
    -- and since `n` is odd, **`j = 0`** (`r = n^2 - n`)!
    -- For `t = n + 1`: `k = n - 1` is in `C_0` (`(n + 1 + j) % n`), missing `C_1` value is at `k = n - 1`:
    -- `(4n - 2 - 2(n - 1) - (n + 1) - j) % n = (n - 1 - j) % n`!
    -- Equality `(n + 1 + j) % n = (n - 1 - j) % n` ⇒ `(2*j + 2) % n = 0`, and since `n` is odd, **`j = n - 1`** (`r = n^2 + 2*n - 1`)!
    rcases ht_mid with ht1 | ht2 | ht3
    · -- `t = n - 1`: if `j ≠ 0`, find `k ∈ {1..n-1}` colliding with `k = 0`!
      -- Want `(4n - 2 - 2k - (n - 1) - j) % n = (n - 1 + j) % n`, i.e., `2*k ≡ -2*j (mod n)`, i.e., `k = n - j`!
      have hj0 : j = 0 := by
        apply Classical.byContradiction; intro hjne
        let k := n - j
        have hk : 1 ≤ k ∧ k < n := ⟨by omega, by omega⟩
        have heq : colDn n r 0 = colDn n r k := by
          rw [hcol 0, hcol k, ht1, ite_false_of (by intro h; omega), ite_true_of ⟨by omega, by omega⟩]
          have hA' : 4 * n - 2 - 2 * (n - j) - (n - 1) - j = n - 1 + j := by omega
          rw [hA']
        have := hperm 0 (by omega) k (by omega) heq; omega
      left
      have hmul : (n - 1) * n = n * n - n := by rw [Nat.sub_mul, Nat.one_mul]
      rw [ht1, hj0, hmul] at hr_eq; omega
    · -- `t = n`: `n^2 ≤ r < n^2 + n`!
      rw [ht2] at hr_eq
      right; left; exact ⟨by omega, by omega⟩
    · -- `t = n + 1`: if `j ≠ n - 1`, pick `k = n - 2 - j` (`0 ≤ k < n - 1`) colliding with `k = n - 1`!
      have hjlast : j = n - 1 := by
        apply Classical.byContradiction; intro hjne
        let k := n - 2 - j
        have hk : k < n - 1 := by omega
        have heq : colDn n r (n - 1) = colDn n r k := by
          rw [hcol (n - 1), hcol k, ht3, ite_false_of (by intro h; omega), ite_true_of ⟨by omega, by omega⟩]
          have hA : 4 * n - 2 - 2 * (n - 2 - j) - (n + 1) - j = n + 1 + j := by omega
          rw [hA]
        have := hperm (n - 1) (by omega) k (by omega) heq; omega
      right; right
      have hmul : (n + 1) * n = n * n + n := by rw [Nat.add_mul, Nat.one_mul]
      rw [ht3, hjlast, hmul] at hr_eq; omega
  · -- Reverse direction: for odd `n`, prove all `n + 2` columns are permutations!
    rintro ⟨hodd, hcases⟩
    -- Key modular lemma for odd `n`: if `(C - 2*k1) % n = (C - 2*k2) % n` with `k1, k2 < n`, then `k1 = k2`!
    have hmul2_inj : ∀ (C k1 k2 : Nat), 2 * n - 2 ≤ C → k1 < n → k2 < n →
        (C - 2 * k1) % n = (C - 2 * k2) % n → k1 = k2 := by
      have hcore : ∀ (C a b : Nat), 2 * n - 2 ≤ C → a < n → b < n → a < b →
          (C - 2 * a) % n = (C - 2 * b) % n → False := by
        intro C k1 k2 hC hk1 hk2 hlt heq
        have hdvd : (2 * (k2 - k1)) % n = 0 := by
          have h1 : ((C - 2 * k1) % n) = (((C - 2 * k2) + 2 * (k2 - k1)) % n) := by
            congr 1; omega
          rw [heq] at h1
          let A := (C - 2 * k2) % n
          let B := (2 * (k2 - k1)) % n
          have hAB : (A + B) % n = A := by
            rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1.symm
          have hA : A < n := Nat.mod_lt _ (by omega)
          have hB : B < n := Nat.mod_lt _ (by omega)
          by_cases hlt' : A + B < n
          · rw [Nat.mod_eq_of_lt hlt'] at hAB; omega
          · have hw : A + B = (A + B - n) + n := by omega
            have hAB' : ((A + B - n) + n) % n = A := by rwa [← hw]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hAB'; omega
        by_cases hlt1 : 2 * (k2 - k1) < n
        · rw [Nat.mod_eq_of_lt hlt1] at hdvd; omega
        · by_cases heqn : 2 * (k2 - k1) = n
          · omega
          · have hw : 2 * (k2 - k1) = (2 * (k2 - k1) - n) + n := by omega
            rw [hw, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hdvd; omega
      intro C k1 k2 hC hk1 hk2 heq
      apply Classical.byContradiction; intro hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hcore C k1 k2 hC hk1 hk2 hlt heq
      · exact hcore C k2 k1 hC hk2 hk1 hgt heq.symm
    -- Now check each of the 3 cases (`r = n^2 - n`, `n^2 ≤ r < n^2 + n`, `r = n^2 + 2*n - 1`)!
    rcases hcases with hr1 | hr2 | hr3
    · -- `r = n^2 - n = (n - 1) * n + 0`: notice even for `k = 0`, `C_0` value `(n - 1 + 0) % n` equals `C_1` formula `(4n - 2 - 0 - (n - 1) - 0) % n`!
      have hval_all : ∀ k < n, colDn n r k = (3 * n - 1 - 2 * k) % n := by
        intro k hk
        have hmul : (n - 1) * n = n * n - n := by rw [Nat.sub_mul, Nat.one_mul]
        have hrew : r = (n - 1) * n + 0 := by omega
        rw [hrew, colDn_tj n (n - 1) 0 k hn (by omega) (by omega)]
        split
        · congr 1; omega
        · rename_i hnc
          have hk0 : k = 0 := by omega
          subst hk0
          have h1 : 3 * n - 1 - 2 * 0 = (n - 1 + 0) + n * 2 := by omega
          rw [h1, Nat.add_mul_mod_self_left]
      intro k1 hk1 k2 hk2 heq
      rw [hval_all k1 hk1, hval_all k2 hk2] at heq
      exact hmul2_inj (3 * n - 1) k1 k2 (by omega) hk1 hk2 heq
    · -- `n^2 ≤ r < n^2 + n` (`t = n`, all `k < n` are in `C_1`!)
      have ht_eq : t = n := by
        have h1 : n ≤ r / n := by
          have := Nat.div_le_div_right (c := n) hr2.1
          rwa [Nat.mul_div_cancel n (by omega)] at this
        have h2 : r / n < n + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]; omega)
        omega
      intro k1 hk1 k2 hk2 heq
      rw [hcol k1, hcol k2, ht_eq, ite_true_of ⟨by omega, by omega⟩, ite_true_of ⟨by omega, by omega⟩] at heq
      have h1 : 4 * n - 2 - 2 * k1 - n - j = (4 * n - 2 - n - j) - 2 * k1 := by omega
      have h2 : 4 * n - 2 - 2 * k2 - n - j = (4 * n - 2 - n - j) - 2 * k2 := by omega
      rw [h1, h2] at heq
      exact hmul2_inj (4 * n - 2 - n - j) k1 k2 (by omega) hk1 hk2 heq
    · -- `r = n^2 + 2*n - 1 = (n + 1) * n + (n - 1)`: even for `k = n - 1`, `C_0` value equals `C_1` formula!
      have hval_all : ∀ k < n, colDn n r k = (2 * n - 2 - 2 * k + n) % n := by
        intro k hk
        have hmul : (n + 1) * n = n * n + n := by rw [Nat.add_mul, Nat.one_mul]
        have hrew : r = (n + 1) * n + (n - 1) := by omega
        rw [hrew, colDn_tj n (n + 1) (n - 1) k hn (by omega) (by omega)]
        split
        · have h1 : 4 * n - 2 - 2 * k - (n + 1) - (n - 1) = 2 * n - 2 - 2 * k := by omega
          rw [h1, Nat.add_mod_right]
        · rename_i hnc
          have hkn : k = n - 1 := by omega
          subst hkn
          have h1 : n + 1 + (n - 1) = n * 2 := by omega
          have h2 : 2 * n - 2 - 2 * (n - 1) + n = n := by omega
          rw [h1, h2, Nat.mul_mod_right, Nat.mod_self]
      intro k1 hk1 k2 hk2 heq
      rw [hval_all k1 hk1, hval_all k2 hk2] at heq
      have h1 : 2 * n - 2 - 2 * k1 + n = (3 * n - 2) - 2 * k1 := by omega
      have h2 : 2 * n - 2 - 2 * k2 + n = (3 * n - 2) - 2 * k2 := by omega
      rw [h1, h2] at heq
      exact hmul2_inj (3 * n - 2) k1 k2 (by omega) hk1 hk2 heq

/-- Explicit duplicate-free list of all permutation columns of `colDn n`:
    `n + 2` columns for odd `n`, `0` columns for even `n`. -/
def permColsDnList (n : Nat) : List Nat :=
  if n % 2 = 1 then
    [n * n - n] ++ (List.range n).map (fun j => n * n + j) ++ [n * n + 2 * n - 1]
  else
    []

theorem permColsDn_count (n : Nat) (hn : n ≥ 3) :
    (permColsDnList n).Nodup ∧
    (permColsDnList n).length = (if n % 2 = 1 then n + 2 else 0) ∧
    ∀ r < 2 * n * n, isPermColDn n r ↔ r ∈ permColsDnList n := by
  have hnn : n * n ≥ 3 * n := nn_ge n hn
  by_cases hodd : n % 2 = 1
  · have hmap_nd : ((List.range n).map (fun j => n * n + j)).Nodup := by
      have hinj : ∀ a b, n * n + a = n * n + b → a = b := fun _ _ h => by omega
      have haux : ∀ (l : List Nat), l.Nodup → (l.map (fun j => n * n + j)).Nodup := by
        intro l
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2⟩
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨y, hy, heq⟩ := hmem
          exact hnd.1 (hinj y x heq ▸ hy)
      exact haux (List.range n) List.nodup_range
    have hnd : ([n * n - n] ++ (List.range n).map (fun j => n * n + j) ++ [n * n + 2 * n - 1]).Nodup := by
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨by simp, hmap_nd, ?_⟩, by simp, ?_⟩
      · intro a ha b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rw [List.mem_map] at hb
        obtain ⟨j, hj, rfl⟩ := hb
        have := List.mem_range.mp hj
        omega
      · intro a ha b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rw [List.mem_append] at ha
        rcases ha with ha1 | ha2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1; omega
        · rw [List.mem_map] at ha2
          obtain ⟨j, hj, rfl⟩ := ha2
          have := List.mem_range.mp hj
          omega
    refine ⟨by rw [permColsDnList, ite_true_of hodd]; exact hnd, by simp [permColsDnList, hodd], fun r hr => ?_⟩
    rw [isPermColDn_iff n hn r hr]
    simp only [permColsDnList, hodd, ↓reduceIte, true_and, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map, List.mem_range]
    constructor
    · rintro (rfl | ⟨hle, hlt⟩ | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨r - n * n, by omega, by omega⟩)
      · exact Or.inr rfl
    · rintro ((rfl | ⟨j, hj, rfl⟩) | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr rfl)
  · refine ⟨by simp [permColsDnList, hodd], by simp [permColsDnList, hodd], fun r hr => ?_⟩
    rw [isPermColDn_iff n hn r hr]
    simp [permColsDnList, hodd]

/-- **Unique Property 1 of `n = 3`**:
    A direct self-copy column (`∀ k < n, colDn n r k = k`) exists **if and only if `n = 3`**! -/
theorem self_copy_col_iff_n_eq_3 (n : Nat) (hn : n ≥ 3) :
    (∃ r < 2 * n * n, ∀ k < n, colDn n r k = k) ↔ n = 3 := by
  constructor
  · rintro ⟨r, hr, hself⟩
    -- A self-copy column is in particular a permutation column!
    have hperm : isPermColDn n r := fun k1 hk1 k2 hk2 heq => by
      rw [hself k1 hk1, hself k2 hk2] at heq; exact heq
    have ⟨hodd, hcases⟩ := (isPermColDn_iff n hn r hr).mp hperm
    -- Moreover, for `k = 1` and `k = 2` (Wait: `k = 1` is ALWAYS in `C_1` for `t ∈ {n - 1, n, n + 1}` when `n ≥ 4`,
    -- and at `k = 0, 1` for `t = n, n+1` or `k = 1, 2` for `t = n - 1`!)
    -- Actually in EVERY one of the 3 cases of `isPermColDn_iff`, `colDn n r 1 = (colDn n r 0 + n - 2) % n`!
    -- Wait: check directly!
    --   - If `colDn n r 0 = 0` and `colDn n r 1 = 1`:
    --     In all 3 cases (`r = n^2 - n`, `n^2 ≤ r < n^2 + n`, `r = n^2 + 2n - 1`), `colDn n r 1 = (C - 2) % n`
    --     and `colDn n r 0 = C % n`, so `1 = (0 + n - 2) % n = n - 2`, forcing **`n = 3`**!!
    have hdiff2 : (colDn n r 1 + 2) % n = colDn n r 0 := by
      have h0 : colDn n r 0 < n := colDn_lt n r 0 hn
      rcases hcases with hr1 | hr2 | hr3
      · have hmul : (n - 1) * n = n * n - n := by rw [Nat.sub_mul, Nat.one_mul]
        have hrew : r = (n - 1) * n + 0 := by omega
        rw [hrew, colDn_tj n (n - 1) 0 1 hn (by omega) (by omega),
            colDn_tj n (n - 1) 0 0 hn (by omega) (by omega)]
        rw [ite_true_of ⟨by omega, by omega⟩, ite_false_of (by intro h; omega)]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hA : 4 * n - 2 - 2 * 1 - (n - 1) - 0 + 2 = (n - 1 + 0) + n * 2 := by omega
        rw [hA, Nat.add_mul_mod_self_left]
      · let t := r / n; let j := r % n
        have ht : t = n := by
          have h1 : n ≤ r / n := by
            have := Nat.div_le_div_right (c := n) hr2.1
            rwa [Nat.mul_div_cancel n (by omega)] at this
          have h2 : r / n < n + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]; omega)
          omega
        have hj : j < n := Nat.mod_lt r (by omega)
        have hrew : r = n * n + j := by
          have := Nat.div_add_mod r n; rw [show r / n = n from ht, Nat.mul_comm] at this; exact this.symm
        rw [hrew, colDn_tj n n j 1 hn (by omega) hj, colDn_tj n n j 0 hn (by omega) hj]
        rw [ite_true_of ⟨by omega, by omega⟩, ite_true_of ⟨by omega, by omega⟩]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      · have hmul : (n + 1) * n = n * n + n := by rw [Nat.add_mul, Nat.one_mul]
        have hrew : r = (n + 1) * n + (n - 1) := by omega
        rw [hrew, colDn_tj n (n + 1) (n - 1) 1 hn (by omega) (by omega),
            colDn_tj n (n + 1) (n - 1) 0 hn (by omega) (by omega)]
        rw [ite_true_of ⟨by omega, by omega⟩, ite_true_of ⟨by omega, by omega⟩]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
    rw [hself 1 (by omega), hself 0 (by omega)] at hdiff2
    -- `3 % n = 0` with `n ≥ 3` forces `n = 3`!
    by_cases h3 : 3 < n
    · rw [Nat.mod_eq_of_lt h3] at hdiff2; omega
    · omega
  · rintro rfl
    refine ⟨10, by omega, fun k hk => ?_⟩
    have hdec : forAllNat 3 (fun a => colDn 3 10 a == a) = true := by decide
    exact eq_of_beq (forAllNat_spec hdec k hk)

/-- **Unique Property 2 of `n = 3`**:
    For EVERY `n ≥ 4`, `x_n` has NO factor of the form `a b a` (`seqDn i ≠ seqDn (i + 2)`),
    hence **zero odd palindromes of length ≥ 3**!
    (Whereas at `n = 3`, `seqDn 3 _ 4 = 2 = seqDn 3 _ 6`, giving odd palindrome `323` / `232`.) -/
theorem no_odd_palindrome_ge_3_for_n_ge_4 (n : Nat) (hn4 : n ≥ 4) (i : Nat) :
    seqDn n (by omega) i ≠ seqDn n (by omega) (i + 2) := by
  have hn : n ≥ 3 := by omega
  intro heq
  -- Look at the two consecutive step differences `d1` (from `i` to `i + 1`) and `d2` (from `i + 1` to `i + 2`).
  -- Since `seqDn i = seqDn (i + 2)`, `(d1 + d2) % n = 0`!
  let d1 := (seqDn n hn (i + 1) + n - seqDn n hn i) % n
  let d2 := (seqDn n hn (i + 2) + n - seqDn n hn (i + 1)) % n
  have hsum0 : (d1 + d2) % n = 0 := by
    have h1 : (d1 + d2) % n = ((seqDn n hn (i + 1) + n - seqDn n hn i) +
        (seqDn n hn (i + 2) + n - seqDn n hn (i + 1))) % n := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, ← heq]
    have hlt1 : seqDn n hn i < n := seqDn_lt n hn i
    have hlt2 : seqDn n hn (i + 1) < n := seqDn_lt n hn (i + 1)
    have h2 : (seqDn n hn (i + 1) + n - seqDn n hn i) +
        (seqDn n hn i + n - seqDn n hn (i + 1)) = n * 2 := by omega
    rw [h2, Nat.mul_mod_right]
  -- At most ONE of `(i + 1) % n` and `(i + 2) % n` can be `0` (since `n ≥ 4`)!
  have hd1 := seqDn_step_diff n hn i
  have hd2 := seqDn_step_diff n hn (i + 1)
  dsimp only at hd1 hd2
  -- Case 1: Neither step crosses a permutation boundary (`(i + 1) % n ≠ 0` and `(i + 2) % n ≠ 0`).
  -- Then `inC1 i = inC1 (i + 1)`, so `d1 = d2 ∈ {1, n - 1}`, hence `(d1 + d2) % n ∈ {2, n - 2} ≠ 0`!
  by_cases hb1 : (i + 1) % n = 0
  · -- Step 1 crosses a boundary (`(i + 1) % n = 0`), so Step 2 is INTERNAL (`(i + 2) % n ≠ 0`),
    -- hence `d2 ∈ {1, n - 1}` according to `inC1 (i + 1)`!
    -- Meanwhile Step 1 is either `0` (if `R`), `2` (if `C_0 → C_0`, so `d2 = 1`, sum = `3`),
    -- or `n - 2` (if `C_1 → C_1`, so `d2 = n - 1`, sum = `n - 3`)!
    -- Wait: for `n ≥ 4`, `1, n - 1, 3, 2*n - 3` are NEVER `0 (mod n)`!!
    have hb2 : (i + 2) % n ≠ 0 := by
      have h1 : i + 1 = n * ((i + 1) / n) := by have := Nat.div_add_mod (i + 1) n; omega
      rw [show i + 2 = n * ((i + 1) / n) + 1 by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ite_false_of (by intro h; exact h hb1)] at hd1
    rw [ite_true_of hb2] at hd2
    split at hd1
    · -- `d1 = 0`, `d2 ∈ {1, n - 1}`
      cases hc : inC1 n hn (i + 1) <;> (rw [hc] at hd2; simp at hd2)
      · change d1 = 0 at hd1; change d2 = 1 at hd2
        rw [hd1, hd2, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hsum0; omega
      · change d1 = 0 at hd1; change d2 = n - 1 at hd2
        rw [hd1, hd2, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hsum0; omega
    · -- `inC1 i = inC1 (i + 1)`!
      rename_i hsame; have hsame : inC1 n hn i = inC1 n hn (i + 1) := Classical.byContradiction hsame
      cases hc : inC1 n hn i <;> (rw [hc] at hd1 hsame; rw [← hsame] at hd2; simp at hd1 hd2)
      · -- `d1 = 2`, `d2 = 1` → `d1 + d2 = 3 < n`!
        change d1 = 2 at hd1; change d2 = 1 at hd2
        rw [hd1, hd2, Nat.mod_eq_of_lt (by omega)] at hsum0; omega
      · -- `d1 = n - 2`, `d2 = n - 1` → `d1 + d2 = 2*n - 3 = (n - 3) + n`!
        change d1 = n - 2 at hd1; change d2 = n - 1 at hd2
        rw [hd1, hd2] at hsum0
        have : n - 2 + (n - 1) = (n - 3) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsum0; omega
  · -- Step 1 is internal (`(i + 1) % n ≠ 0`)!
    rw [ite_true_of hb1] at hd1
    by_cases hb2 : (i + 2) % n = 0
    · have hsame_perm : inC1 n hn (i + 1) = inC1 n hn i := inC1_succ_of_not_dvd n hn i hb1
      rw [ite_false_of (by intro h; exact h hb2)] at hd2
      split at hd2
      · cases hc : inC1 n hn i <;> (rw [hc] at hd1; simp at hd1)
        · change d1 = 1 at hd1; change d2 = 0 at hd2
          rw [hd1, hd2, Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at hsum0; omega
        · change d1 = n - 1 at hd1; change d2 = 0 at hd2
          rw [hd1, hd2, Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at hsum0; omega
      · cases hc : inC1 n hn i <;> (rw [hsame_perm, hc] at hd2; rw [hc] at hd1; simp at hd1 hd2)
        · change d1 = 1 at hd1; change d2 = 2 at hd2
          rw [hd1, hd2, Nat.mod_eq_of_lt (by omega)] at hsum0; omega
        · change d1 = n - 1 at hd1; change d2 = n - 2 at hd2
          rw [hd1, hd2] at hsum0
          have : n - 1 + (n - 2) = (n - 3) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsum0; omega
    · have hsame_perm : inC1 n hn (i + 1) = inC1 n hn i := inC1_succ_of_not_dvd n hn i hb1
      rw [ite_true_of hb2, hsame_perm] at hd2
      cases hc : inC1 n hn i <;> (rw [hc] at hd1 hd2; simp at hd1 hd2)
      · change d1 = 1 at hd1; change d2 = 1 at hd2
        rw [hd1, hd2, Nat.mod_eq_of_lt (by omega)] at hsum0; omega
      · change d1 = n - 1 at hd1; change d2 = n - 1 at hd2
        rw [hd1, hd2] at hsum0
        have : n - 1 + (n - 1) = (n - 2) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsum0; omega

/-- **Universal `4n²` Palindrome Lower Bound (ALL `n ≥ 3`)**:
    Because `seqDn n (2n² - 1) = 0 = seqDn n (2n²)`, the doubled palindromic block `H_0 H_0`
    occurs at index `2n² * (2n² - 1)` in `seqDn n`, giving a palindromic factor of length `4n²`! -/
theorem seqDn_palindrome_4nn (n : Nat) (hn : n ≥ 3) :
    ∃ w : List Nat, IsFactorDn n hn w ∧ w.reverse = w ∧ w.length = 4 * n * n := by
  let Lb := 2 * n * n
  have hLb : Lb ≥ 18 := two_nn_ge n hn
  have hq0 : seqDn n hn (Lb - 1) = 0 := by
    have e : Lb - 1 = Lb * 0 + (Lb - 1) := by omega
    rw [e, seqDn_step n hn 0 (Lb - 1) (by omega), seqDn_zero]
    have hpal := colDn_block0_palindrome n hn 0 (by omega)
    have e0 : Lb - 1 - 0 = Lb - 1 := by omega
    rw [e0] at hpal
    rw [hpal, colDn_const_prefix n 0 0 hn (by omega) (by omega)]
  have hq1 : seqDn n hn Lb = 0 := by
    have e : Lb = Lb * 1 + 0 := by omega
    rw [e, seqDn_step n hn 1 0 (by omega), colDn_const_prefix n 0 _ hn (by omega) (seqDn_lt n hn 1)]
  let pos := Lb * (Lb - 1)
  let w := windowDn n hn pos (4 * n * n)
  have hlen : w.length = 4 * n * n := by simp [w, windowDn]
  have h4nn : 4 * n * n = Lb + Lb := by
    dsimp [Lb]; rw [show 4 * n = 2 * n + 2 * n by omega, Nat.add_mul]
  have hval : ∀ t < 4 * n * n,
      seqDn n hn (pos + t) = if t < Lb then colDn n t 0 else colDn n (t - Lb) 0 := by
    intro t ht
    by_cases hlt : t < Lb
    · rw [ite_true_of hlt]
      dsimp only [pos]
      rw [seqDn_step n hn (Lb - 1) t hlt, hq0]
    · rw [ite_false_of hlt]
      have hrew : pos + t = Lb * Lb + (t - Lb) := by
        dsimp only [pos]
        have : Lb * (Lb - 1) + Lb = Lb * Lb := by
          have := Nat.mul_add Lb (Lb - 1) 1
          rw [Nat.mul_one] at this
          have h1 : Lb - 1 + 1 = Lb := by omega
          rw [h1] at this; exact this.symm
        omega
      rw [hrew, seqDn_step n hn Lb (t - Lb) (by omega), hq1]
  refine ⟨w, ⟨pos, by rw [hlen]⟩, ?_, hlen⟩
  apply List.ext_getElem (by simp)
  intro t ht1 ht2
  rw [List.getElem_reverse]
  have ht : t < 4 * n * n := by simp only [List.length_reverse, hlen] at ht1; exact ht1
  simp only [w, windowDn, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  rw [hval (4 * n * n - 1 - t) (by omega), hval t ht]
  by_cases hlt : t < Lb
  · have hge : ¬ (4 * n * n - 1 - t < Lb) := by omega
    rw [ite_false_of hge, ite_true_of hlt]
    have e : 4 * n * n - 1 - t - Lb = Lb - 1 - t := by omega
    rw [e]
    exact colDn_block0_palindrome n hn t hlt
  · have hlt2 : 4 * n * n - 1 - t < Lb := by omega
    rw [ite_true_of hlt2, ite_false_of hlt]
    have e : 4 * n * n - 1 - t = Lb - 1 - (t - Lb) := by omega
    rw [e]
    exact colDn_block0_palindrome n hn (t - Lb) (by omega)

/-- **Universal Exact Maximum Palindrome Theorem for ALL `n ≥ 4`** (resolves Open Problem #2!):
    For EVERY `n ≥ 4`, NO palindromic factor of `x_n` has length `> 4n²`, while `H_0 H_0` attains
    length `4n²`! Thus the longest palindrome in `x_n` has **exact length `4n²`** for every `n ≥ 4`
    (and `36` at `n = 3`). -/
theorem seqDn_no_palindrome_gt_4nn (n : Nat) (hn4 : n ≥ 4) (w : List Nat)
    (hw : IsFactorDn n (by omega) w) (hpal : w.reverse = w) (hlen : w.length > 4 * n * n) :
    False := by
  have hn : n ≥ 3 := by omega
  have hLb : 2 * n * n ≥ 32 := two_nn_ge4 n hn4
  have h4nn_eq : 4 * n * n = 2 * n * n + 2 * n * n := by
    rw [show 4 * n = 2 * n + 2 * n by omega, Nat.add_mul]
  have h2nn_comm : n * (2 * n) = 2 * n * n := Nat.mul_comm n (2 * n)
  obtain ⟨pos, hwin⟩ := hw
  have hget : ∀ k (hk : k < w.length), seqDn n hn (pos + k) = w[k]'hk := by
    intro k hk
    have h1 := congrArg (fun l => l[k]?) hwin
    rw [List.getElem?_eq_getElem (by simp [windowDn]; exact hk),
        List.getElem?_eq_getElem hk] at h1
    have h2 := Option.some.inj h1
    simpa [windowDn] using h2
  have hsym_w : ∀ k < w.length, seqDn n hn (pos + (w.length - 1 - k)) = seqDn n hn (pos + k) := by
    intro k hk
    rw [hget (w.length - 1 - k) (by omega), hget k hk]
    have h1 := congrArg (fun l => l[k]?) hpal
    rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hk),
        List.getElem?_eq_getElem hk, List.getElem_reverse] at h1
    exact Option.some.inj h1
  -- Case 1: Odd length `w.length ≥ 3` is immediately impossible by `no_odd_palindrome_ge_3_for_n_ge_4`!
  by_cases hpar : w.length % 2 = 1
  · let mid := w.length / 2
    have h1 := hsym_w (mid - 1) (by omega)
    have e : w.length - 1 - (mid - 1) = (mid - 1) + 2 := by omega
    rw [e, show pos + (mid - 1 + 2) = (pos + (mid - 1)) + 2 by omega] at h1
    exact no_odd_palindrome_ge_3_for_n_ge_4 n hn4 (pos + (mid - 1)) h1.symm
  -- Case 2: Even length `w.length ≥ 4 * n * n + 2`: pass to centered palindrome of length `4 * n * n + 2`!
  · let L := 4 * n * n + 2
    have hL_le : L ≤ w.length := by dsimp [L]; omega
    let off := (w.length - L) / 2
    have hoff_sym : 2 * off + L = w.length := by dsimp [off, L]; omega
    let i := pos + off
    have hL_sym : ∀ d < L, seqDn n hn (i + (L - 1 - d)) = seqDn n hn (i + d) := by
      intro d hd
      have h1 := hsym_w (off + d) (by omega)
      have e1 : pos + (w.length - 1 - (off + d)) = i + (L - 1 - d) := by dsimp [i]; omega
      have e2 : pos + (off + d) = i + d := by dsimp [i]; omega
      rw [e1, e2] at h1
      exact h1
    -- Helper 1: For `n ≥ 4`, `seqDn (m + 1) = seqDn m ↔ (m + 1) % n = 0 ∧ inC1 m ≠ inC1 (m + 1)`!
    have heq_iff : ∀ m, seqDn n hn (m + 1) = seqDn n hn m ↔
        (m + 1) % n = 0 ∧ inC1 n hn m ≠ inC1 n hn (m + 1) := by
      intro m
      have hd := seqDn_step_diff n hn m
      dsimp only at hd
      have hlt1 : seqDn n hn (m + 1) < n := seqDn_lt n hn (m + 1)
      have hlt0 : seqDn n hn m < n := seqDn_lt n hn m
      have hd0_iff : (seqDn n hn (m + 1) + n - seqDn n hn m) % n = 0 ↔
          seqDn n hn (m + 1) = seqDn n hn m := by
        constructor
        · intro h0
          by_cases hge : seqDn n hn (m + 1) ≥ seqDn n hn m
          · have e : seqDn n hn (m + 1) + n - seqDn n hn m = (seqDn n hn (m + 1) - seqDn n hn m) + n := by omega
            rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
        · intro heq; rw [heq]; have : seqDn n hn m + n - seqDn n hn m = n := by omega
          rw [this, Nat.mod_self]
      rw [← hd0_iff]
      by_cases hdiv : (m + 1) % n = 0
      · rw [ite_false_of (by intro h; exact h hdiv)] at hd
        by_cases hfl : inC1 n hn m ≠ inC1 n hn (m + 1)
        · rw [ite_true_of hfl] at hd
          simp [hd, hdiv, hfl]
        · rw [ite_false_of hfl] at hd
          have hne0 : (seqDn n hn (m + 1) + n - seqDn n hn m) % n ≠ 0 := by
            cases hc : inC1 n hn m <;> (rw [hc] at hd; simp at hd; omega)
          simp [hne0, hfl]
      · rw [ite_true_of hdiv] at hd
        have hne0 : (seqDn n hn (m + 1) + n - seqDn n hn m) % n ≠ 0 := by
          cases hc : inC1 n hn m <;> (rw [hc] at hd; simp at hd; omega)
        simp [hne0, hdiv]
    -- Helper 2: Express `inC1` cleanly in terms of the permutation index `T = m / n`!
    let inC1P (T : Nat) : Bool :=
      let q := T / (2 * n)
      let s := T % (2 * n)
      let k := seqDn n hn q
      decide (n - k ≤ s ∧ s ≤ 2 * n - 1 - k)
    have hinC1_perm : ∀ T j, j < n → inC1 n hn (T * n + j) = inC1P T := by
      intro T j hj
      unfold inC1; dsimp only [inC1P]
      let q := T / (2 * n)
      let s := T % (2 * n)
      have hs : s < 2 * n := Nat.mod_lt T (by omega)
      have hT : T = (2 * n) * q + s := (Nat.div_add_mod T (2 * n)).symm
      have hsn_lt : s * n + j < 2 * n * n := by
        have h1 : (s + 1) * n ≤ (2 * n) * n := Nat.mul_le_mul_right n (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hrew : T * n + j = (2 * n * n) * q + (s * n + j) := by
        conv => lhs; rw [hT, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm q n, ← Nat.mul_assoc]
        omega
      have hdivL : (T * n + j) / (2 * n * n) = q := by
        rw [hrew, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hsn_lt, Nat.add_zero]
      have hmodL : (T * n + j) % (2 * n * n) = s * n + j := by
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hsn_lt]
      have hdiv_s : (s * n + j) / n = s := by
        rw [Nat.mul_comm s n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
      rw [hdivL, hmodL, hdiv_s]
    -- Helper 3: Exact characterization of when `inC1P` flips between `2*n*Q + t` and `2*n*Q + t + 1`!
    have hflip_iff : ∀ Q t, t < 2 * n →
        (inC1P (2 * n * Q + t) ≠ inC1P (2 * n * Q + t + 1) ↔
         t = n - 1 - seqDn n hn Q ∨ t = 2 * n - 1 - seqDn n hn Q) := by
      intro Q t ht
      have hk : seqDn n hn Q < n := seqDn_lt n hn Q
      have hdiv1 : (2 * n * Q + t) / (2 * n) = Q := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero]
      have hmod1 : (2 * n * Q + t) % (2 * n) = t := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
      have hP1 : inC1P (2 * n * Q + t) = decide (n - seqDn n hn Q ≤ t ∧ t ≤ 2 * n - 1 - seqDn n hn Q) := by
        dsimp only [inC1P]; rw [hdiv1, hmod1]
      by_cases hlast : t < 2 * n - 1
      · have ht1 : t + 1 < 2 * n := by omega
        have hdiv2 : (2 * n * Q + t + 1) / (2 * n) = Q := by
          rw [Nat.add_assoc, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht1, Nat.add_zero]
        have hmod2 : (2 * n * Q + t + 1) % (2 * n) = t + 1 := by
          rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt ht1]
        have hP2 : inC1P (2 * n * Q + t + 1) =
            decide (n - seqDn n hn Q ≤ t + 1 ∧ t + 1 ≤ 2 * n - 1 - seqDn n hn Q) := by
          dsimp only [inC1P]; rw [hdiv2, hmod2]
        rw [hP1, hP2]
        constructor
        · intro hne
          by_cases h1 : n - seqDn n hn Q ≤ t ∧ t ≤ 2 * n - 1 - seqDn n hn Q
          · by_cases h2 : n - seqDn n hn Q ≤ t + 1 ∧ t + 1 ≤ 2 * n - 1 - seqDn n hn Q
            · rw [decide_eq_true h1, decide_eq_true h2] at hne; exact absurd rfl hne
            · right; omega
          · by_cases h2 : n - seqDn n hn Q ≤ t + 1 ∧ t + 1 ≤ 2 * n - 1 - seqDn n hn Q
            · left; omega
            · rw [decide_eq_false h1, decide_eq_false h2] at hne; exact absurd rfl hne
        · rintro (rfl | rfl)
          · have hf : ¬ (n - seqDn n hn Q ≤ n - 1 - seqDn n hn Q ∧ n - 1 - seqDn n hn Q ≤ 2 * n - 1 - seqDn n hn Q) := by omega
            have ht' : n - seqDn n hn Q ≤ n - 1 - seqDn n hn Q + 1 ∧ n - 1 - seqDn n hn Q + 1 ≤ 2 * n - 1 - seqDn n hn Q := by omega
            rw [decide_eq_false hf, decide_eq_true ht']; decide
          · have ht' : n - seqDn n hn Q ≤ 2 * n - 1 - seqDn n hn Q ∧ 2 * n - 1 - seqDn n hn Q ≤ 2 * n - 1 - seqDn n hn Q := by omega
            have hf : ¬ (n - seqDn n hn Q ≤ 2 * n - 1 - seqDn n hn Q + 1 ∧ 2 * n - 1 - seqDn n hn Q + 1 ≤ 2 * n - 1 - seqDn n hn Q) := by omega
            rw [decide_eq_true ht', decide_eq_false hf]; decide
      · have ht_eq : t = 2 * n - 1 := by omega
        subst ht_eq
        have he2 : 2 * n * Q + (2 * n - 1) + 1 = 2 * n * (Q + 1) + 0 := by rw [Nat.mul_succ]; omega
        have hdiv2 : (2 * n * (Q + 1) + 0) / (2 * n) = Q + 1 := by
          rw [Nat.add_zero, Nat.mul_div_right _ (by omega)]
        have hmod2 : (2 * n * (Q + 1) + 0) % (2 * n) = 0 := by
          rw [Nat.add_zero, Nat.mul_mod_right]
        have hk2 : seqDn n hn (Q + 1) < n := seqDn_lt n hn (Q + 1)
        have hP2 : inC1P (2 * n * Q + (2 * n - 1) + 1) = false := by
          rw [he2]; dsimp only [inC1P]; rw [hdiv2, hmod2]
          simp; omega
        rw [hP1, hP2]
        constructor
        · intro hne
          have ht' : n - seqDn n hn Q ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ 2 * n - 1 - seqDn n hn Q := by
            cases hdec : decide (n - seqDn n hn Q ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ 2 * n - 1 - seqDn n hn Q)
            · rw [hdec] at hne; exact absurd rfl hne
            · exact of_decide_eq_true hdec
          right; omega
        · intro hor
          have hk0 : seqDn n hn Q = 0 := by omega
          have ht' : n - seqDn n hn Q ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ 2 * n - 1 - seqDn n hn Q := by omega
          simp [ht']
    -- Step 1: Center equality `d = 2 * n * n` forces `(i + 1) % n = 0` and an `R`-move at `i + 2 * n * n`!
    have hcenter_eq : seqDn n hn (i + 2 * n * n + 1) = seqDn n hn (i + 2 * n * n) := by
      have h1 := hL_sym (2 * n * n) (by dsimp [L]; omega)
      have e : L - 1 - 2 * n * n = 2 * n * n + 1 := by dsimp [L]; omega
      rw [e, ← Nat.add_assoc] at h1
      exact h1
    have ⟨hmid_div, hmid_flip⟩ := (heq_iff (i + 2 * n * n)).mp hcenter_eq
    have hi_div : (i + 1) % n = 0 := by
      have e : i + 2 * n * n + 1 = (i + 1) + n * (2 * n) := by omega
      rw [e, Nat.add_mul_mod_self_left] at hmid_div
      exact hmid_div
    have hi_mod : i % n = n - 1 := by
      have hdm := Nat.div_add_mod i n
      have hlt := Nat.mod_lt i (by omega : 0 < n)
      have e : (i + 1) % n = (i % n + 1) % n := by
        conv => lhs; rw [← hdm, Nat.add_assoc, Nat.mul_add_mod]
      rw [e] at hi_div
      by_cases hlt1 : i % n + 1 < n
      · rw [Nat.mod_eq_of_lt hlt1] at hi_div; omega
      · omega
    -- Step 2: Symmetry of `inC1P` flips for EVERY `u ≤ 4 * n`:
    -- `T0 := i / n`, so `i + u * n = (T0 + u) * n + (n - 1)`!
    let T0 := i / n
    have hi_eq : i = T0 * n + (n - 1) := by
      have := Nat.div_add_mod i n; rw [hi_mod, Nat.mul_comm] at this; exact this.symm
    have hflip_sym : ∀ u ≤ 4 * n,
        inC1P (T0 + u) ≠ inC1P (T0 + u + 1) ↔ inC1P (T0 + (4 * n - u)) ≠ inC1P (T0 + (4 * n - u) + 1) := by
      intro u hu
      have hpos_eq : ∀ v, i + v * n = (T0 + v) * n + (n - 1) := by
        intro v; rw [hi_eq, Nat.add_mul]; omega
      have hpos1_eq : ∀ v, i + v * n + 1 = (T0 + v + 1) * n + 0 := by
        intro v
        have h1 : (T0 + v + 1) * n = (T0 + v) * n + n := by rw [Nat.add_mul, Nat.one_mul]
        rw [hpos_eq v, h1]; omega
      have hdiv_v : ∀ v, (i + v * n + 1) % n = 0 := by
        intro v; rw [hpos1_eq v, Nat.add_zero, Nat.mul_mod_left]
      have hbridge : ∀ v,
          seqDn n hn (i + v * n + 1) = seqDn n hn (i + v * n) ↔
          inC1P (T0 + v) ≠ inC1P (T0 + v + 1) := by
        intro v
        rw [heq_iff (i + v * n)]
        simp only [hdiv_v v, true_and]
        rw [hpos1_eq v, hpos_eq v, hinC1_perm (T0 + v) (n - 1) (by omega),
            hinC1_perm (T0 + v + 1) 0 (by omega)]
      rw [← hbridge u, ← hbridge (4 * n - u)]
      have h1 := hL_sym (u * n) (by
        have : u * n ≤ (4 * n) * n := Nat.mul_le_mul_right n hu
        dsimp [L]; omega)
      have h2 := hL_sym (u * n + 1) (by
        have : u * n ≤ (4 * n) * n := Nat.mul_le_mul_right n hu
        dsimp [L]; omega)
      have e1 : L - 1 - u * n = (4 * n - u) * n + 1 := by
        have hsub : (4 * n - u) * n + u * n = 4 * n * n := by
          rw [← Nat.add_mul, show 4 * n - u + u = 4 * n by omega]
        dsimp [L]; omega
      have e2 : L - 1 - (u * n + 1) = (4 * n - u) * n := by
        have hsub : (4 * n - u) * n + u * n = 4 * n * n := by
          rw [← Nat.add_mul, show 4 * n - u + u = 4 * n by omega]
        dsimp [L]; omega
      rw [e1, ← Nat.add_assoc] at h1
      rw [e2, ← Nat.add_assoc] at h2
      rw [← h1, ← h2]
      exact ⟨Eq.symm, Eq.symm⟩
    -- Step 3: Decompose `Tmid := T0 + 2 * n = 2 * n * Q + t` (`Q ≥ 1`, `t < 2 * n`)!
    let Tmid := T0 + 2 * n
    let Q := Tmid / (2 * n)
    let t := Tmid % (2 * n)
    have hQ_ge_1 : Q ≥ 1 := by
      have h1 : 1 * (2 * n) ≤ Tmid := by rw [Nat.one_mul]; exact Nat.le_add_left (2 * n) T0
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    have ht_lt : t < 2 * n := Nat.mod_lt Tmid (by omega)
    have hTmid_eq : Tmid = 2 * n * Q + t := (Nat.div_add_mod Tmid (2 * n)).symm
    have hmid_flipP : inC1P (2 * n * Q + t) ≠ inC1P (2 * n * Q + t + 1) := by
      have e1 : i + 2 * n * n = Tmid * n + (n - 1) := by
        rw [hi_eq]; dsimp [Tmid]; rw [Nat.add_mul]; omega
      have e2 : i + 2 * n * n + 1 = (Tmid + 1) * n + 0 := by
        have h1 : (Tmid + 1) * n = Tmid * n + n := by rw [Nat.add_mul, Nat.one_mul]
        rw [e1, h1]; omega
      rw [e2, e1, hinC1_perm Tmid (n - 1) (by omega), hinC1_perm (Tmid + 1) 0 (by omega),
          hTmid_eq] at hmid_flip
      exact hmid_flip
    let a := seqDn n hn (Q - 1)
    let b := seqDn n hn Q
    let c := seqDn n hn (Q + 1)
    have ha_lt : a < n := seqDn_lt n hn (Q - 1)
    have hb_lt : b < n := seqDn_lt n hn Q
    have hc_lt : c < n := seqDn_lt n hn (Q + 1)
    have ht_cases : t = n - 1 - b ∨ t = 2 * n - 1 - b := (hflip_iff Q t ht_lt).mp hmid_flipP
    -- Step 4: Both cases force `a = b` and `c = b`, hence `seqDn (Q - 1) = seqDn (Q + 1)`, contradiction!
    have h_ab_cb : a = b ∧ c = b := by
      rcases ht_cases with ht1 | ht2
      · -- Case A: `t = n - 1 - b`
        -- (1) `u = 3*n` flips (`2nQ + 2n - 1 - b`), so by symmetry `u = n` flips (`2n(Q-1) + (2n - 1 - b)`), forcing `a = b`!
        have h3n_eq : T0 + 3 * n = 2 * n * Q + (2 * n - 1 - b) := by
          have : T0 + 3 * n = Tmid + n := by dsimp [Tmid]; omega
          rw [this, hTmid_eq, ht1]; omega
        have h3n_flip : inC1P (T0 + 3 * n) ≠ inC1P (T0 + 3 * n + 1) := by
          rw [h3n_eq]; exact (hflip_iff Q (2 * n - 1 - b) (by omega)).mpr (Or.inr rfl)
        have hn_flip : inC1P (T0 + n) ≠ inC1P (T0 + n + 1) :=
          (hflip_sym n (by omega)).mpr (by simpa [show 4 * n - n = 3 * n by omega] using h3n_flip)
        have hn_eq : T0 + n = 2 * n * (Q - 1) + (2 * n - 1 - b) := by
          have h1 : 2 * n * (Q - 1) + 2 * n = 2 * n * Q := by
            have := Nat.mul_add (2 * n) (Q - 1) 1
            rw [Nat.mul_one, show Q - 1 + 1 = Q by omega] at this; exact this.symm
          have h2 : T0 + n + n = Tmid := by dsimp [Tmid]; omega
          rw [hTmid_eq, ht1] at h2; omega
        rw [hn_eq] at hn_flip
        have hab_or := (hflip_iff (Q - 1) (2 * n - 1 - b) (by omega)).mp hn_flip
        have hab : a = b := by dsimp only [a] at hab_or ⊢; omega
        -- (2) `u = 0` flips (`2n(Q-1) + (n - 1 - a)`), so by symmetry `u = 4*n` flips (`2n(Q+1) + (n - 1 - b)`), forcing `c = b`!
        have h0_eq : T0 + 0 = 2 * n * (Q - 1) + (n - 1 - a) := by
          have h1 : 2 * n * (Q - 1) + 2 * n = 2 * n * Q := by
            have := Nat.mul_add (2 * n) (Q - 1) 1
            rw [Nat.mul_one, show Q - 1 + 1 = Q by omega] at this; exact this.symm
          have h2 : T0 + 2 * n = Tmid := rfl
          rw [hTmid_eq, ht1] at h2; omega
        have h0_flip : inC1P (T0 + 0) ≠ inC1P (T0 + 0 + 1) := by
          rw [h0_eq]; exact (hflip_iff (Q - 1) (n - 1 - a) (by omega)).mpr (Or.inl rfl)
        have h4n_flip : inC1P (T0 + 4 * n) ≠ inC1P (T0 + 4 * n + 1) :=
          (hflip_sym 0 (by omega)).mp h0_flip
        have h4n_eq : T0 + 4 * n = 2 * n * (Q + 1) + (n - 1 - b) := by
          have h1 : 2 * n * (Q + 1) = 2 * n * Q + 2 * n := Nat.mul_succ (2 * n) Q
          have h2 : T0 + 4 * n = Tmid + 2 * n := by dsimp [Tmid]; omega
          rw [h2, hTmid_eq, ht1, h1]; omega
        rw [h4n_eq] at h4n_flip
        have hcb_or := (hflip_iff (Q + 1) (n - 1 - b) (by omega)).mp h4n_flip
        have hcb : c = b := by dsimp only [c] at hcb_or ⊢; omega
        exact ⟨hab, hcb⟩
      · -- Case B: `t = 2 * n - 1 - b`
        -- (1) `u = n` flips (`2nQ + n - 1 - b`), so by symmetry `u = 3*n` flips (`2n(Q+1) + (n - 1 - b)`), forcing `c = b`!
        have hn_eq : T0 + n = 2 * n * Q + (n - 1 - b) := by
          have h2 : T0 + n + n = Tmid := by dsimp [Tmid]; omega
          rw [hTmid_eq, ht2] at h2; omega
        have hn_flip : inC1P (T0 + n) ≠ inC1P (T0 + n + 1) := by
          rw [hn_eq]; exact (hflip_iff Q (n - 1 - b) (by omega)).mpr (Or.inl rfl)
        have h3n_flip : inC1P (T0 + 3 * n) ≠ inC1P (T0 + 3 * n + 1) := by
          have h := (hflip_sym n (by omega)).mp hn_flip
          simpa [show 4 * n - n = 3 * n by omega] using h
        have h3n_eq : T0 + 3 * n = 2 * n * (Q + 1) + (n - 1 - b) := by
          have h1 : 2 * n * (Q + 1) = 2 * n * Q + 2 * n := Nat.mul_succ (2 * n) Q
          have h2 : T0 + 3 * n = Tmid + n := by dsimp [Tmid]; omega
          rw [h2, hTmid_eq, ht2, h1]; omega
        rw [h3n_eq] at h3n_flip
        have hcb_or := (hflip_iff (Q + 1) (n - 1 - b) (by omega)).mp h3n_flip
        have hcb : c = b := by dsimp only [c] at hcb_or ⊢; omega
        -- (2) `u = 4*n` flips (`2n(Q+1) + (2n - 1 - c)`), so by symmetry `u = 0` flips (`2n(Q-1) + (2n - 1 - b)`), forcing `a = b`!
        have h4n_eq : T0 + 4 * n = 2 * n * (Q + 1) + (2 * n - 1 - c) := by
          have h1 : 2 * n * (Q + 1) = 2 * n * Q + 2 * n := Nat.mul_succ (2 * n) Q
          have h2 : T0 + 4 * n = Tmid + 2 * n := by dsimp [Tmid]; omega
          rw [h2, hTmid_eq, ht2, h1, hcb]; omega
        have h4n_flip : inC1P (T0 + 4 * n) ≠ inC1P (T0 + 4 * n + 1) := by
          rw [h4n_eq]; exact (hflip_iff (Q + 1) (2 * n - 1 - c) (by omega)).mpr (Or.inr rfl)
        have h0_flip : inC1P (T0 + 0) ≠ inC1P (T0 + 0 + 1) :=
          (hflip_sym 0 (by omega)).mpr (by simpa using h4n_flip)
        have h0_eq : T0 + 0 = 2 * n * (Q - 1) + (2 * n - 1 - b) := by
          have h1 : 2 * n * (Q - 1) + 2 * n = 2 * n * Q := by
            have := Nat.mul_add (2 * n) (Q - 1) 1
            rw [Nat.mul_one, show Q - 1 + 1 = Q by omega] at this; exact this.symm
          have h2 : T0 + 2 * n = Tmid := rfl
          rw [hTmid_eq, ht2] at h2; omega
        rw [h0_eq] at h0_flip
        have hab_or := (hflip_iff (Q - 1) (2 * n - 1 - b) (by omega)).mp h0_flip
        have hab : a = b := by dsimp only [a] at hab_or ⊢; omega
        exact ⟨hab, hcb⟩
    have hac : seqDn n hn (Q - 1) = seqDn n hn ((Q - 1) + 2) := by
      have e : (Q - 1) + 2 = Q + 1 := by omega
      rw [e]; exact h_ab_cb.1.trans h_ab_cb.2.symm
    exact no_odd_palindrome_ge_3_for_n_ge_4 n hn4 (Q - 1) hac

/-- Bundled exact maximum palindrome theorem for ALL `n ≥ 4`:
    max odd palindrome length is `1`, and max palindrome length is **exact** `4n²`! -/
theorem seqDn_max_palindrome_exact (n : Nat) (hn4 : n ≥ 4) :
    (∀ w, IsFactorDn n (by omega) w → w.reverse = w → w.length ≤ 4 * n * n) ∧
    (∃ w, IsFactorDn n (by omega) w ∧ w.reverse = w ∧ w.length = 4 * n * n) ∧
    (∀ w, IsFactorDn n (by omega) w → w.reverse = w → w.length % 2 = 1 → w.length = 1) := by
  refine ⟨fun w hw hpal => ?_, seqDn_palindrome_4nn n (by omega), fun w hw hpal hodd => ?_⟩
  · apply Classical.byContradiction
    intro hgt
    exact seqDn_no_palindrome_gt_4nn n hn4 w hw hpal (by omega)
  · apply Classical.byContradiction
    intro hne1
    have hge3 : w.length ≥ 3 := by omega
    obtain ⟨pos, hwin⟩ := hw
    let mid := w.length / 2
    have hget : ∀ k (hk : k < w.length), seqDn n (by omega) (pos + k) = w[k]'hk := by
      intro k hk
      have h1 := congrArg (fun l => l[k]?) hwin
      rw [List.getElem?_eq_getElem (by simp [windowDn]; exact hk),
          List.getElem?_eq_getElem hk] at h1
      simpa [windowDn] using Option.some.inj h1
    have hsym : w[w.length - 1 - (mid - 1)]'(by omega) = w[mid - 1]'(by omega) := by
      have h1 := congrArg (fun l => l[mid - 1]?) hpal
      rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
          List.getElem?_eq_getElem (by omega), List.getElem_reverse] at h1
      exact Option.some.inj h1
    have h1 := hget (mid - 1) (by omega)
    have h2 := hget (w.length - 1 - (mid - 1)) (by omega)
    have e : pos + (w.length - 1 - (mid - 1)) = (pos + (mid - 1)) + 2 := by omega
    rw [e, hsym, ← h1] at h2
    exact no_odd_palindrome_ge_3_for_n_ge_4 n hn4 (pos + (mid - 1)) h2.symm

/-- **Unique Property 3 of `n = 3`**:
    For EVERY `n ≥ 4`, length `3*n - 2` is NOT 1-balanced in `x_n`: letter `n - 3` occurs at least 4 times
    in the length-`(3*n - 2)` window starting at `n² - n - 1`, and at most 2 times in the length-`(3*n - 2)`
    window starting at `n² + n + 1`!
    (Whereas at `n = 3`, `3*n - 2 = 7` IS 1-balanced, proved in `ComplexityAndAbelian.abelian_7_one_balanced`.) -/
theorem not_one_balanced_3nm2_for_n_ge_4 (n : Nat) (hn4 : n ≥ 4) :
    let hn : n ≥ 3 := by omega
    let L := 3 * n - 2
    let c := n - 3
    (windowDn n hn (n * n - n - 1) L).count c ≥ 4 ∧
    (windowDn n hn (n * n + n + 1) L).count c ≤ 2 := by
  have hn : n ≥ 3 := by omega
  have hnn : n * n ≥ 4 * n := nn_ge4 n hn4
  have h2nn : 2 * n * n = n * n + n * n := two_nn_eq_nn_add_nn n
  let Lb := 2 * n * n
  let L := 3 * n - 2
  let c := n - 3
  -- Helper: count of `c` in `windowDn` equals count of indices `d < L` with `seqDn (pos + d) = c`
  -- Part 1: Exhibits 4 distinct indices `0 < n - 1 < n + 2 < 2*n + 1 < 3*n - 2` where `seqDn (n^2 - n - 1 + d) = n - 3`!
  have hval_B0 : ∀ r < Lb, seqDn n hn r = colDn n r 0 := fun r hr => by
    have hrew : r = Lb * 0 + r := by omega
    conv => lhs; rw [hrew]
    rw [seqDn_step n hn 0 r hr, seqDn_zero]
  have h1 : seqDn n hn (n * n - n - 1 + 0) = c := by
    rw [hval_B0 _ (by omega)]
    have hrew : n * n - n - 1 + 0 = (n - 2) * n + (n - 1) := by
      rw [Nat.sub_mul, Nat.mul_comm 2 n]; omega
    rw [hrew, colDn_tj n (n - 2) (n - 1) 0 hn (by omega) (by omega), ite_false_of (by intro h; omega)]
    have : n - 2 + (n - 1) = (n - 3) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : seqDn n hn (n * n - n - 1 + (n - 1)) = c := by
    rw [hval_B0 _ (by omega)]
    have hrew : n * n - n - 1 + (n - 1) = (n - 1) * n + (n - 2) := by
      rw [Nat.sub_mul, Nat.one_mul]; omega
    rw [hrew, colDn_tj n (n - 1) (n - 2) 0 hn (by omega) (by omega), ite_false_of (by intro h; omega)]
    have : n - 1 + (n - 2) = (n - 3) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h3 : seqDn n hn (n * n - n - 1 + (n + 2)) = c := by
    rw [hval_B0 _ (by omega)]
    have hrew : n * n - n - 1 + (n + 2) = n * n + 1 := by omega
    rw [hrew, colDn_tj n n 1 0 hn (by omega) (by omega), ite_true_of ⟨by omega, by omega⟩]
    have : 4 * n - 2 - 2 * 0 - n - 1 = (n - 3) + n * 2 := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h4 : seqDn n hn (n * n - n - 1 + (2 * n + 1)) = c := by
    rw [hval_B0 _ (by omega)]
    have hrew : n * n - n - 1 + (2 * n + 1) = (n + 1) * n + 0 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hrew, colDn_tj n (n + 1) 0 0 hn (by omega) (by omega), ite_true_of ⟨by omega, by omega⟩]
    have : 4 * n - 2 - 2 * 0 - (n + 1) - 0 = (n - 3) + n * 2 := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  -- Helper: general count lemma for a predicate on `List.range L`
  have hcount_ge4 : ∀ (f : Nat → Nat) (a1 a2 a3 a4 : Nat),
      a1 < a2 → a2 < a3 → a3 < a4 → a4 < L →
      f a1 = c → f a2 = c → f a3 = c → f a4 = c →
      ((List.range L).map f).count c ≥ 4 := by
    intro f a1 a2 a3 a4 h12 h23 h34 h4L hf1 hf2 hf3 hf4
    -- Count in `List.range M` satisfies `count (M + 1) = count M + (if f M == c then 1 else 0)`
    have hstep : ∀ M, ((List.range (M + 1)).map f).count c =
        ((List.range M).map f).count c + if f M == c then 1 else 0 := by
      intro M
      rw [List.range_succ, List.map_append, List.map_singleton, List.count_append, List.count_singleton]
    have hmono : ∀ M1 M2, M1 ≤ M2 → ((List.range M1).map f).count c ≤ ((List.range M2).map f).count c := by
      intro M1 M2 hle
      induction hle with
      | refl => exact Nat.le_refl _
      | step _ ih => rw [hstep]; split <;> omega
    have h1' : ((List.range (a1 + 1)).map f).count c ≥ 1 := by
      rw [hstep, hf1]; simp only [beq_self_eq_true, ↓reduceIte]; omega
    have h2' : ((List.range (a2 + 1)).map f).count c ≥ 2 := by
      have := hmono (a1 + 1) a2 (by omega)
      rw [hstep, hf2]; simp only [beq_self_eq_true, ↓reduceIte]; omega
    have h3' : ((List.range (a3 + 1)).map f).count c ≥ 3 := by
      have := hmono (a2 + 1) a3 (by omega)
      rw [hstep, hf3]; simp only [beq_self_eq_true, ↓reduceIte]; omega
    have h4' : ((List.range (a4 + 1)).map f).count c ≥ 4 := by
      have := hmono (a3 + 1) a4 (by omega)
      rw [hstep, hf4]; simp only [beq_self_eq_true, ↓reduceIte]; omega
    have := hmono (a4 + 1) L (by omega)
    omega
  constructor
  · exact hcount_ge4 (fun d => seqDn n hn (n * n - n - 1 + d)) 0 (n - 1) (n + 2) (2 * n + 1)
      (by omega) (by omega) (by omega) (by omega) h1 h2 h3 h4
  · -- Part 2: In `windowDn (n^2 + n + 1) (3*n - 2)`, prove ONLY AT MOST 2 indices `d < 3*n - 2` give `c = n - 3`!
    -- Specifically, `d` lies in `[0, n - 2]` (`t = n + 1`, `j ∈ [1, n - 1]`),
    -- `[n - 1, 2*n - 2]` (`t = n + 2`, `j ∈ [0, n - 1]`), or `[2*n - 1, 3*n - 3]` (`t = n + 3`, `j ∈ [0, n - 2]`).
    -- Show `seqDn (n^2 + n + 1 + d) = c → d = 2 * n - 2 ∨ d = 3 * n - 3`!!
    have honly2 : ∀ d < L, seqDn n hn (n * n + n + 1 + d) = c → d = 2 * n - 2 ∨ d = 3 * n - 3 := by
      intro d hd hval
      rw [hval_B0 _ (by omega)] at hval
      by_cases hd1 : d < n - 1
      · -- `t = n + 1`, `j = d + 1 ∈ [1, n - 1]`: value is `(3n - 3 - j) % n = (n - 3 - j) % n ≠ n - 3`!
        have hrew : n * n + n + 1 + d = (n + 1) * n + (d + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hrew, colDn_tj n (n + 1) (d + 1) 0 hn (by omega) (by omega), ite_true_of ⟨by omega, by omega⟩] at hval
        -- `(3*n - 4 - d) % n = n - 3` with `0 ≤ d ≤ n - 2` is impossible!
        by_cases h1 : d + 4 ≤ n
        · have : 4 * n - 2 - 2 * 0 - (n + 1) - (d + 1) = (n - 4 - d) + n * 2 := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hval; omega
        · have : 4 * n - 2 - 2 * 0 - (n + 1) - (d + 1) = (2 * n - 4 - d) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · by_cases hd2 : d < 2 * n - 1
        · -- `t = n + 2`, `j = d - (n - 1) ∈ [0, n - 1]`: value `(3n - 4 - j) % n = n - 3` iff `j = n - 1` (`d = 2*n - 2`)!
          have hrew : n * n + n + 1 + d = (n + 2) * n + (d - (n - 1)) := by
            rw [Nat.add_mul, Nat.mul_comm 2 n]; omega
          rw [hrew, colDn_tj n (n + 2) (d - (n - 1)) 0 hn (by omega) (by omega), ite_true_of ⟨by omega, by omega⟩] at hval
          let j := d - (n - 1)
          left
          by_cases h1 : j + 4 ≤ n
          · have : 4 * n - 2 - 2 * 0 - (n + 2) - j = (n - 4 - j) + n * 2 := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hval; omega
          · have : 4 * n - 2 - 2 * 0 - (n + 2) - j = (2 * n - 4 - j) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
        · -- `t = n + 3`, `j = d - (2*n - 1) ∈ [0, n - 2]`: value `(3n - 5 - j) % n = n - 3` iff `j = n - 2` (`d = 3*n - 3`)!
          have hrew : n * n + n + 1 + d = (n + 3) * n + (d - (2 * n - 1)) := by
            rw [Nat.add_mul, Nat.mul_comm 3 n]; omega
          rw [hrew, colDn_tj n (n + 3) (d - (2 * n - 1)) 0 hn (by omega) (by omega), ite_true_of ⟨by omega, by omega⟩] at hval
          let j := d - (2 * n - 1)
          right
          by_cases h1 : j + 5 ≤ n
          · have : 4 * n - 2 - 2 * 0 - (n + 3) - j = (n - 5 - j) + n * 2 := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hval; omega
          · have : 4 * n - 2 - 2 * 0 - (n + 3) - j = (2 * n - 5 - j) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
    -- Bound count by 2 using `honly2`!
    have hbound : ∀ M ≤ L,
        ((List.range M).map (fun d => seqDn n hn (n * n + n + 1 + d))).count c ≤
          (if 2 * n - 2 < M then 1 else 0) + (if 3 * n - 3 < M then 1 else 0) := by
      intro M hM
      induction M with
      | zero => simp
      | succ M ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.count_append, List.count_singleton]
        have ih' := ih (by omega)
        by_cases heq : seqDn n hn (n * n + n + 1 + M) = c
        · have hbeq : (seqDn n hn (n * n + n + 1 + M) == c) = true := beq_iff_eq.mpr heq
          rw [hbeq]; simp only [↓reduceIte]
          have hcases := honly2 M (by omega) heq
          rcases hcases with rfl | rfl <;> (split at ih' <;> split at ih' <;> split <;> split <;> omega)
        · have hbeq : (seqDn n hn (n * n + n + 1 + M) == c) = false := beq_false_of_ne heq
          rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
          split at ih' <;> split at ih' <;> split <;> split <;> omega
    change ((List.range L).map (fun d => seqDn n hn (n * n + n + 1 + d))).count c ≤ 2
    have := hbound L (Nat.le_refl L)
    split at this <;> split at this <;> omega

/-- **Unique Property 4 of `n = 3` / Universal Critical Exponent Lower Bound for ALL `n ≥ 4`**:
    Lifting the period-1 square `[1, 2, 2, 1]` occurring inside block `H_{n - 4}` produces an infinite
    family of repetitions in `x_n` with periods `p_m = (2*n²)^m` and overlaps `r_m` satisfying
    `(2*n² - 1) * (p_m + r_m) = (5*n² - n - 2) * p_m - n * (n - 1)` for EVERY `n ≥ 4` and `m ≥ 0`! -/
theorem seqDn_ce_lower_family (n : Nat) (hn4 : n ≥ 4) :
    ∀ m : Nat, ∃ i r : Nat,
      let p := (2 * n * n) ^ m
      (∀ d < r, seqDn n (by omega) (i + d) = seqDn n (by omega) (i + p + d)) ∧
      (2 * n * n - 1) * (p + r) = (5 * n * n - n - 2) * p - n * (n - 1) := by
  have hn : n ≥ 3 := by omega
  have hnn_ge : n * n ≥ 4 * n := nn_ge4 n hn4
  have h2nn_eq : 2 * n * n = n * n + n * n := two_nn_eq_nn_add_nn n
  let Lb := 2 * n * n
  have hLb : Lb ≥ 32 := two_nn_ge4 n hn4
  have h2n_le_Lb : 2 * n ≤ Lb := by change 2 * n ≤ 2 * n * n; omega
  -- Step 1: Prove the 4 exact block-boundary matching & mismatch lemmas for ALL `n ≥ 4`!
  -- (A) `lcs(1, b) = n` with mismatch `(n - 1, n - 3)` for `b ∈ {2, 3}`!
  have hL_even : ∀ b, (b = 2 ∨ b = 3) →
      (∀ d < n, colDn n (Lb - 1 - d) 1 = colDn n (Lb - 1 - d) b) ∧
      colDn n (Lb - 1 - n) 1 = n - 1 ∧ colDn n (Lb - 1 - n) b = n - 3 := by
    intro b hb
    have hmul : (2 * n - 1) * n = Lb - n := by
      have : (2 * n - 1 + 1) * n = (2 * n - 1) * n + n := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : 2 * n - 1 + 1 = 2 * n := by omega
      rw [h2] at this; omega
    have hmul2 : (2 * n - 2) * n = Lb - 2 * n := by
      have : (2 * n - 2 + 2) * n = (2 * n - 2) * n + 2 * n := by rw [Nat.add_mul]
      have h2 : 2 * n - 2 + 2 = 2 * n := by omega
      rw [h2] at this; omega
    refine ⟨fun d hd => ?_, ?_, ?_⟩
    · have hrew : Lb - 1 - d = (2 * n - 1) * n + (n - 1 - d) := by omega
      rw [hrew, colDn_tj n (2 * n - 1) (n - 1 - d) 1 hn (by omega) (by omega),
          colDn_tj n (2 * n - 1) (n - 1 - d) b hn (by omega) (by omega)]
      rw [ite_false_of (by intro h; omega), ite_false_of (by intro h; omega)]
    · have hrew : Lb - 1 - n = (2 * n - 2) * n + (n - 1) := by omega
      rw [hrew, colDn_tj n (2 * n - 2) (n - 1) 1 hn (by omega) (by omega), ite_true_of ⟨by omega, by omega⟩]
      have : 4 * n - 2 - 2 * 1 - (2 * n - 2) - (n - 1) = n - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · have hrew : Lb - 1 - n = (2 * n - 2) * n + (n - 1) := by omega
      rw [hrew, colDn_tj n (2 * n - 2) (n - 1) b hn (by omega) (by omega), ite_false_of (by intro h; omega)]
      have : 2 * n - 2 + (n - 1) = (n - 3) + n * 2 := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  -- (B) `lcp(2, b) = n * (n - 2)` with mismatch `(n - 4, n - 2)` for `b ∈ {1, 0}`!
  have hR_even : ∀ b, (b = 1 ∨ b = 0) →
      (∀ d < n * (n - 2), colDn n d 2 = colDn n d b) ∧
      colDn n (n * (n - 2)) 2 = n - 4 ∧ colDn n (n * (n - 2)) b = n - 2 := by
    intro b hb
    refine ⟨fun d hd => ?_, ?_, ?_⟩
    · let t := d / n; let j := d % n
      have ht : t < n - 2 := Nat.div_lt_of_lt_mul hd
      have hj : j < n := Nat.mod_lt d (by omega)
      have hd_eq : d = t * n + j := by
        have := Nat.div_add_mod d n; rw [Nat.mul_comm] at this; exact this.symm
      rw [hd_eq, colDn_tj n t j 2 hn (by omega) hj, colDn_tj n t j b hn (by omega) hj]
      rw [ite_false_of (by intro h; omega), ite_false_of (by intro h; omega)]
    · have hrew : n * (n - 2) = (n - 2) * n + 0 := by rw [Nat.mul_comm, Nat.add_zero]
      rw [hrew, colDn_tj n (n - 2) 0 2 hn (by omega) (by omega), ite_true_of ⟨by omega, by omega⟩]
      have : 4 * n - 2 - 2 * 2 - (n - 2) - 0 = (n - 4) + n * 2 := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have hrew : n * (n - 2) = (n - 2) * n + 0 := by rw [Nat.mul_comm, Nat.add_zero]
      rw [hrew, colDn_tj n (n - 2) 0 b hn (by omega) (by omega), ite_false_of (by intro h; omega)]
      rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  -- (C) `lcs(n - 1, n - 3) = n * (n - 3)` with mismatch `(1, 3)`!
  have hL_odd :
      (∀ d < n * (n - 3), colDn n (Lb - 1 - d) (n - 1) = colDn n (Lb - 1 - d) (n - 3)) ∧
      colDn n (Lb - 1 - n * (n - 3)) (n - 1) = 1 ∧
      colDn n (Lb - 1 - n * (n - 3)) (n - 3) = 3 := by
    have hmul3 : (n + 3) * n + n * (n - 3) = Lb := by
      rw [Nat.mul_comm n (n - 3), ← Nat.add_mul]
      have : n + 3 + (n - 3) = 2 * n := by omega
      rw [this]
    have hmul2 : (n + 2) * n + n + n * (n - 3) = Lb := by
      have : (n + 2 + 1) * n = (n + 2) * n + n := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : n + 2 + 1 = n + 3 := by omega
      rw [h2] at this; omega
    refine ⟨fun d hd => ?_, ?_, ?_⟩
    · let r := Lb - 1 - d
      let t := r / n; let j := r % n
      have hj : j < n := Nat.mod_lt r (by omega)
      have hr_lo : (n + 3) * n ≤ r := by omega
      have ht_lo : n + 3 ≤ t := by
        have := Nat.div_le_div_right (c := n) hr_lo
        rwa [Nat.mul_div_cancel _ (by omega)] at this
      have ht_hi : t < 2 * n := div_n_lt_2n (show r < 2 * n * n by omega)
      have hr_eq : r = t * n + j := by
        have := Nat.div_add_mod r n; rw [Nat.mul_comm] at this; exact this.symm
      change colDn n r (n - 1) = colDn n r (n - 3)
      rw [hr_eq, colDn_tj n t j (n - 1) hn ht_hi hj, colDn_tj n t j (n - 3) hn ht_hi hj]
      rw [ite_false_of (by intro h; omega), ite_false_of (by intro h; omega)]
    · have hrew : Lb - 1 - n * (n - 3) = (n + 2) * n + (n - 1) := by omega
      rw [hrew, colDn_tj n (n + 2) (n - 1) (n - 1) hn (by omega) (by omega), ite_false_of (by intro h; omega)]
      have : n + 2 + (n - 1) = 1 + n * 2 := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have hrew : Lb - 1 - n * (n - 3) = (n + 2) * n + (n - 1) := by omega
      rw [hrew, colDn_tj n (n + 2) (n - 1) (n - 3) hn (by omega) (by omega), ite_true_of ⟨by omega, by omega⟩]
      have : 4 * n - 2 - 2 * (n - 3) - (n + 2) - (n - 1) = 3 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  -- (D) `lcp(n - 4, n - 2) = 2 * n` with mismatch `(2, 0)`!
  have hR_odd :
      (∀ d < 2 * n, colDn n d (n - 4) = colDn n d (n - 2)) ∧
      colDn n (2 * n) (n - 4) = 2 ∧ colDn n (2 * n) (n - 2) = 0 := by
    refine ⟨fun d hd => ?_, ?_, ?_⟩
    · let t := d / n; let j := d % n
      have ht : t < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd)
      have hj : j < n := Nat.mod_lt d (by omega)
      have hd_eq : d = t * n + j := by
        have := Nat.div_add_mod d n; rw [Nat.mul_comm] at this; exact this.symm
      rw [hd_eq, colDn_tj n t j (n - 4) hn (by omega) hj, colDn_tj n t j (n - 2) hn (by omega) hj]
      rw [ite_false_of (by intro h; omega), ite_false_of (by intro h; omega)]
    · have hrew : 2 * n = 2 * n + 0 := by omega
      rw [hrew, colDn_tj n 2 0 (n - 4) hn (by omega) (by omega), ite_false_of (by intro h; omega)]
      rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    · have hrew : 2 * n = 2 * n + 0 := by omega
      rw [hrew, colDn_tj n 2 0 (n - 2) hn (by omega) (by omega), ite_true_of ⟨by omega, by omega⟩]
      have : 4 * n - 2 - 2 * (n - 2) - 2 - 0 = n * 2 := by omega
      rw [this, Nat.mul_mod_right]
  -- Step 2: Stronger inductive invariant tracking boundary pairs at level `m`:
  -- For `m` even: `L = (1, 2 or 3)`, `R = (2, 1 or 0)`; for `m` odd: `L = (n-1, n-3)`, `R = (n-4, n-2)`.
  suffices hinv : ∀ m : Nat, ∃ i r : Nat,
      let p := Lb ^ m
      i ≥ 1 ∧
      (∀ d < r, seqDn n hn (i + d) = seqDn n hn (i + p + d)) ∧
      (Lb - 1) * (p + r) = (5 * n * n - n - 2) * p - n * (n - 1) ∧
      (if m % 2 = 0 then
        seqDn n hn (i - 1) = 1 ∧ (seqDn n hn (i - 1 + p) = 2 ∨ seqDn n hn (i - 1 + p) = 3) ∧
        seqDn n hn (i + r) = 2 ∧ (seqDn n hn (i + r + p) = 1 ∨ seqDn n hn (i + r + p) = 0)
      else
        seqDn n hn (i - 1) = n - 1 ∧ seqDn n hn (i - 1 + p) = n - 3 ∧
        seqDn n hn (i + r) = n - 4 ∧ seqDn n hn (i + r + p) = n - 2) by
    intro m
    obtain ⟨i, r, _, hmatch, hformula, _⟩ := hinv m
    exact ⟨i, r, hmatch, hformula⟩
  intro m
  induction m with
  | zero =>
    -- Base `m = 0`: `[1, 2, 2, 1]` at index `(n - 4) * Lb + (4 * n - 2)` in block `H_{n - 4}`!
    let i0 := (n - 4) * Lb + (4 * n - 2)
    have hq_val : seqDn n hn (n - 4) = n - 4 := by
      have hrew : n - 4 = Lb * 0 + (n - 4) := by omega
      conv => lhs; rw [hrew]
      rw [seqDn_step n hn 0 (n - 4) (by omega), colDn_const_prefix n (n - 4) _ hn (by omega) (seqDn_lt n hn 0)]
    have hv0 : seqDn n hn i0 = 1 := by
      rw [show i0 = Lb * (n - 4) + (3 * n + (n - 2)) by rw [Nat.mul_comm]; omega,
          seqDn_step n hn (n - 4) _ (by omega), hq_val,
          colDn_tj n 3 (n - 2) (n - 4) hn (by omega) (by omega), ite_false_of (by intro h; omega)]
      have : 3 + (n - 2) = 1 + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hv1 : seqDn n hn (i0 + 1) = 2 := by
      rw [show i0 + 1 = Lb * (n - 4) + (3 * n + (n - 1)) by rw [Nat.mul_comm]; omega,
          seqDn_step n hn (n - 4) _ (by omega), hq_val,
          colDn_tj n 3 (n - 1) (n - 4) hn (by omega) (by omega), ite_false_of (by intro h; omega)]
      have : 3 + (n - 1) = 2 + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hv2 : seqDn n hn (i0 + 2) = 2 := by
      rw [show i0 + 2 = Lb * (n - 4) + (4 * n + 0) by rw [Nat.mul_comm]; omega,
          seqDn_step n hn (n - 4) _ (by omega), hq_val,
          colDn_tj n 4 0 (n - 4) hn (by omega) (by omega), ite_true_of ⟨by omega, by omega⟩]
      have : 4 * n - 2 - 2 * (n - 4) - 4 - 0 = 2 + n * 2 := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hv3 : seqDn n hn (i0 + 3) = 1 := by
      rw [show i0 + 3 = Lb * (n - 4) + (4 * n + 1) by rw [Nat.mul_comm]; omega,
          seqDn_step n hn (n - 4) _ (by omega), hq_val,
          colDn_tj n 4 1 (n - 4) hn (by omega) (by omega), ite_true_of ⟨by omega, by omega⟩]
      have : 4 * n - 2 - 2 * (n - 4) - 4 - 1 = 1 + n * 2 := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    refine ⟨i0 + 1, 1, by omega, ?_, ?_, ?_⟩
    · intro d hd
      have hd0 : d = 0 := by omega
      subst hd0; simp only [Nat.pow_zero, Nat.add_zero]
      rw [hv1, show i0 + 1 + 1 = i0 + 2 by omega, hv2]
    · simp only [Nat.pow_zero, Nat.mul_one]
      have hnn : n * (n - 1) = n * n - n := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have h5 : 5 * n * n = 2 * n * n + 2 * n * n + n * n := by rw [show 5 * n = 2 * n + 2 * n + n by omega, Nat.add_mul, Nat.add_mul]
      change (2 * n * n - 1) * 2 = 5 * n * n - n - 2 - n * (n - 1)
      omega
    · simp only [Nat.zero_mod, ↓reduceIte, Nat.pow_zero]
      have h1 : i0 + 1 - 1 = i0 := by omega
      have h2 : i0 + 1 - 1 + 1 = i0 + 1 := by omega
      have h3 : i0 + 1 + 1 = i0 + 2 := by omega
      have h4 : i0 + 1 + 1 + 1 = i0 + 3 := by omega
      rw [h4, h3, h2, h1, hv0, hv1, hv2, hv3]
      exact ⟨rfl, Or.inl rfl, rfl, Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨i, r, hi_pos, hmatch, hformula, hbdy⟩ := ih
    let p := Lb ^ m
    have hp_pos : 0 < p := Nat.pow_pos (by omega)
    have hpow : Lb ^ (m + 1) = Lb * p := by rw [Nat.pow_succ, Nat.mul_comm]
    -- Generic lift helper: given `eL, eR < Lb` with `eL + eR = n * (n - 1)`,
    -- matching suffix of length `eL` on `(i - 1, i - 1 + p)` and prefix of length `eR` on `(i + r, i + r + p)`,
    -- produces `(i' = Lb * i - eL, r' = Lb * r + n * (n - 1))`!
    have hlift_arith : (Lb - 1) * (Lb * p + (Lb * r + n * (n - 1))) =
        (5 * n * n - n - 2) * (Lb * p) - n * (n - 1) := by
      have hnn : n * (n - 1) ≤ (5 * n * n - n - 2) * p := by
        have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
        have h2 : n * n ≤ 5 * n * n - n - 2 := by
          have h5 : 5 * n * n = n * n + n * n + n * n + n * n + n * n := by
            rw [show 5 * n = n + n + n + n + n by omega, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
          omega
        have h3 : 5 * n * n - n - 2 ≤ (5 * n * n - n - 2) * p := Nat.le_mul_of_pos_right _ hp_pos
        exact Nat.le_trans h1 (Nat.le_trans h2 h3)
      have h1 : (Lb - 1) * (Lb * p + (Lb * r + n * (n - 1))) =
          Lb * ((Lb - 1) * (p + r)) + (Lb - 1) * (n * (n - 1)) := by
        rw [Nat.mul_add, Nat.mul_add, ← Nat.add_assoc]; congr 1
        rw [Nat.mul_add, Nat.mul_left_comm (Lb - 1) Lb p, Nat.mul_left_comm (Lb - 1) Lb r, ← Nat.mul_add, ← Nat.mul_add]
      rw [h1, hformula, Nat.mul_sub_left_distrib]
      have h2 : Lb * (n * (n - 1)) = (Lb - 1) * (n * (n - 1)) + n * (n - 1) := by
        have : (Lb - 1 + 1) * (n * (n - 1)) = (Lb - 1) * (n * (n - 1)) + n * (n - 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have h3 : Lb - 1 + 1 = Lb := by omega
        rw [h3] at this; exact this
      have h3 : Lb * ((5 * n * n - n - 2) * p) = (5 * n * n - n - 2) * (Lb * p) := Nat.mul_left_comm Lb _ p
      have hle : Lb * (n * (n - 1)) ≤ Lb * ((5 * n * n - n - 2) * p) := Nat.mul_le_mul_left Lb hnn
      rw [h3] at hle ⊢; omega
    have hlift_match : ∀ eL eR, eL < Lb → eR < Lb →
        (∀ d < eL, colDn n (Lb - 1 - d) (seqDn n hn (i - 1)) =
                   colDn n (Lb - 1 - d) (seqDn n hn (i - 1 + p))) →
        (∀ d < eR, colDn n d (seqDn n hn (i + r)) =
                   colDn n d (seqDn n hn (i + r + p))) →
        ∀ d < Lb * r + (eL + eR),
          seqDn n hn (Lb * i - eL + d) = seqDn n hn (Lb * i - eL + Lb * p + d) := by
      intro eL eR heL heR hL hR d hd
      have hLi : Lb ≤ Lb * i := Nat.le_mul_of_pos_right Lb hi_pos
      by_cases h1 : d < eL
      · -- Left extension inside block `i - 1` vs `i - 1 + p`
        have hrew1 : Lb * i - eL + d = Lb * (i - 1) + (Lb - 1 - (eL - 1 - d)) := by
          have : Lb * (i - 1) + Lb = Lb * i := by
            have := Nat.mul_add Lb (i - 1) 1; rw [Nat.mul_one, Nat.sub_add_cancel hi_pos] at this; exact this.symm
          omega
        have hrew2 : Lb * i - eL + Lb * p + d = Lb * (i - 1 + p) + (Lb - 1 - (eL - 1 - d)) := by
          have : Lb * (i - 1 + p) + Lb = Lb * i + Lb * p := by
            rw [Nat.mul_add]
            have := Nat.mul_add Lb (i - 1) 1; rw [Nat.mul_one, Nat.sub_add_cancel hi_pos] at this; omega
          omega
        rw [hrew1, hrew2, seqDn_step n hn _ _ (by omega), seqDn_step n hn _ _ (by omega)]
        exact hL (eL - 1 - d) (by omega)
      · by_cases h2 : d < eL + Lb * r
        · -- Core matching blocks `[i, i + r)` vs `[i + p, i + p + r)`
          let u := d - eL
          have hu : u < Lb * r := by omega
          let qb := u / Lb; let rb := u % Lb
          have hqb : qb < r := Nat.div_lt_of_lt_mul hu
          have hrb : rb < Lb := Nat.mod_lt u (by omega)
          have hu_eq : u = Lb * qb + rb := (Nat.div_add_mod u Lb).symm
          have hrew1 : Lb * i - eL + d = Lb * (i + qb) + rb := by
            rw [Nat.mul_add]; omega
          have hrew2 : Lb * i - eL + Lb * p + d = Lb * (i + p + qb) + rb := by
            rw [Nat.mul_add, Nat.mul_add]; omega
          rw [hrew1, hrew2, seqDn_step n hn _ _ hrb, seqDn_step n hn _ _ hrb, hmatch qb hqb]
        · -- Right extension inside block `i + r` vs `i + r + p`
          let u := d - eL - Lb * r
          have hu : u < eR := by omega
          have hrew1 : Lb * i - eL + d = Lb * (i + r) + u := by rw [Nat.mul_add]; omega
          have hrew2 : Lb * i - eL + Lb * p + d = Lb * (i + r + p) + u := by
            rw [Nat.mul_add, Nat.mul_add]; omega
          rw [hrew1, hrew2, seqDn_step n hn _ _ (by omega), seqDn_step n hn _ _ (by omega)]
          exact hR u hu
    -- Split on `m % 2 = 0` vs `m % 2 = 1`!
    by_cases hmev : m % 2 = 0
    · -- `m` even → `m + 1` odd: `eL = n`, `eR = n * (n - 2)`, `eL + eR = n * (n - 1)`!
      rw [ite_true_of hmev] at hbdy
      obtain ⟨hL1, hL2, hR1, hR2⟩ := hbdy
      have ⟨hLm, hLv1, hLv2⟩ := hL_even _ hL2
      have ⟨hRm, hRv1, hRv2⟩ := hR_even _ hR2
      have hesum : n + n * (n - 2) = n * (n - 1) := by
        have : n * 1 + n * (n - 2) = n * (1 + (n - 2)) := (Nat.mul_add n 1 (n - 2)).symm
        rw [Nat.mul_one] at this; rw [this]; congr 1; omega
      have hn_lt : n < Lb := by omega
      have hn2_lt : n * (n - 2) < Lb := by have h1 : n * (n - 2) ≤ n * n := Nat.mul_le_mul_left n (by omega); omega
      have hLi : Lb ≤ Lb * i := Nat.le_mul_of_pos_right Lb hi_pos
      refine ⟨Lb * i - n, Lb * r + n * (n - 1), by omega, ?_, ?_, ?_⟩
      · rw [hpow]
        have hstep := hlift_match n (n * (n - 2)) hn_lt hn2_lt
          (by rw [hL1]; exact hLm) (by rw [hR1]; exact hRm)
        rwa [hesum] at hstep
      · rw [hpow]; exact hlift_arith
      · have hodd' : ¬ ((m + 1) % 2 = 0) := by omega
        rw [ite_false_of hodd', hpow]
        have hLb_i : Lb * (i - 1) + Lb = Lb * i := by
          have := Nat.mul_add Lb (i - 1) 1; rw [Nat.mul_one, Nat.sub_add_cancel hi_pos] at this; exact this.symm
        have hrewL1 : Lb * i - n - 1 = Lb * (i - 1) + (Lb - 1 - n) := by omega
        have hrewL2 : Lb * i - n - 1 + Lb * p = Lb * (i - 1 + p) + (Lb - 1 - n) := by
          rw [Nat.mul_add]; omega
        have hrewR1 : Lb * i - n + (Lb * r + n * (n - 1)) = Lb * (i + r) + n * (n - 2) := by
          rw [Nat.mul_add]; omega
        have hrewR2 : Lb * i - n + (Lb * r + n * (n - 1)) + Lb * p = Lb * (i + r + p) + n * (n - 2) := by
          rw [Nat.mul_add, Nat.mul_add]; omega
        rw [hrewL2, hrewL1, hrewR2, hrewR1,
            seqDn_step n hn _ _ (by omega), seqDn_step n hn _ _ (by omega),
            seqDn_step n hn _ _ hn2_lt, seqDn_step n hn _ _ hn2_lt,
            hL1, hR1]
        exact ⟨hLv1, hLv2, hRv1, hRv2⟩
    · -- `m` odd → `m + 1` even: `eL = n * (n - 3)`, `eR = 2 * n`, `eL + eR = n * (n - 1)`!
      rw [ite_false_of hmev] at hbdy
      obtain ⟨hL1, hL2, hR1, hR2⟩ := hbdy
      have ⟨hLm, hLv1, hLv2⟩ := hL_odd
      have ⟨hRm, hRv1, hRv2⟩ := hR_odd
      have hesum : n * (n - 3) + 2 * n = n * (n - 1) := by
        have : n * (n - 3) + n * 2 = n * (n - 3 + 2) := (Nat.mul_add n (n - 3) 2).symm
        rw [Nat.mul_comm 2 n, this]; congr 1; omega
      have hn3_lt : n * (n - 3) < Lb := by have h1 : n * (n - 3) ≤ n * n := Nat.mul_le_mul_left n (by omega); omega
      have h2n_lt : 2 * n < Lb := by omega
      have hLi : Lb ≤ Lb * i := Nat.le_mul_of_pos_right Lb hi_pos
      refine ⟨Lb * i - n * (n - 3), Lb * r + n * (n - 1), by omega, ?_, ?_, ?_⟩
      · rw [hpow]
        have hstep := hlift_match (n * (n - 3)) (2 * n) hn3_lt h2n_lt
          (by rw [hL1, hL2]; exact hLm) (by rw [hR1, hR2]; exact hRm)
        rwa [hesum] at hstep
      · rw [hpow]; exact hlift_arith
      · have hev' : (m + 1) % 2 = 0 := by omega
        rw [ite_true_of hev', hpow]
        have hLb_i : Lb * (i - 1) + Lb = Lb * i := by
          have := Nat.mul_add Lb (i - 1) 1; rw [Nat.mul_one, Nat.sub_add_cancel hi_pos] at this; exact this.symm
        have hrewL1 : Lb * i - n * (n - 3) - 1 = Lb * (i - 1) + (Lb - 1 - n * (n - 3)) := by omega
        have hrewL2 : Lb * i - n * (n - 3) - 1 + Lb * p = Lb * (i - 1 + p) + (Lb - 1 - n * (n - 3)) := by
          rw [Nat.mul_add]; omega
        have hrewR1 : Lb * i - n * (n - 3) + (Lb * r + n * (n - 1)) = Lb * (i + r) + 2 * n := by
          rw [Nat.mul_add]; omega
        have hrewR2 : Lb * i - n * (n - 3) + (Lb * r + n * (n - 1)) + Lb * p = Lb * (i + r + p) + 2 * n := by
          rw [Nat.mul_add, Nat.mul_add]; omega
        rw [hrewL2, hrewL1, hrewR2, hrewR1,
            seqDn_step n hn _ _ (by omega), seqDn_step n hn _ _ (by omega),
            seqDn_step n hn _ _ h2n_lt, seqDn_step n hn _ _ h2n_lt,
            hL1, hL2, hR1, hR2]
        exact ⟨hLv1, Or.inr hLv2, hRv1, Or.inr hRv2⟩

/-- **Universal Critical Exponent Lower Bound (`ce(x_n) ≥ (5n² - n - 2) / (2n² - 1)` for ALL `n ≥ 4`)**:
    For every `n ≥ 4` and every rational `a / b < (5n² - n - 2) / (2n² - 1)`, there is a repetition in `x_n`
    with exponent strictly exceeding `a / b`. -/
theorem seqDn_ce_ge_formula (n : Nat) (hn4 : n ≥ 4) (a b : Nat) (hb : b > 0)
    (hlt : (2 * n * n - 1) * a < (5 * n * n - n - 2) * b) :
    ∃ i p r, p > 0 ∧
      (∀ d < r, seqDn n (by omega) (i + d) = seqDn n (by omega) (i + p + d)) ∧
      a * p < b * (p + r) := by
  -- Choose `m` so that `(2*n*n)^m > b * n * (n - 1)`!
  have _ := hb
  let Lb := 2 * n * n
  have hLb : Lb ≥ 32 := two_nn_ge4 n hn4
  have hex_m : ∀ N, ∃ m, N < Lb ^ m := by
    intro N
    induction N with
    | zero => exact ⟨1, by simp; omega⟩
    | succ N ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨m + 1, ?_⟩
      rw [Nat.pow_succ]
      have h1 : Lb ^ m * 2 ≤ Lb ^ m * Lb := Nat.mul_le_mul_left _ (by omega)
      have h2 : 1 ≤ Lb ^ m := Nat.one_le_pow _ _ (by omega)
      omega
  obtain ⟨m, hm⟩ := hex_m (b * n * (n - 1))
  obtain ⟨i, r, hmatch, hform⟩ := seqDn_ce_lower_family n hn4 m
  let p := Lb ^ m
  have hp : p > 0 := Nat.pow_pos (by omega)
  refine ⟨i, p, r, hp, hmatch, ?_⟩
  have h1 : (Lb - 1) * (b * (p + r)) = b * ((Lb - 1) * (p + r)) := Nat.mul_left_comm (Lb - 1) b (p + r)
  have h2 : (Lb - 1) * (a * p) = ((Lb - 1) * a) * p := (Nat.mul_assoc (Lb - 1) a p).symm
  have h3 : (5 * n * n - n - 2) * b * p = b * ((5 * n * n - n - 2) * p) := by rw [Nat.mul_comm (5 * n * n - n - 2) b, Nat.mul_assoc]
  have h4 : (Lb - 1) * a + 1 ≤ (5 * n * n - n - 2) * b := by change (Lb - 1) * a < _ at hlt; omega
  have h5 : ((Lb - 1) * a + 1) * p ≤ (5 * n * n - n - 2) * b * p := Nat.mul_le_mul_right p h4
  have h6 : ((Lb - 1) * a + 1) * p = ((Lb - 1) * a) * p + p := by rw [Nat.add_mul, Nat.one_mul]
  have hle_sub : b * (n * (n - 1)) ≤ b * ((5 * n * n - n - 2) * p) := by
    have : n * (n - 1) ≤ (5 * n * n - n - 2) * p := by
      have h1' : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
      have h2' := nn_ge4 n hn4
      have hmid : n * n ≤ 5 * n * n - n - 2 := by
        have h5' : 5 * n * n = n * n + n * n + n * n + n * n + n * n := by
          rw [show 5 * n = n + n + n + n + n by omega, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
        omega
      have h3' : 5 * n * n - n - 2 ≤ (5 * n * n - n - 2) * p := Nat.le_mul_of_pos_right _ hp
      exact Nat.le_trans h1' (Nat.le_trans hmid h3')
    exact Nat.mul_le_mul_left b this
  have hbn : b * (n * (n - 1)) = b * n * (n - 1) := (Nat.mul_assoc b n (n - 1)).symm
  have hform' : (Lb - 1) * (p + r) = (5 * n * n - n - 2) * p - n * (n - 1) := hform
  have hmul_strict : (Lb - 1) * (a * p) < (Lb - 1) * (b * (p + r)) := by
    rw [h1, hform', Nat.mul_sub_left_distrib, h2]
    rw [h3] at h5
    have hpm : b * (n * (n - 1)) < p := by rw [hbn]; exact hm
    omega
  -- Cancel positive factor `Lb - 1 > 0`!
  apply Classical.byContradiction; intro hnot
  have hge : b * (p + r) ≤ a * p := by omega
  have := Nat.mul_le_mul_left (Lb - 1) hge
  omega

/-! ### Part 5: Exact Critical Exponents `ce(x_4) = 74/31` and `ce(x_5) = 118/49` -/

/-- Generic boundary-potential configuration for proving the exact upper bound
    `ceDen * (p + r) < ceNum * p` on `seqDn n hn` (for `n ≥ 4`, using the universal
    symbolic synchronization theorem `seqDn_sync_le`!). -/
structure DnCECfg where
  n : Nat
  hn4 : n ≥ 4
  ceNum : Nat
  ceDen : Nat
  denom : Nat
  pcut : Nat
  maxNoFull : Nat
  lPot : Nat → Nat → Nat
  rPot : Nat → Nat → Nat

namespace DnCECfg

def Lb (cfg : DnCECfg) : Nat := 2 * cfg.n * cfg.n
def sL (cfg : DnCECfg) : Nat := cfg.n * cfg.n - cfg.n + 1

def lcsDnAux (n a b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let idx := 2 * n * n - 1 - acc
    if colDn n idx a == colDn n idx b then lcsDnAux n a b k (acc + 1) else acc

def lcsDn (n a b : Nat) : Nat := lcsDnAux n a b (2 * n * n) 0

def lcpDnAux (n a b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    if colDn n acc a == colDn n acc b then lcpDnAux n a b k (acc + 1) else acc

def lcpDn (n a b : Nat) : Nat := lcpDnAux n a b (2 * n * n) 0

theorem lcsDnAux_spec (n a b k acc : Nat) (hbound : acc + k ≤ 2 * n * n)
    (hpre : ∀ d < acc, colDn n (2 * n * n - 1 - d) a = colDn n (2 * n * n - 1 - d) b) :
    let res := lcsDnAux n a b k acc
    acc ≤ res ∧ res ≤ acc + k ∧
    (∀ d < res, colDn n (2 * n * n - 1 - d) a = colDn n (2 * n * n - 1 - d) b) ∧
    (res < acc + k → colDn n (2 * n * n - 1 - res) a ≠ colDn n (2 * n * n - 1 - res) b) := by
  induction k generalizing acc with
  | zero =>
    simp only [lcsDnAux, Nat.add_zero]
    exact ⟨Nat.le_refl _, Nat.le_refl _, hpre, fun h => absurd h (Nat.lt_irrefl _)⟩
  | succ k ih =>
    simp only [lcsDnAux]
    by_cases heq : colDn n (2 * n * n - 1 - acc) a = colDn n (2 * n * n - 1 - acc) b
    · have hbeq : (colDn n (2 * n * n - 1 - acc) a == colDn n (2 * n * n - 1 - acc) b) = true :=
        beq_iff_eq.mpr heq
      rw [hbeq]; simp only [↓reduceIte]
      have hpre' : ∀ d < acc + 1, colDn n (2 * n * n - 1 - d) a = colDn n (2 * n * n - 1 - d) b := by
        intro d hd
        by_cases hlt : d < acc
        · exact hpre d hlt
        · have : d = acc := by omega
          subst this; exact heq
      have ⟨h1, h2, h3, h4⟩ := ih (acc + 1) (by omega) hpre'
      exact ⟨by omega, by omega, h3, fun hlt => h4 (by omega)⟩
    · have hbeq : (colDn n (2 * n * n - 1 - acc) a == colDn n (2 * n * n - 1 - acc) b) = false :=
        beq_false_of_ne heq
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.le_refl _, by omega, hpre, fun _ => heq⟩

theorem lcpDnAux_spec (n a b k acc : Nat) (hbound : acc + k ≤ 2 * n * n)
    (hpre : ∀ d < acc, colDn n d a = colDn n d b) :
    let res := lcpDnAux n a b k acc
    acc ≤ res ∧ res ≤ acc + k ∧
    (∀ d < res, colDn n d a = colDn n d b) ∧
    (res < acc + k → colDn n res a ≠ colDn n res b) := by
  induction k generalizing acc with
  | zero =>
    simp only [lcpDnAux, Nat.add_zero]
    exact ⟨Nat.le_refl _, Nat.le_refl _, hpre, fun h => absurd h (Nat.lt_irrefl _)⟩
  | succ k ih =>
    simp only [lcpDnAux]
    by_cases heq : colDn n acc a = colDn n acc b
    · have hbeq : (colDn n acc a == colDn n acc b) = true := beq_iff_eq.mpr heq
      rw [hbeq]; simp only [↓reduceIte]
      have hpre' : ∀ d < acc + 1, colDn n d a = colDn n d b := by
        intro d hd
        by_cases hlt : d < acc
        · exact hpre d hlt
        · have : d = acc := by omega
          subst this; exact heq
      have ⟨h1, h2, h3, h4⟩ := ih (acc + 1) (by omega) hpre'
      exact ⟨by omega, by omega, h3, fun hlt => h4 (by omega)⟩
    · have hbeq : (colDn n acc a == colDn n acc b) = false := beq_false_of_ne heq
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.le_refl _, by omega, hpre, fun _ => heq⟩

theorem lcsDn_eq_of_mismatch (n a b e : Nat) (he : e < 2 * n * n)
    (hm : ∀ d < e, colDn n (2 * n * n - 1 - d) a = colDn n (2 * n * n - 1 - d) b)
    (hne : colDn n (2 * n * n - 1 - e) a ≠ colDn n (2 * n * n - 1 - e) b) :
    lcsDn n a b = e := by
  have ⟨_, hle, hmatch, hmis⟩ := lcsDnAux_spec n a b (2 * n * n) 0 (by omega) (fun d hd => by omega)
  unfold lcsDn
  apply Classical.byContradiction; intro hneq
  by_cases hlt : lcsDnAux n a b (2 * n * n) 0 < e
  · exact hmis (by omega) (hm _ hlt)
  · exact hne (hmatch e (by omega))

theorem lcpDn_eq_of_mismatch (n a b e : Nat) (he : e < 2 * n * n)
    (hm : ∀ d < e, colDn n d a = colDn n d b)
    (hne : colDn n e a ≠ colDn n e b) :
    lcpDn n a b = e := by
  have ⟨_, hle, hmatch, hmis⟩ := lcpDnAux_spec n a b (2 * n * n) 0 (by omega) (fun d hd => by omega)
  unfold lcpDn
  apply Classical.byContradiction; intro hneq
  by_cases hlt : lcpDnAux n a b (2 * n * n) 0 < e
  · exact hmis (by omega) (hm _ hlt)
  · exact hne (hmatch e (by omega))

/-- Check 1: Boundary potential contraction & positivity of `rPot` on all distinct pairs `a ≠ b < n`. -/
def checkPots (cfg : DnCECfg) : Bool :=
  forAllNat cfg.n fun a =>
    forAllNat cfg.n fun b =>
      if a == b then true
      else
        let ls := lcsDn cfg.n a b
        let lp := lcpDn cfg.n a b
        let aL := colDn cfg.n (cfg.Lb - 1 - ls) a
        let bL := colDn cfg.n (cfg.Lb - 1 - ls) b
        let aR := colDn cfg.n lp a
        let bR := colDn cfg.n lp b
        (cfg.rPot a b > 0) &&
        (cfg.denom * ls + cfg.lPot aL bL ≤ cfg.Lb * cfg.lPot a b) &&
        (cfg.denom * lp + cfg.rPot aR bR ≤ cfg.Lb * cfg.rPot a b)

/-- Helper: match length inside two consecutive blocks `H_a ++ H_b`, bounded by `limit`. -/
def matchLen2 (n a b i p : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let Lb := 2 * n * n
    let get := fun idx => if idx < Lb then colDn n idx a else colDn n (idx - Lb) b
    if get (i + acc) == get (i + acc + p) then matchLen2 n a b i p k (acc + 1) else acc

theorem matchLen2_eq_of_mismatch (n a b i p limit r : Nat) (hr : r < limit)
    (hm : ∀ d < r, (if i + d < 2 * n * n then colDn n (i + d) a else colDn n (i + d - 2 * n * n) b) =
                   (if i + d + p < 2 * n * n then colDn n (i + d + p) a else colDn n (i + d + p - 2 * n * n) b))
    (hne : (if i + r < 2 * n * n then colDn n (i + r) a else colDn n (i + r - 2 * n * n) b) ≠
           (if i + r + p < 2 * n * n then colDn n (i + r + p) a else colDn n (i + r + p - 2 * n * n) b)) :
    matchLen2 n a b i p limit 0 = r := by
  suffices ∀ k acc, acc ≤ r → r < acc + k →
      (∀ d < acc, (if i + d < 2 * n * n then colDn n (i + d) a else colDn n (i + d - 2 * n * n) b) =
                  (if i + d + p < 2 * n * n then colDn n (i + d + p) a else colDn n (i + d + p - 2 * n * n) b)) →
      matchLen2 n a b i p k acc = r from
    this limit 0 (Nat.zero_le r) (by omega) (fun d hd => by omega)
  intro k
  induction k with
  | zero => intro acc h1 h2 _; omega
  | succ k ih =>
    intro acc hle hlt hpre
    simp only [matchLen2]
    by_cases hacc : acc = r
    · subst hacc
      have hbf : ((if i + acc < 2 * n * n then colDn n (i + acc) a else colDn n (i + acc - 2 * n * n) b) ==
                  (if i + acc + p < 2 * n * n then colDn n (i + acc + p) a else colDn n (i + acc + p - 2 * n * n) b)) = false :=
        beq_false_of_ne hne
      rw [hbf]; rfl
    · have hbt : ((if i + acc < 2 * n * n then colDn n (i + acc) a else colDn n (i + acc - 2 * n * n) b) ==
                  (if i + acc + p < 2 * n * n then colDn n (i + acc + p) a else colDn n (i + acc + p - 2 * n * n) b)) = true :=
        beq_iff_eq.mpr (hm acc (by omega))
      rw [hbt]; simp only [↓reduceIte]
      exact ih (acc + 1) (by omega) (by omega) (fun d hd => hm d (by omega))

/-- Check 2: Base cases for small periods `1 ≤ p < pcut` (both with left boundary and prefix `i = 0`). -/
def checkSmallP (cfg : DnCECfg) : Bool :=
  let Lb := cfg.Lb
  let sL := cfg.sL
  let interior :=
    forAllNat (cfg.pcut - 1) fun pm1 =>
      let p := pm1 + 1
      forAllNat cfg.n fun a =>
        forAllNat cfg.n fun b =>
          let get := fun idx => if idx < Lb then colDn cfg.n idx a else colDn cfg.n (idx - Lb) b
          forAllNat Lb fun j =>
            let cL1 := get j
            let cL2 := get (j + p)
            if cL1 == cL2 then true
            else
              let r := matchLen2 cfg.n a b (j + 1) p sL 0
              if r == 0 then true
              else
                let cR1 := get (j + 1 + r)
                let cR2 := get (j + 1 + r + p)
                cfg.ceDen * (cfg.denom * (p + r) + cfg.lPot cL1 cL2 + cfg.rPot cR1 cR2) ≤
                  cfg.ceNum * cfg.denom * p
  let pref :=
    forAllNat (cfg.pcut - 1) fun pm1 =>
      let p := pm1 + 1
      let r := matchLen2 cfg.n 0 1 0 p sL 0
      if r == 0 then true
      else
        let cR1 := colDn cfg.n r 0
        let cR2 := colDn cfg.n (r + p) 0
        cfg.ceDen * (cfg.denom * (p + r) + cfg.rPot cR1 cR2) ≤ cfg.ceNum * cfg.denom * p
  interior && pref

/-- Check 3: Base case `p = Lb` with NO full aligned block inside `[i, i + r)`:
    either a mismatch occurs at some `d ≤ maxNoFull`, OR every position `d < lim - i` matches
    (meaning `[i, i + r)` reaches `lim`, i.e., contains a full aligned block). -/
def checkNoFull (cfg : DnCECfg) : Bool :=
  let Lb := cfg.Lb
  forAllNat cfg.n fun a =>
    forAllNat cfg.n fun b =>
      forAllNat cfg.n fun c =>
        let get := fun idx =>
          if idx < Lb then colDn cfg.n idx a
          else if idx < 2 * Lb then colDn cfg.n (idx - Lb) b
          else colDn cfg.n (idx - 2 * Lb) c
        forAllNat Lb fun i =>
          let lim := if i == 0 then Lb else 2 * Lb
          if i + cfg.maxNoFull + 1 < lim then
            (existsNat (cfg.maxNoFull + 1) fun d => get (i + d) != get (i + Lb + d)) ||
            (forAllNat (lim - i) fun d => get (i + d) == get (i + Lb + d))
          else true

def checkMaxBounds (cfg : DnCECfg) (maxL maxR : Nat) : Bool :=
  forAllNat cfg.n fun a =>
    forAllNat cfg.n fun b =>
      (cfg.lPot a b ≤ maxL) && (cfg.rPot a b ≤ maxR)

/-- **Master Critical Exponent Upper Bound Theorem for `DnCECfg`**:
    If the finite kernel checks `checkPots`, `checkSmallP`, `checkNoFull`, and the 4 arithmetic bounds pass,
    then EVERY repetition `(i, p, r)` (`p > 0`) in `seqDn cfg.n` satisfies `ceDen * (p + r) < ceNum * p`! -/
theorem ce_upper (cfg : DnCECfg) (maxL maxR : Nat)
    (hPots : cfg.checkPots = true)
    (hSmall : cfg.checkSmallP = true)
    (hNoFull : cfg.checkNoFull = true)
    (hMax : cfg.checkMaxBounds maxL maxR = true)
    (hDenPos : cfg.ceDen > 0)
    (hDPos : cfg.denom > 0)
    (hPcutPos : cfg.pcut ≥ 1)
    (hFit : cfg.pcut + cfg.sL ≤ cfg.Lb)
    (hNumGt : cfg.ceDen < cfg.ceNum)
    (hLargeP : cfg.ceDen * (cfg.denom * (cfg.pcut + cfg.sL - 1) + (maxL + maxR)) ≤
               cfg.ceNum * cfg.denom * cfg.pcut)
    (hNoFullB : cfg.ceDen * (cfg.denom * (cfg.Lb + cfg.maxNoFull) + (maxL + maxR)) ≤
                cfg.ceNum * cfg.denom * cfg.Lb)
    (hBigQ : cfg.ceDen * (cfg.denom * (2 * cfg.Lb + 2 * cfg.Lb - 2) + (maxL + maxR)) ≤
             cfg.ceNum * cfg.denom * (2 * cfg.Lb)) :
    ∀ i p r, p > 0 →
      (∀ d < r, seqDn cfg.n (by have := cfg.hn4; omega) (i + d) =
                seqDn cfg.n (by have := cfg.hn4; omega) (i + p + d)) →
      cfg.ceDen * (p + r) < cfg.ceNum * p := by
  have _ := hDPos
  have hn : cfg.n ≥ 3 := by have := cfg.hn4; omega
  let Lb := cfg.Lb
  let sL := cfg.sL
  have hLb_eq : Lb = 2 * cfg.n * cfg.n := rfl
  have hLb_pos : Lb ≥ 32 := two_nn_ge4 cfg.n cfg.hn4
  have hLb_gt0 : 0 < Lb := by omega
  have hseq_step : ∀ q u, u < Lb → seqDn cfg.n hn (Lb * q + u) = colDn cfg.n u (seqDn cfg.n hn q) :=
    fun q u hu => seqDn_step cfg.n hn q u hu
  have hcol_inj : ∀ a b, a < cfg.n → b < cfg.n → (∀ u < Lb, colDn cfg.n u a = colDn cfg.n u b) → a = b :=
    fun a b ha hb h => colDn_injective cfg.n hn a b ha hb h
  have hsync_le : ∀ i1 i2, (∀ d < sL, seqDn cfg.n hn (i1 + d) = seqDn cfg.n hn (i2 + d)) → i1 % Lb = i2 % Lb :=
    fun i1 i2 h => seqDn_sync_le cfg.n cfg.hn4 i1 i2 h
  have hlcs_eq : ∀ a b e, e < Lb →
      (∀ d < e, colDn cfg.n (Lb - 1 - d) a = colDn cfg.n (Lb - 1 - d) b) →
      colDn cfg.n (Lb - 1 - e) a ≠ colDn cfg.n (Lb - 1 - e) b → lcsDn cfg.n a b = e :=
    fun a b e he hm hne => lcsDn_eq_of_mismatch cfg.n a b e he hm hne
  have hlcp_eq : ∀ a b e, e < Lb →
      (∀ d < e, colDn cfg.n d a = colDn cfg.n d b) →
      colDn cfg.n e a ≠ colDn cfg.n e b → lcpDn cfg.n a b = e :=
    fun a b e he hm hne => lcpDn_eq_of_mismatch cfg.n a b e he hm hne
  have hml2_eq : ∀ a b i p limit r, r < limit →
      (∀ d < r, (if i + d < Lb then colDn cfg.n (i + d) a else colDn cfg.n (i + d - Lb) b) =
                (if i + d + p < Lb then colDn cfg.n (i + d + p) a else colDn cfg.n (i + d + p - Lb) b)) →
      (if i + r < Lb then colDn cfg.n (i + r) a else colDn cfg.n (i + r - Lb) b) ≠
      (if i + r + p < Lb then colDn cfg.n (i + r + p) a else colDn cfg.n (i + r + p - Lb) b) →
      matchLen2 cfg.n a b i p limit 0 = r :=
    fun a b i p limit r hr hm hne => matchLen2_eq_of_mismatch cfg.n a b i p limit r hr hm hne
  -- Extract potential lemmas from `hPots` and `hMax`
  have hrPot_pos : ∀ a b, a < cfg.n → b < cfg.n → a ≠ b → cfg.rPot a b > 0 := by
    intro a b ha hb hne
    have hs := forAllNat_spec (forAllNat_spec hPots a ha) b hb
    dsimp only at hs; rw [beq_false_of_ne hne] at hs; simp [Bool.and_eq_true] at hs
    exact hs.1.1
  have hlPot_step : ∀ a b, a < cfg.n → b < cfg.n → a ≠ b →
      let ls := lcsDn cfg.n a b
      cfg.denom * ls + cfg.lPot (colDn cfg.n (Lb - 1 - ls) a) (colDn cfg.n (Lb - 1 - ls) b) ≤
        Lb * cfg.lPot a b := by
    intro a b ha hb hne
    have hs := forAllNat_spec (forAllNat_spec hPots a ha) b hb
    dsimp only at hs; rw [beq_false_of_ne hne] at hs; simp [Bool.and_eq_true] at hs
    exact hs.1.2
  have hrPot_step : ∀ a b, a < cfg.n → b < cfg.n → a ≠ b →
      let lp := lcpDn cfg.n a b
      cfg.denom * lp + cfg.rPot (colDn cfg.n lp a) (colDn cfg.n lp b) ≤
        Lb * cfg.rPot a b := by
    intro a b ha hb hne
    have hs := forAllNat_spec (forAllNat_spec hPots a ha) b hb
    dsimp only at hs; rw [beq_false_of_ne hne] at hs; simp [Bool.and_eq_true] at hs
    exact hs.2
  have hlPot_le : ∀ a b, a < cfg.n → b < cfg.n → cfg.lPot a b ≤ maxL := by
    intro a b ha hb
    have hs := forAllNat_spec (forAllNat_spec hMax a ha) b hb
    simp [Bool.and_eq_true] at hs; exact hs.1
  have hrPot_le : ∀ a b, a < cfg.n → b < cfg.n → cfg.rPot a b ≤ maxR := by
    intro a b ha hb
    have hs := forAllNat_spec (forAllNat_spec hMax a ha) b hb
    simp [Bool.and_eq_true] at hs; exact hs.2
  -- Define left/right potentials for any maximal repetition `(i, p, r)`
  let potL (i p : Nat) : Nat :=
    if i = 0 then 0 else cfg.lPot (seqDn cfg.n hn (i - 1)) (seqDn cfg.n hn (i - 1 + p))
  let potR (i p r : Nat) : Nat :=
    cfg.rPot (seqDn cfg.n hn (i + r)) (seqDn cfg.n hn (i + r + p))
  -- Core inductive bound on maximal repetitions `(i, p, r)` (with `r ≥ 1`):
  have hmain : ∀ p, p > 0 → ∀ i r, r ≥ 1 →
      (∀ d < r, seqDn cfg.n hn (i + d) = seqDn cfg.n hn (i + p + d)) →
      (i = 0 ∨ seqDn cfg.n hn (i - 1) ≠ seqDn cfg.n hn (i - 1 + p)) →
      seqDn cfg.n hn (i + r) ≠ seqDn cfg.n hn (i + r + p) →
      cfg.ceDen * (cfg.denom * (p + r) + potL i p + potR i p r) ≤ cfg.ceNum * cfg.denom * p := by
    intro p0
    induction p0 using Nat.strongRecOn with
    | ind p ih =>
      intro hp i r hr_pos hmatch hLmax hRmax
      have hpotL_le : potL i p ≤ maxL := by
        dsimp only [potL]; split
        · exact Nat.zero_le _
        · exact hlPot_le _ _ (seqDn_lt _ _ _) (seqDn_lt _ _ _)
      have hpotR_le : potR i p r ≤ maxR := hrPot_le _ _ (seqDn_lt _ _ _) (seqDn_lt _ _ _)
      -- Case 1: `¬ (Lb ∣ p)`! Then by `seqDn_sync_le`, `r < sL`!
      by_cases hdvd : Lb ∣ p
      · -- Case 2: `Lb ∣ p`. Write `p = Lb * p'` with `p' > 0`!
        obtain ⟨p', hp'⟩ := hdvd
        have hp'_pos : p' > 0 := by cases p' with | zero => simp at hp'; omega | succ _ => omega
        have hp'_lt : p' < p := by rw [hp']; have h1 : 1 * p' < Lb * p' := Nat.mul_lt_mul_of_pos_right (by omega) hp'_pos; omega
        -- Check whether `[i, i + r)` contains a full aligned `Lb`-block `[Lb * b, Lb * (b + 1))`!
        let i' := (i + Lb - 1) / Lb
        let end' := (i + r) / Lb
        by_cases hfull : i' < end'
        · -- Case 2a: `[i, i + r)` CONTAINS a full aligned block! Lift from `(i', p', r' = end' - i')`!
          let r' := end' - i'
          have hr'_pos : r' ≥ 1 := by omega
          have hi_le : i ≤ Lb * i' := by
            have hdm : Lb * i' + (i + Lb - 1) % Lb = i + Lb - 1 := Nat.div_add_mod (i + Lb - 1) Lb
            have hmod : (i + Lb - 1) % Lb < Lb := Nat.mod_lt _ hLb_gt0
            omega
          have hi_gt : i' > 0 → Lb * (i' - 1) < i := by
            intro hi'_pos
            have hdm : Lb * i' + (i + Lb - 1) % Lb = i + Lb - 1 := Nat.div_add_mod (i + Lb - 1) Lb
            have hmul : Lb * (i' - 1) + Lb = Lb * i' := by
              have := Nat.mul_add Lb (i' - 1) 1; rw [Nat.mul_one, Nat.sub_add_cancel hi'_pos] at this; exact this.symm
            omega
          have hi_le_end : i ≤ Lb * end' := by
            have := Nat.mul_le_mul_left Lb (show i' ≤ end' by omega); omega
          have hend_le : Lb * end' ≤ i + r := Nat.mul_div_le (i + r) Lb
          have hend_gt : i + r < Lb * (end' + 1) := by
            have hdm : Lb * end' + (i + r) % Lb = i + r := Nat.div_add_mod (i + r) Lb
            have hmod : (i + r) % Lb < Lb := Nat.mod_lt _ hLb_gt0
            rw [Nat.mul_add, Nat.mul_one]; omega
          -- Every block `b ∈ [i', end')` matches `b + p'` by `colDn_injective`!
          have hmatch' : ∀ d < r', seqDn cfg.n hn (i' + d) = seqDn cfg.n hn (i' + p' + d) := by
            intro d hd
            apply hcol_inj _ _ (seqDn_lt _ _ _) (seqDn_lt _ _ _)
            intro u hu
            rw [← hseq_step (i' + d) u hu, ← hseq_step (i' + p' + d) u hu]
            have hbound : Lb * (i' + d) + u < i + r := by
              have h1 : Lb * (i' + d) + Lb = Lb * (i' + d + 1) := by rw [Nat.mul_add Lb (i' + d) 1, Nat.mul_one]
              have h2 : Lb * (i' + d + 1) ≤ Lb * end' := Nat.mul_le_mul_left Lb (by omega)
              omega
            have hlo : i ≤ Lb * (i' + d) + u := by
              have : Lb * i' ≤ Lb * (i' + d) := Nat.mul_le_mul_left Lb (by omega)
              omega
            have hrew1 : Lb * (i' + d) + u = i + (Lb * (i' + d) + u - i) := by omega
            have hrew2 : Lb * (i' + p' + d) + u = i + p + (Lb * (i' + d) + u - i) := by
              rw [hp', Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
            rw [hrew1, hrew2]; exact hmatch (Lb * (i' + d) + u - i) (by omega)
          -- Right maximality at `end'` and right overshoot `eR = i + r - Lb * end' = lcpDn`!
          let eR := i + r - Lb * end'
          have heR_lt : eR < Lb := by rw [Nat.mul_add, Nat.mul_one] at hend_gt; omega
          have hRmax' : seqDn cfg.n hn (i' + r') ≠ seqDn cfg.n hn (i' + r' + p') := by
            intro heq
            apply hRmax
            have hrew1 : i + r = Lb * (i' + r') + eR := by
              have : i' + r' = end' := by omega
              rw [this]; omega
            have hrew2 : i + r + p = Lb * (i' + r' + p') + eR := by
              have : i' + r' = end' := by omega
              rw [hp', Nat.mul_add, this]; omega
            rw [hrew2, hrew1, hseq_step _ _ heR_lt, hseq_step _ _ heR_lt, heq]
          have heR_eq : eR = lcpDn cfg.n (seqDn cfg.n hn (i' + r')) (seqDn cfg.n hn (i' + r' + p')) := by
            symm
            apply hlcp_eq _ _ eR heR_lt
            · intro d hd
              rw [← hseq_step (i' + r') d (by omega), ← hseq_step (i' + r' + p') d (by omega)]
              have h1 : i' + r' = end' := by omega
              have hrew1 : Lb * (i' + r') + d = i + (Lb * end' + d - i) := by rw [h1]; omega
              have hrew2 : Lb * (i' + r' + p') + d = i + p + (Lb * end' + d - i) := by
                rw [hp', Nat.mul_add, h1]; omega
              rw [hrew1, hrew2]; exact hmatch (Lb * end' + d - i) (by omega)
            · rw [← hseq_step (i' + r') eR heR_lt, ← hseq_step (i' + r' + p') eR heR_lt]
              have h1 : i' + r' = end' := by omega
              have hrew1 : Lb * (i' + r') + eR = i + r := by rw [h1]; omega
              have hrew2 : Lb * (i' + r' + p') + eR = i + r + p := by rw [hp', Nat.mul_add, h1]; omega
              rw [hrew1, hrew2]; exact hRmax
          have hR_pot : cfg.denom * eR + potR i p r ≤ Lb * potR i' p' r' := by
            have hst := hrPot_step (seqDn cfg.n hn (i' + r')) (seqDn cfg.n hn (i' + r' + p'))
              (seqDn_lt _ _ _) (seqDn_lt _ _ _) hRmax'
            dsimp only at hst
            rw [← heR_eq] at hst
            have h1 : i' + r' = end' := by omega
            have hc1 : colDn cfg.n eR (seqDn cfg.n hn (i' + r')) = seqDn cfg.n hn (i + r) := by
              rw [← hseq_step (i' + r') eR heR_lt, show Lb * (i' + r') + eR = i + r by rw [h1]; omega]
            have hc2 : colDn cfg.n eR (seqDn cfg.n hn (i' + r' + p')) = seqDn cfg.n hn (i + r + p) := by
              rw [← hseq_step (i' + r' + p') eR heR_lt,
                  show Lb * (i' + r' + p') + eR = i + r + p by rw [hp', Nat.mul_add, h1]; omega]
            rw [hc1, hc2] at hst; exact hst
          -- Left maximality at `i'` and left overshoot `eL = Lb * i' - i`!
          let eL := Lb * i' - i
          have hL_both : (i' = 0 ∨ seqDn cfg.n hn (i' - 1) ≠ seqDn cfg.n hn (i' - 1 + p')) ∧
              cfg.denom * eL + potL i p ≤ Lb * potL i' p' := by
            by_cases hi'0 : i' = 0
            · have hi0 : i = 0 := by rw [hi'0, Nat.mul_zero] at hi_le; omega
              have heL0 : eL = 0 := by change Lb * i' - i = 0; rw [hi'0, Nat.mul_zero]; omega
              refine ⟨Or.inl hi'0, ?_⟩
              dsimp only [potL]; simp [hi0, hi'0, heL0]
            · have hi'_pos : 1 ≤ i' := Nat.pos_of_ne_zero hi'0
              have hmul_prev : Lb * (i' - 1) + Lb = Lb * i' := by
                have := Nat.mul_add Lb (i' - 1) 1; rw [Nat.mul_one, Nat.sub_add_cancel hi'_pos] at this; exact this.symm
              have hlt_prev : Lb * (i' - 1) < i := hi_gt hi'_pos
              have hi_pos : i > 0 := by omega
              have heL_lt : eL < Lb := by omega
              have hi'_le_end : Lb * i' ≤ Lb * end' := Nat.mul_le_mul_left Lb (by omega)
              have hLmax_i : seqDn cfg.n hn (i - 1) ≠ seqDn cfg.n hn (i - 1 + p) := by
                rcases hLmax with h0 | hne
                · omega
                · exact hne
              have hLmax' : seqDn cfg.n hn (i' - 1) ≠ seqDn cfg.n hn (i' - 1 + p') := by
                intro heq
                apply hLmax_i
                have hrew1 : i - 1 = Lb * (i' - 1) + (Lb - 1 - eL) := by omega
                have hrew2 : i - 1 + p = Lb * (i' - 1 + p') + (Lb - 1 - eL) := by
                  rw [hp', Nat.mul_add]; omega
                rw [hrew2, hrew1, hseq_step _ _ (by omega), hseq_step _ _ (by omega), heq]
              have heL_eq : eL = lcsDn cfg.n (seqDn cfg.n hn (i' - 1)) (seqDn cfg.n hn (i' - 1 + p')) := by
                symm
                apply hlcs_eq _ _ eL heL_lt
                · intro d hd
                  rw [← hseq_step (i' - 1) _ (by omega), ← hseq_step (i' - 1 + p') _ (by omega)]
                  have hrew1 : Lb * (i' - 1) + (Lb - 1 - d) = i + (eL - 1 - d) := by omega
                  have hrew2 : Lb * (i' - 1 + p') + (Lb - 1 - d) = i + p + (eL - 1 - d) := by
                    rw [hp', Nat.mul_add]; omega
                  rw [hrew1, hrew2]; exact hmatch (eL - 1 - d) (by omega)
                · rw [← hseq_step (i' - 1) _ (by omega), ← hseq_step (i' - 1 + p') _ (by omega)]
                  have hrew1 : Lb * (i' - 1) + (Lb - 1 - eL) = i - 1 := by omega
                  have hrew2 : Lb * (i' - 1 + p') + (Lb - 1 - eL) = i - 1 + p := by
                    rw [hp', Nat.mul_add]; omega
                  rw [hrew1, hrew2]; exact hLmax_i
              refine ⟨Or.inr hLmax', ?_⟩
              have hst := hlPot_step (seqDn cfg.n hn (i' - 1)) (seqDn cfg.n hn (i' - 1 + p'))
                (seqDn_lt _ _ _) (seqDn_lt _ _ _) hLmax'
              dsimp only at hst
              rw [← heL_eq] at hst
              have hc1 : colDn cfg.n (Lb - 1 - eL) (seqDn cfg.n hn (i' - 1)) = seqDn cfg.n hn (i - 1) := by
                rw [← hseq_step (i' - 1) _ (by omega),
                    show Lb * (i' - 1) + (Lb - 1 - eL) = i - 1 by omega]
              have hc2 : colDn cfg.n (Lb - 1 - eL) (seqDn cfg.n hn (i' - 1 + p')) = seqDn cfg.n hn (i - 1 + p) := by
                rw [← hseq_step (i' - 1 + p') _ (by omega),
                    show Lb * (i' - 1 + p') + (Lb - 1 - eL) = i - 1 + p by rw [hp', Nat.mul_add]; omega]
              rw [hc1, hc2] at hst
              dsimp only [potL]
              rw [ite_false_of (by omega), ite_false_of hi'0]
              exact hst
          -- Combine IH on `(i', p', r')` with `hL_both.2` and `hR_pot`!
          have hIH := ih p' hp'_lt hp'_pos i' r' hr'_pos hmatch' hL_both.1 hRmax'
          have hr_decomp : r = Lb * r' + eL + eR := by
            have h1 : Lb * end' = Lb * i' + Lb * r' := by
              rw [← Nat.mul_add]; congr 1; omega
            omega
          have hcomb : cfg.denom * (p + r) + potL i p + potR i p r ≤
              Lb * (cfg.denom * (p' + r') + potL i' p' + potR i' p' r') := by
            have h1 : cfg.denom * (p + r) = Lb * (cfg.denom * (p' + r')) + cfg.denom * eL + cfg.denom * eR := by
              have ha : p + r = Lb * (p' + r') + (eL + eR) := by rw [hp', hr_decomp, Nat.mul_add]; omega
              rw [ha, Nat.mul_add, Nat.mul_left_comm cfg.denom Lb (p' + r'), Nat.mul_add cfg.denom eL eR]; omega
            rw [h1, Nat.mul_add Lb, Nat.mul_add Lb]
            have hL2 := hL_both.2
            omega
          have hmul_IH := Nat.mul_le_mul_left Lb hIH
          have hmul_comb := Nat.mul_le_mul_left cfg.ceDen hcomb
          calc cfg.ceDen * (cfg.denom * (p + r) + potL i p + potR i p r)
              ≤ cfg.ceDen * (Lb * (cfg.denom * (p' + r') + potL i' p' + potR i' p' r')) := hmul_comb
            _ = Lb * (cfg.ceDen * (cfg.denom * (p' + r') + potL i' p' + potR i' p' r')) := Nat.mul_left_comm cfg.ceDen Lb _
            _ ≤ Lb * (cfg.ceNum * cfg.denom * p') := hmul_IH
            _ = cfg.ceNum * cfg.denom * p := by rw [hp', Nat.mul_left_comm Lb (cfg.ceNum * cfg.denom) p']
        · -- Case 2b: `Lb ∣ p` (`p = Lb * p'`), NO full aligned block (`end' ≤ i'`)!
          have hr_lt_2Lb : r ≤ 2 * Lb - 2 := by
            have h1 : i + r < Lb * (end' + 1) := by
              have hdm : Lb * end' + (i + r) % Lb = i + r := Nat.div_add_mod (i + r) Lb
              have hmod : (i + r) % Lb < Lb := Nat.mod_lt _ hLb_gt0
              rw [Nat.mul_add, Nat.mul_one]; omega
            have h2 : Lb * (end' + 1) ≤ Lb * (i' + 1) := Nat.mul_le_mul_left Lb (by omega)
            by_cases hdiv0 : i % Lb = 0
            · have hi'_eq : i' = i / Lb := by
                have hi_eq : i = Lb * (i / Lb) := by have := Nat.div_add_mod i Lb; omega
                have hrew : i + Lb - 1 = Lb * (i / Lb) + (Lb - 1) := by omega
                change (i + Lb - 1) / Lb = i / Lb
                rw [hrew, Nat.mul_add_div hLb_gt0, Nat.div_eq_of_lt (show Lb - 1 < Lb by omega), Nat.add_zero]
              have hi_eq : i = Lb * i' := by rw [hi'_eq]; have := Nat.div_add_mod i Lb; omega
              rw [Nat.mul_add Lb i' 1, Nat.mul_one] at h2; omega
            · have hi'_eq : i' = i / Lb + 1 := by
                have hi_eq : i = Lb * (i / Lb) + i % Lb := (Nat.div_add_mod i Lb).symm
                have hrew : i + Lb - 1 = Lb * (i / Lb + 1) + (i % Lb - 1) := by
                  rw [Nat.mul_add, Nat.mul_one]; omega
                have hmod : i % Lb < Lb := Nat.mod_lt i hLb_gt0
                change (i + Lb - 1) / Lb = i / Lb + 1
                rw [hrew, Nat.mul_add_div hLb_gt0, Nat.div_eq_of_lt (show i % Lb - 1 < Lb by omega), Nat.add_zero]
              have h3 : Lb * (i' + 1) = Lb * (i / Lb) + 2 * Lb := by
                rw [hi'_eq, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
              have hi_ge : i ≥ Lb * (i / Lb) + 1 := by
                have := Nat.div_add_mod i Lb; omega
              omega
          by_cases hp1 : p' = 1
          · -- `p = Lb`: prove `r ≤ cfg.maxNoFull` from `hNoFull`!
            have hp_Lb : p = Lb := by rw [hp', hp1, Nat.mul_one]
            have hr_le : r ≤ cfg.maxNoFull := by
              apply Classical.byContradiction; intro hgt
              let q0 := i / Lb
              let u0 := i % Lb
              have hu0 : u0 < Lb := Nat.mod_lt i hLb_gt0
              have hi_dm : Lb * q0 + u0 = i := Nat.div_add_mod i Lb
              -- Check that `u0 + r < (if u0 == 0 then Lb else 2 * Lb)`!
              have hr_lim : u0 + r < (if u0 == 0 then Lb else 2 * Lb) := by
                by_cases hu0z : u0 = 0
                · simp only [hu0z, beq_self_eq_true, ↓reduceIte, Nat.zero_add]
                  have hi'_eq : i' = q0 := by
                    have hrew : i + Lb - 1 = Lb * q0 + (Lb - 1) := by omega
                    change (i + Lb - 1) / Lb = q0
                    rw [hrew, Nat.mul_add_div hLb_gt0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
                  have h1 : i + r < Lb * (q0 + 1) := by
                    have hdm : Lb * end' + (i + r) % Lb = i + r := Nat.div_add_mod (i + r) Lb
                    have hmod : (i + r) % Lb < Lb := Nat.mod_lt _ hLb_gt0
                    have hle : end' ≤ q0 := by omega
                    have hmul := Nat.mul_le_mul_left Lb (show end' + 1 ≤ q0 + 1 by omega)
                    rw [Nat.mul_add Lb end' 1, Nat.mul_one] at hmul; omega
                  rw [Nat.mul_add, Nat.mul_one] at h1; omega
                · have hbf : (u0 == 0) = false := beq_false_of_ne hu0z
                  rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
                  have hi'_eq : i' = q0 + 1 := by
                    have hrew : i + Lb - 1 = Lb * (q0 + 1) + (u0 - 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
                    change (i + Lb - 1) / Lb = q0 + 1
                    rw [hrew, Nat.mul_add_div hLb_gt0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
                  have h1 : i + r < Lb * (q0 + 2) := by
                    have hdm : Lb * end' + (i + r) % Lb = i + r := Nat.div_add_mod (i + r) Lb
                    have hmod : (i + r) % Lb < Lb := Nat.mod_lt _ hLb_gt0
                    have hle : end' ≤ q0 + 1 := by omega
                    have hmul := Nat.mul_le_mul_left Lb (show end' + 1 ≤ q0 + 2 by omega)
                    rw [Nat.mul_add Lb end' 1, Nat.mul_one] at hmul; omega
                  have h2 : Lb * (q0 + 2) = Lb * q0 + 2 * Lb := by rw [Nat.mul_add]; omega
                  omega
              have hlim : u0 + cfg.maxNoFull + 1 < (if u0 == 0 then Lb else 2 * Lb) := by omega
              have hspec := forAllNat_spec (forAllNat_spec (forAllNat_spec (forAllNat_spec hNoFull
                (seqDn cfg.n hn q0) (seqDn_lt _ _ _))
                (seqDn cfg.n hn (q0 + 1)) (seqDn_lt _ _ _))
                (seqDn cfg.n hn (q0 + 2)) (seqDn_lt _ _ _)) u0 hu0
              dsimp only at hspec
              rw [ite_true_of hlim] at hspec
              have hget_eq : ∀ idx < 3 * Lb,
                  (if idx < Lb then colDn cfg.n idx (seqDn cfg.n hn q0)
                   else if idx < 2 * Lb then colDn cfg.n (idx - Lb) (seqDn cfg.n hn (q0 + 1))
                   else colDn cfg.n (idx - 2 * Lb) (seqDn cfg.n hn (q0 + 2))) =
                  seqDn cfg.n hn (Lb * q0 + idx) := by
                intro idx hidx
                split
                · rename_i h1; rw [hseq_step q0 idx h1]
                · split
                  · rename_i h1 h2
                    rw [show Lb * q0 + idx = Lb * (q0 + 1) + (idx - Lb) by rw [Nat.mul_add, Nat.mul_one]; omega,
                        hseq_step (q0 + 1) (idx - Lb) (by omega)]
                  · rename_i h1 h2
                    rw [show Lb * q0 + idx = Lb * (q0 + 2) + (idx - 2 * Lb) by rw [Nat.mul_add]; omega,
                        hseq_step (q0 + 2) (idx - 2 * Lb) (by omega)]
              rcases Bool.or_eq_true _ _ |>.mp hspec with hex | hall
              · obtain ⟨d, hd, hne⟩ := existsNat_spec hex
                have hidx1 : u0 + d < 3 * Lb := by split at hlim <;> omega
                have hidx2 : u0 + Lb + d < 3 * Lb := by split at hlim <;> omega
                rw [hget_eq _ hidx1, hget_eq _ hidx2] at hne
                have hrew1 : Lb * q0 + (u0 + d) = i + d := by omega
                have hrew2 : Lb * q0 + (u0 + Lb + d) = i + p + d := by omega
                rw [hrew1, hrew2, hmatch d (by omega)] at hne
                simp at hne
              · have hr_lt_sub : r < (if u0 == 0 then Lb else 2 * Lb) - u0 := by
                  by_cases h0 : u0 = 0
                  · rw [h0, beq_self_eq_true] at hr_lim ⊢; simp only [↓reduceIte] at hr_lim ⊢; omega
                  · rw [beq_false_of_ne h0] at hr_lim ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hr_lim ⊢; omega
                have heq_r := forAllNat_spec hall r hr_lt_sub
                have hidx1 : u0 + r < 3 * Lb := by split at hr_lim <;> omega
                have hidx2 : u0 + Lb + r < 3 * Lb := by split at hr_lim <;> omega
                rw [hget_eq _ hidx1, hget_eq _ hidx2] at heq_r
                have hrew1 : Lb * q0 + (u0 + r) = i + r := by omega
                have hrew2 : Lb * q0 + (u0 + Lb + r) = i + r + p := by omega
                rw [hrew1, hrew2] at heq_r
                exact hRmax (eq_of_beq heq_r)
            -- Apply `hNoFullB`!
            rw [hp_Lb] at hpotL_le hpotR_le ⊢
            calc cfg.ceDen * (cfg.denom * (Lb + r) + potL i Lb + potR i Lb r)
                ≤ cfg.ceDen * (cfg.denom * (Lb + cfg.maxNoFull) + (maxL + maxR)) := by
                  apply Nat.mul_le_mul_left
                  have := Nat.mul_le_mul_left cfg.denom (show Lb + r ≤ Lb + cfg.maxNoFull by omega)
                  omega
              _ ≤ cfg.ceNum * cfg.denom * Lb := hNoFullB
          · -- `p' ≥ 2`, so `p ≥ 2 * Lb` and `r ≤ 2 * Lb - 2`! Apply `hBigQ`!
            have hp_ge : p ≥ 2 * Lb := by
              have : 2 ≤ p' := by omega
              rw [hp']; exact Nat.mul_le_mul_left Lb this |> fun h => by omega
            have hstep1 : cfg.ceDen * (cfg.denom * (p + r) + potL i p + potR i p r) ≤
                cfg.ceDen * (cfg.denom * (p + (2 * Lb - 2)) + (maxL + maxR)) := by
              apply Nat.mul_le_mul_left
              have := Nat.mul_le_mul_left cfg.denom (show p + r ≤ p + (2 * Lb - 2) by omega)
              omega
            have hdiff : cfg.ceDen * (cfg.denom * (p - 2 * Lb)) ≤
                cfg.ceNum * cfg.denom * (p - 2 * Lb) := by
              rw [← Nat.mul_assoc]
              exact Nat.mul_le_mul_right (p - 2 * Lb) (Nat.mul_le_mul_right cfg.denom (by omega))
            have hL_split : cfg.ceDen * (cfg.denom * (p + (2 * Lb - 2)) + (maxL + maxR)) =
                cfg.ceDen * (cfg.denom * (2 * Lb + 2 * Lb - 2) + (maxL + maxR)) +
                cfg.ceDen * (cfg.denom * (p - 2 * Lb)) := by
              have h1 : p + (2 * Lb - 2) = (2 * Lb + 2 * Lb - 2) + (p - 2 * Lb) := by omega
              rw [h1, Nat.mul_add cfg.denom,
                  show cfg.denom * (2 * Lb + 2 * Lb - 2) + cfg.denom * (p - 2 * Lb) + (maxL + maxR) =
                    (cfg.denom * (2 * Lb + 2 * Lb - 2) + (maxL + maxR)) + cfg.denom * (p - 2 * Lb) by omega,
                  Nat.mul_add]
            have hR_split : cfg.ceNum * cfg.denom * p =
                cfg.ceNum * cfg.denom * (2 * Lb) + cfg.ceNum * cfg.denom * (p - 2 * Lb) := by
              rw [← Nat.mul_add, Nat.add_sub_of_le hp_ge]
            have hBigQ' : cfg.ceDen * (cfg.denom * (2 * Lb + 2 * Lb - 2) + (maxL + maxR)) ≤
                cfg.ceNum * cfg.denom * (2 * Lb) := hBigQ
            omega
      · -- Case 1: `¬ (Lb ∣ p)`!
        -- By `seqDn_sync_le`, `r < sL`!
        have hr_lt_sL : r < sL := by
          apply Classical.byContradiction; intro hge
          have hsync := hsync_le i (i + p) (fun d hd => hmatch d (by omega))
          have hdvd_p : Lb ∣ p := by
            have h1 : (i % Lb + p % Lb) % Lb = i % Lb := by rw [← Nat.add_mod]; exact hsync.symm
            have hi_m : i % Lb < Lb := Nat.mod_lt i hLb_gt0
            have hp_m : p % Lb < Lb := Nat.mod_lt p hLb_gt0
            have hp0 : p % Lb = 0 := by
              by_cases hlt : i % Lb + p % Lb < Lb
              · rw [Nat.mod_eq_of_lt hlt] at h1; omega
              · have : i % Lb + p % Lb = (i % Lb + p % Lb - Lb) + Lb := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
            exact Nat.dvd_of_mod_eq_zero hp0
          exact hdvd hdvd_p
        -- Subcase 1a: `p ≥ cfg.pcut` → pure arithmetic from `hLargeP`!
        by_cases hp_ge : p ≥ cfg.pcut
        · have hstep1 : cfg.ceDen * (cfg.denom * (p + r) + potL i p + potR i p r) ≤
              cfg.ceDen * (cfg.denom * (p + sL - 1) + (maxL + maxR)) := by
            apply Nat.mul_le_mul_left
            have := Nat.mul_le_mul_left cfg.denom (show p + r ≤ p + sL - 1 by omega)
            omega
          have hdiff : cfg.ceDen * (cfg.denom * (p - cfg.pcut)) ≤
              cfg.ceNum * cfg.denom * (p - cfg.pcut) := by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right (p - cfg.pcut) (Nat.mul_le_mul_right cfg.denom (by omega))
          have hL_split : cfg.ceDen * (cfg.denom * (p + sL - 1) + (maxL + maxR)) =
              cfg.ceDen * (cfg.denom * (cfg.pcut + sL - 1) + (maxL + maxR)) +
              cfg.ceDen * (cfg.denom * (p - cfg.pcut)) := by
            have h1 : p + sL - 1 = (cfg.pcut + sL - 1) + (p - cfg.pcut) := by omega
            rw [h1, Nat.mul_add cfg.denom,
                show cfg.denom * (cfg.pcut + sL - 1) + cfg.denom * (p - cfg.pcut) + (maxL + maxR) =
                  (cfg.denom * (cfg.pcut + sL - 1) + (maxL + maxR)) + cfg.denom * (p - cfg.pcut) by omega,
                Nat.mul_add]
          have hR_split : cfg.ceNum * cfg.denom * p =
              cfg.ceNum * cfg.denom * cfg.pcut + cfg.ceNum * cfg.denom * (p - cfg.pcut) := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hp_ge]
          have hLargeP' : cfg.ceDen * (cfg.denom * (cfg.pcut + sL - 1) + (maxL + maxR)) ≤
              cfg.ceNum * cfg.denom * cfg.pcut := hLargeP
          omega
        · -- Subcase 1b: `1 ≤ p < cfg.pcut` → direct lookup in `hSmall`!
          have ⟨hInt, hPref⟩ := Bool.and_eq_true _ _ |>.mp hSmall
          by_cases hi0 : i = 0
          · -- Prefix case (`i = 0`, `potL = 0`)
            subst hi0
            have hspec := forAllNat_spec hPref (p - 1) (by omega)
            dsimp only at hspec
            have hp_rew : p - 1 + 1 = p := by omega
            rw [hp_rew] at hspec
            -- Prove `matchLen2 cfg.n 0 1 0 p sL 0 = r`!
            have hget0 : ∀ idx < Lb, (if idx < Lb then colDn cfg.n idx 0 else colDn cfg.n (idx - Lb) 1) =
                seqDn cfg.n hn idx := fun idx hidx => by
              rw [ite_true_of hidx]
              have hrew : idx = Lb * 0 + idx := by omega
              conv => rhs; rw [hrew]
              rw [hseq_step 0 idx hidx, seqDn_zero]
            have hml : matchLen2 cfg.n 0 1 0 p sL 0 = r := by
              apply hml2_eq 0 1 0 p sL r hr_lt_sL
              · intro d hd
                rw [Nat.zero_add, hget0 d (by omega), hget0 (d + p) (by omega)]
                have := hmatch d hd; simp only [Nat.zero_add] at this
                rw [Nat.add_comm d p]; exact this
              · rw [Nat.zero_add, hget0 r (by omega), hget0 (r + p) (by omega)]
                simp only [Nat.zero_add] at hRmax
                exact hRmax
            rw [hml] at hspec
            have hr_ne0 : (r == 0) = false := beq_false_of_ne (by omega)
            rw [hr_ne0] at hspec; simp only [Bool.false_eq_true, ↓reduceIte] at hspec
            have hc1 : colDn cfg.n r 0 = seqDn cfg.n hn r := by
              have hrew : r = Lb * 0 + r := by omega
              conv => rhs; rw [hrew]
              rw [hseq_step 0 r (by omega), seqDn_zero]
            have hc2 : colDn cfg.n (r + p) 0 = seqDn cfg.n hn (r + p) := by
              have hrew : r + p = Lb * 0 + (r + p) := by omega
              conv => rhs; rw [hrew]
              rw [hseq_step 0 (r + p) (by omega), seqDn_zero]
            rw [hc1, hc2] at hspec
            have hbound : cfg.ceDen * (cfg.denom * (p + r) + cfg.rPot (seqDn cfg.n hn r) (seqDn cfg.n hn (r + p))) ≤
                cfg.ceNum * cfg.denom * p := of_decide_eq_true hspec
            dsimp only [potL, potR]; simp only [↓reduceIte, Nat.add_zero, Nat.zero_add]
            exact hbound
          · -- Interior case (`i ≥ 1`, left mismatch at `i - 1`)!
            have hLmax_i : seqDn cfg.n hn (i - 1) ≠ seqDn cfg.n hn (i - 1 + p) := by
              rcases hLmax with h0 | hne
              · omega
              · exact hne
            let q0 := (i - 1) / Lb
            let j0 := (i - 1) % Lb
            have hj0 : j0 < Lb := Nat.mod_lt _ hLb_gt0
            have hi1_eq : Lb * q0 + j0 = i - 1 := Nat.div_add_mod (i - 1) Lb
            have hget2 : ∀ idx < 2 * Lb,
                (if idx < Lb then colDn cfg.n idx (seqDn cfg.n hn q0)
                 else colDn cfg.n (idx - Lb) (seqDn cfg.n hn (q0 + 1))) =
                seqDn cfg.n hn (Lb * q0 + idx) := by
              intro idx hidx
              split
              · rename_i h1; rw [hseq_step q0 idx h1]
              · rename_i h1
                rw [show Lb * q0 + idx = Lb * (q0 + 1) + (idx - Lb) by rw [Nat.mul_add, Nat.mul_one]; omega,
                    hseq_step (q0 + 1) (idx - Lb) (by omega)]
            have hspec := forAllNat_spec (forAllNat_spec (forAllNat_spec (forAllNat_spec hInt
              (p - 1) (by omega))
              (seqDn cfg.n hn q0) (seqDn_lt _ _ _))
              (seqDn cfg.n hn (q0 + 1)) (seqDn_lt _ _ _)) j0 hj0
            dsimp only at hspec
            have hp_rew : p - 1 + 1 = p := by omega
            rw [hp_rew] at hspec
            -- Rewrite `cL1`, `cL2` to `seqDn (i - 1)`, `seqDn (i - 1 + p)`
            have hcL1 : (if j0 < Lb then colDn cfg.n j0 (seqDn cfg.n hn q0)
                else colDn cfg.n (j0 - Lb) (seqDn cfg.n hn (q0 + 1))) = seqDn cfg.n hn (i - 1) := by
              rw [hget2 j0 (by omega), hi1_eq]
            have hcL2 : (if j0 + p < Lb then colDn cfg.n (j0 + p) (seqDn cfg.n hn q0)
                else colDn cfg.n (j0 + p - Lb) (seqDn cfg.n hn (q0 + 1))) = seqDn cfg.n hn (i - 1 + p) := by
              rw [hget2 (j0 + p) (by omega), show Lb * q0 + (j0 + p) = i - 1 + p by omega]
            rw [hcL1, hcL2, beq_false_of_ne hLmax_i] at hspec; simp only [Bool.false_eq_true, ↓reduceIte] at hspec
            -- Prove `matchLen2 ... (j0 + 1) p sL 0 = r`!
            have hml : matchLen2 cfg.n (seqDn cfg.n hn q0) (seqDn cfg.n hn (q0 + 1)) (j0 + 1) p sL 0 = r := by
              apply hml2_eq _ _ (j0 + 1) p sL r hr_lt_sL
              · intro d hd
                rw [hget2 (j0 + 1 + d) (by omega), hget2 (j0 + 1 + d + p) (by omega)]
                have h1 : Lb * q0 + (j0 + 1 + d) = i + d := by omega
                have h2 : Lb * q0 + (j0 + 1 + d + p) = i + p + d := by omega
                rw [h1, h2]; exact hmatch d hd
              · rw [hget2 (j0 + 1 + r) (by omega), hget2 (j0 + 1 + r + p) (by omega)]
                have h1 : Lb * q0 + (j0 + 1 + r) = i + r := by omega
                have h2 : Lb * q0 + (j0 + 1 + r + p) = i + r + p := by omega
                rw [h1, h2]; exact hRmax
            rw [hml, beq_false_of_ne (by omega : r ≠ 0)] at hspec; simp only [Bool.false_eq_true, ↓reduceIte] at hspec
            have hcR1 : (if j0 + 1 + r < Lb then colDn cfg.n (j0 + 1 + r) (seqDn cfg.n hn q0)
                else colDn cfg.n (j0 + 1 + r - Lb) (seqDn cfg.n hn (q0 + 1))) = seqDn cfg.n hn (i + r) := by
              rw [hget2 (j0 + 1 + r) (by omega), show Lb * q0 + (j0 + 1 + r) = i + r by omega]
            have hcR2 : (if j0 + 1 + r + p < Lb then colDn cfg.n (j0 + 1 + r + p) (seqDn cfg.n hn q0)
                else colDn cfg.n (j0 + 1 + r + p - Lb) (seqDn cfg.n hn (q0 + 1))) = seqDn cfg.n hn (i + r + p) := by
              rw [hget2 (j0 + 1 + r + p) (by omega), show Lb * q0 + (j0 + 1 + r + p) = i + r + p by omega]
            rw [hcR1, hcR2] at hspec
            have hbound := of_decide_eq_true hspec
            dsimp only [potL, potR]; rw [ite_false_of hi0]
            exact hbound
  -- Finally, extend any repetition `(i, p, r)` to a maximal repetition (using aperiodicity for right finiteness)
  -- and deduce the STRICT inequality `ceDen * (p + r) < ceNum * p` from `potR > 0`!
  intro i p r hp hmatch
  by_cases hr0 : r = 0
  · subst hr0; rw [Nat.add_zero]; exact Nat.mul_lt_mul_of_pos_right hNumGt hp
  · -- Extend left to minimal `i_min ≤ i` where `[i_min, i + r)` matches `[i_min + p, i + r + p)`
    have hex_left : ∃ iL ≤ i,
        (∀ d < i - iL + r, seqDn cfg.n hn (iL + d) = seqDn cfg.n hn (iL + p + d)) ∧
        (iL = 0 ∨ seqDn cfg.n hn (iL - 1) ≠ seqDn cfg.n hn (iL - 1 + p)) := by
      -- Induction on `i` generalizing `r`!
      induction i generalizing r with
      | zero => exact ⟨0, Nat.le_refl 0, by simpa using hmatch, Or.inl rfl⟩
      | succ i' ih =>
        by_cases hprev : seqDn cfg.n hn i' = seqDn cfg.n hn (i' + p)
        · have hmatch' : ∀ d < r + 1, seqDn cfg.n hn (i' + d) = seqDn cfg.n hn (i' + p + d) := by
            intro d hd
            cases d with
            | zero => simpa using hprev
            | succ d' =>
              have h1 : i' + (d' + 1) = (i' + 1) + d' := by omega
              have h2 : i' + p + (d' + 1) = (i' + 1) + p + d' := by omega
              rw [h1, h2]; exact hmatch d' (by omega)
          obtain ⟨iL, hiL_le, hmL, hLmax⟩ := ih (r + 1) hmatch' (by omega)
          exact ⟨iL, by omega, by intro d hd; exact hmL d (by omega), hLmax⟩
        · exact ⟨i' + 1, Nat.le_refl _, by simpa using hmatch, Or.inr (by simpa using hprev)⟩
    obtain ⟨iL, hiL_le, hmL, hLmax⟩ := hex_left
    -- Extend right: by aperiodicity (`seqDn_not_eventually_periodic`), there exists `R ≥ i - iL + r`
    -- with `seqDn (iL + R) ≠ seqDn (iL + R + p)`! Take the smallest such `rR`!
    have hex_mis : ∃ R, seqDn cfg.n hn (iL + R) ≠ seqDn cfg.n hn (iL + R + p) := by
      apply Classical.byContradiction; intro hnot
      have hnot : ∀ R, seqDn cfg.n hn (iL + R) = seqDn cfg.n hn (iL + R + p) := fun R => Classical.byContradiction (fun hne => hnot ⟨R, hne⟩)
      apply seqDn_not_eventually_periodic cfg.n hn
      refine ⟨iL, p, hp, fun m hm => ?_⟩
      have := hnot (m - iL)
      have h1 : iL + (m - iL) = m := by omega
      have h2 : iL + (m - iL) + p = m + p := by omega
      rw [h2, h1] at this; exact this.symm
    obtain ⟨R0, hR0⟩ := hex_mis
    -- Find minimal `rR ≤ R0` with mismatch at `iL + rR`!
    have hmin : ∀ k, (seqDn cfg.n hn (iL + k) ≠ seqDn cfg.n hn (iL + k + p)) →
        ∃ rR ≤ k, (∀ d < rR, seqDn cfg.n hn (iL + d) = seqDn cfg.n hn (iL + p + d)) ∧
          seqDn cfg.n hn (iL + rR) ≠ seqDn cfg.n hn (iL + rR + p) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hmis
        by_cases hall : ∀ d < k, seqDn cfg.n hn (iL + d) = seqDn cfg.n hn (iL + p + d)
        · exact ⟨k, Nat.le_refl k, hall, hmis⟩
        · -- There exists `d < k` with mismatch! (Decidable since `Nat` equality is decidable!)
          have hex_d : ∃ d < k, seqDn cfg.n hn (iL + d) ≠ seqDn cfg.n hn (iL + d + p) := by
            apply Classical.byContradiction; intro hnone; apply hall; intro d hd
            have := Classical.byContradiction (fun hne => hnone ⟨d, hd, by rwa [show iL + d + p = iL + p + d by omega]⟩)
            exact this
          obtain ⟨d, hd, hdmis⟩ := hex_d
          obtain ⟨rR, hrR_le, h1, h2⟩ := ih d hd hdmis
          exact ⟨rR, by omega, h1, h2⟩
    obtain ⟨rR, _, hmR, hRmax⟩ := hmin R0 hR0
    -- Notice `rR ≥ i - iL + r ≥ r ≥ 1` (since `hmL` matches all `d < i - iL + r`)!
    have hrR_ge : r ≤ rR := by
      apply Classical.byContradiction; intro hlt
      have := hmL rR (by omega)
      rw [show iL + p + rR = iL + rR + p by omega] at this
      exact hRmax this
    have hbound := hmain p hp iL rR (by omega) hmR hLmax hRmax
    have hpotR_pos : potR iL p rR > 0 :=
      hrPot_pos _ _ (seqDn_lt _ _ _) (seqDn_lt _ _ _) hRmax
    -- Strict inequality: `ceDen * denom * (p + r) ≤ ceDen * denom * (p + rR) < ceNum * denom * p`!
    have hstrict_mul : cfg.ceDen * (cfg.denom * (p + r)) < cfg.ceNum * cfg.denom * p := by
      have hle1 : cfg.denom * (p + r) ≤ cfg.denom * (p + rR) := Nat.mul_le_mul_left cfg.denom (by omega)
      have hlt2 : cfg.denom * (p + r) < cfg.denom * (p + rR) + potL iL p + potR iL p rR := by omega
      have hlt3 : cfg.ceDen * (cfg.denom * (p + r)) <
          cfg.ceDen * (cfg.denom * (p + rR) + potL iL p + potR iL p rR) :=
        Nat.mul_lt_mul_of_pos_left hlt2 hDenPos
      omega
    -- Cancel positive factor `cfg.denom > 0`!
    have hrewL : cfg.ceDen * (cfg.denom * (p + r)) = cfg.denom * (cfg.ceDen * (p + r)) := Nat.mul_left_comm cfg.ceDen cfg.denom (p + r)
    have hrewR : cfg.ceNum * cfg.denom * p = cfg.denom * (cfg.ceNum * p) := by rw [Nat.mul_comm cfg.ceNum cfg.denom, Nat.mul_assoc]
    rw [hrewL, hrewR] at hstrict_mul
    apply Classical.byContradiction; intro hnot
    have hge : cfg.ceNum * p ≤ cfg.ceDen * (p + r) := by omega
    have := Nat.mul_le_mul_left cfg.denom hge
    omega

end DnCECfg

/-! #### Exact Critical Exponent for `D_4`: `ce(x_4) = 74 / 31` -/

def lPotD4 (a b : Nat) : Nat :=
  let lo := min a b; let hi := max a b
  match lo, hi with
  | 1, 2 => 16
  | 1, 3 => 16
  | 2, 3 => 31
  | _, _ => 0

def rPotD4 (a b : Nat) : Nat :=
  let lo := min a b; let hi := max a b
  match lo, hi with
  | 0, 1 => 47
  | 0, 2 => 32
  | 0, 3 => 16
  | 1, 2 => 32
  | 1, 3 => 16
  | 2, 3 => 16
  | _, _ => 0

def cfgD4 : DnCECfg where
  n := 4
  hn4 := by omega
  ceNum := 74
  ceDen := 31
  denom := 124
  pcut := 10
  maxNoFull := 43
  lPot := lPotD4
  rPot := rPotD4

private theorem cfgD4_pots : cfgD4.checkPots = true := by decide
private theorem cfgD4_small : cfgD4.checkSmallP = true := by decide
private theorem cfgD4_noFull : cfgD4.checkNoFull = true := by decide
private theorem cfgD4_max : cfgD4.checkMaxBounds 31 47 = true := by decide

/-- **Exact Critical Exponent Upper Bound for `D_4`**: every repetition in `x_4` has exponent `< 74/31`. -/
theorem d4_ce_upper (i p r : Nat) (hp : p > 0)
    (hmatch : ∀ d < r, seqDn 4 (by omega) (i + d) = seqDn 4 (by omega) (i + p + d)) :
    31 * (p + r) < 74 * p :=
  cfgD4.ce_upper 31 47 cfgD4_pots cfgD4_small cfgD4_noFull cfgD4_max
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    i p r hp hmatch

/-- **Exact Critical Exponent Tightness for `D_4`**: `74/31` is approached arbitrarily closely in `x_4`. -/
theorem d4_ce_tight (a b : Nat) (hb : b > 0) (hlt : 31 * a < 74 * b) :
    ∃ i p r, p > 0 ∧
      (∀ d < r, seqDn 4 (by omega) (i + d) = seqDn 4 (by omega) (i + p + d)) ∧
      a * p < b * (p + r) :=
  seqDn_ce_ge_formula 4 (by omega) a b hb (by omega)

/-! #### Exact Critical Exponent for `D_5`: `ce(x_5) = 118 / 49` -/

def lPotD5 (a b : Nat) : Nat :=
  let lo := min a b; let hi := max a b
  match lo, hi with
  | 1, 2 => 2600 | 1, 3 => 2600 | 1, 4 => 2600
  | 2, 3 => 5050 | 2, 4 => 5050
  | 3, 4 => 7497
  | _, _ => 0

def rPotD5 (a b : Nat) : Nat :=
  let lo := min a b; let hi := max a b
  match lo, hi with
  | 0, 1 => 10047
  | 0, 2 => 7600 | 1, 2 => 7600
  | 0, 3 => 5150 | 1, 3 => 5150 | 2, 3 => 5150
  | 0, 4 => 2550 | 1, 4 => 2550 | 2, 4 => 2550 | 3, 4 => 2550
  | _, _ => 0

def cfgD5 : DnCECfg where
  n := 5
  hn4 := by omega
  ceNum := 118
  ceDen := 49
  denom := 24990
  pcut := 15
  maxNoFull := 69
  lPot := lPotD5
  rPot := rPotD5

private theorem cfgD5_pots : cfgD5.checkPots = true := by decide
private theorem cfgD5_small : cfgD5.checkSmallP = true := by decide
private theorem cfgD5_noFull : cfgD5.checkNoFull = true := by decide
private theorem cfgD5_max : cfgD5.checkMaxBounds 7497 10047 = true := by decide

/-- **Exact Critical Exponent Upper Bound for `D_5`**: every repetition in `x_5` has exponent `< 118/49`. -/
theorem d5_ce_upper (i p r : Nat) (hp : p > 0)
    (hmatch : ∀ d < r, seqDn 5 (by omega) (i + d) = seqDn 5 (by omega) (i + p + d)) :
    49 * (p + r) < 118 * p :=
  cfgD5.ce_upper 7497 10047 cfgD5_pots cfgD5_small cfgD5_noFull cfgD5_max
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    i p r hp hmatch

/-- **Exact Critical Exponent Tightness for `D_5`**: `118/49` is approached arbitrarily closely in `x_5`. -/
theorem d5_ce_tight (a b : Nat) (hb : b > 0) (hlt : 49 * a < 118 * b) :
    ∃ i p r, p > 0 ∧
      (∀ d < r, seqDn 5 (by omega) (i + d) = seqDn 5 (by omega) (i + p + d)) ∧
      a * p < b * (p + r) :=
  seqDn_ce_ge_formula 5 (by omega) a b hb (by omega)

end DihedralSeq
