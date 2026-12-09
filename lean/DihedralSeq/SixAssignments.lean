/-
  DihedralSeq/SixAssignments.lean
  Section 1.2 (Hamiltonian paths vs. cycles in Cayley graphs of S₃),
  Section 1.3 (all 6 generator pairs of S₃ and full proof for sigma–tau: no adjacent
  equal letters and exact critical exponent 87/38), and
  Section 8 (complete classification of all 6 letter assignments ABC, ACB, BAC, BCA,
  CAB, CBA: exact 18-kernel sizes 24/27, sync length 7, aperiodicity, regular Toeplitz,
  Θ-duality, identical factor sets for all L ≤ 58, identical 108 palindromes, divergence
  at L = 59, and exact critical exponents 239/102, 40/17, 763/323).
-/
import DihedralSeq.CriticalExponent
import DihedralSeq.Toeplitz

namespace DihedralSeq

/-! ### Section 1.2: Paths vs. Cycles in Cayley Graphs of S₃ -/

def t01 (p : Perm3) : Perm3 := (p.2.1, p.1, p.2.2)
def t12 (p : Perm3) : Perm3 := (p.1, p.2.2, p.2.1)
def t02 (p : Perm3) : Perm3 := rev3 p
def rotL (p : Perm3) : Perm3 := rot3 p
def rotR (p : Perm3) : Perm3 := (p.2.2, p.1, p.2.1)

theorem t01_preserves_perm3 {p : Perm3} (hp : isPerm3 p) : isPerm3 (t01 p) := by
  rcases p with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> simp_all [isPerm3, t01]

theorem t12_preserves_perm3 {p : Perm3} (hp : isPerm3 p) : isPerm3 (t12 p) := by
  rcases p with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> simp_all [isPerm3, t12]

theorem t02_preserves_perm3 {p : Perm3} (hp : isPerm3 p) : isPerm3 (t02 p) :=
  rev3_preserves_perm3 p hp

theorem rotL_preserves_perm3 {p : Perm3} (hp : isPerm3 p) : isPerm3 (rotL p) :=
  rot3_preserves_perm3 p hp

theorem rotR_preserves_perm3 {p : Perm3} (hp : isPerm3 p) : isPerm3 (rotR p) := by
  rcases p with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> simp_all [isPerm3, rotR]

/-- **Section 1.2 Specification Theorem:** For each of the four standard generating sets of S₃,
    `hamPathsGen gens` and `hamCyclesGen gens` are duplicate-free exact enumerations of
    `IsHamPathS3 gens` and `IsHamCycleS3 gens`, with exact cardinalities `(2, 2)`, `(12, 12)`,
    `(10, 6)`, and `(3, 3)` respectively. -/
theorem s3_cayley_counts_spec :
    (∀ gens, (hamPathsGen gens).Nodup ∧ (∀ ps, ps ∈ hamPathsGen gens ↔ IsHamPathS3 gens ps) ∧
             (hamCyclesGen gens).Nodup ∧ (∀ ps, ps ∈ hamCyclesGen gens ↔ IsHamCycleS3 gens ps)) ∧
    ((hamPathsGen [t01, t12]).length = 2 ∧ (hamCyclesGen [t01, t12]).length = 2) ∧
    ((hamPathsGen [t01, t12, t02]).length = 12 ∧ (hamCyclesGen [t01, t12, t02]).length = 12) ∧
    ((hamPathsGen [t01, rotL, rotR]).length = 10 ∧ (hamCyclesGen [t01, rotL, rotR]).length = 6) ∧
    ((hamPathsGen [rotL, t02]).length = 3 ∧ (hamCyclesGen [rotL, t02]).length = 3) := by
  refine ⟨fun gens => ⟨(hamPathsGen_spec gens).1, (hamPathsGen_spec gens).2,
                        (hamCyclesGen_spec gens).1, (hamCyclesGen_spec gens).2⟩, ?_, ?_, ?_, ?_⟩ <;>
    decide

/-- Every Hamiltonian path enumerated for any of the four standard S₃ generating sets
    visits *precisely* the 6 permutations of S₃ (`∀ p, isPerm3 p ↔ p ∈ ps`). -/
theorem s3_cayley_paths_visit_all_S3 :
    (∀ ps ∈ hamPathsGen [t01, t12], ∀ p, isPerm3 p ↔ p ∈ ps) ∧
    (∀ ps ∈ hamPathsGen [t01, t12, t02], ∀ p, isPerm3 p ↔ p ∈ ps) ∧
    (∀ ps ∈ hamPathsGen [t01, rotL, rotR], ∀ p, isPerm3 p ↔ p ∈ ps) ∧
    (∀ ps ∈ hamPathsGen [rotL, t02], ∀ p, isPerm3 p ↔ p ∈ ps) := by
  have haux : ∀ (gens : List (Perm3 → Perm3)),
      (∀ g ∈ gens, ∀ p, isPerm3 p → isPerm3 (g p)) →
      ∀ ps ∈ hamPathsGen gens, ∀ p, isPerm3 p ↔ p ∈ ps := by
    intro gens hpres ps hmem p
    have hhp : IsHamPathS3 gens ps := (hamPathsGen_spec gens).2 ps |>.mp hmem
    refine ⟨isHamPathS3_visits_all gens hpres hhp p, ?_⟩
    exact isCayleyWalk_isPerm3 gens hpres ps hhp.2.2.2
      (fun a ha => by rw [hhp.2.1] at ha; cases ha; simp [isPerm3, idPerm3]) p
  refine ⟨haux _ ?_, haux _ ?_, haux _ ?_, haux _ ?_⟩
  · intro g hg p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact t01_preserves_perm3 hp
    · exact t12_preserves_perm3 hp
  · intro g hg p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact t01_preserves_perm3 hp
    · exact t12_preserves_perm3 hp
    · exact t02_preserves_perm3 hp
  · intro g hg p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact t01_preserves_perm3 hp
    · exact rotL_preserves_perm3 hp
    · exact rotR_preserves_perm3 hp
  · intro g hg p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact rotL_preserves_perm3 hp
    · exact t02_preserves_perm3 hp

/-! ### Generic 18-Uniform Morphism Framework -/

structure Morph18 where
  colM : Nat → Sym → Sym
  colM_mod : ∀ r a, colM (r % 18) a = colM r a
  colM_0_s1 : colM 0 .s1 = .s1

namespace Morph18

def seq (M : Morph18) (n : Nat) : Sym :=
  if n < 18 then M.colM n .s1
  else M.colM (n % 18) (M.seq (n / 18))
termination_by n
decreasing_by omega

theorem seq_div_mod (M : Morph18) (n : Nat) :
    M.seq n = M.colM (n % 18) (M.seq (n / 18)) := by
  by_cases h : n < 18
  · conv => lhs; unfold seq
    simp only [h, ↓reduceIte]
    have hdiv : n / 18 = 0 := Nat.div_eq_of_lt h
    have hmod : n % 18 = n := Nat.mod_eq_of_lt h
    rw [hdiv, hmod]
    unfold seq
    simp [M.colM_0_s1]
  · conv => lhs; unfold seq
    simp [h]

theorem seq_18 (M : Morph18) (q r : Nat) (hr : r < 18) :
    M.seq (18 * q + r) = M.colM r (M.seq q) := by
  rw [M.seq_div_mod]
  have hdiv : (18 * q + r) / 18 = q := by omega
  have hmod : (18 * q + r) % 18 = r := by omega
  rw [hdiv, hmod]

def col2 (M : Morph18) (a b : Sym) (k : Nat) : Sym :=
  if k < 18 then M.colM k a else M.colM (k - 18) b

def col3 (M : Morph18) (a b c : Sym) (k : Nat) : Sym :=
  if k < 18 then M.colM k a
  else if k < 36 then M.colM (k - 18) b
  else M.colM (k - 36) c

theorem seq_twoBlock (M : Morph18) (q k : Nat) (hk : k < 36) :
    M.seq (18 * q + k) = M.col2 (M.seq q) (M.seq (q + 1)) k := by
  unfold col2
  by_cases h18 : k < 18
  · simp [h18, M.seq_18 q k h18]
  · simp only [h18, ↓reduceIte]
    have e : 18 * q + k = 18 * (q + 1) + (k - 18) := by omega
    rw [e, M.seq_18 (q + 1) (k - 18) (by omega)]

theorem seq_twoBlock_add (M : Morph18) (i t : Nat) (ht : t ≤ 18) :
    M.seq (i + t) = M.col2 (M.seq (i / 18)) (M.seq (i / 18 + 1)) (i % 18 + t) := by
  have h := M.seq_twoBlock (i / 18) (i % 18 + t) (by omega)
  have e : 18 * (i / 18) + (i % 18 + t) = i + t := by omega
  rw [e] at h; exact h

theorem seq_threeBlock (M : Morph18) (q k : Nat) (hk : k < 54) :
    M.seq (18 * q + k) = M.col3 (M.seq q) (M.seq (q + 1)) (M.seq (q + 2)) k := by
  unfold col3
  by_cases h18 : k < 18
  · simp [h18, M.seq_18 q k h18]
  · by_cases h36 : k < 36
    · simp only [h18, h36, ↓reduceIte]
      have e : 18 * q + k = 18 * (q + 1) + (k - 18) := by omega
      rw [e, M.seq_18 (q + 1) (k - 18) (by omega)]
    · simp only [h18, h36, ↓reduceIte]
      have e : 18 * q + k = 18 * (q + 2) + (k - 36) := by omega
      rw [e, M.seq_18 (q + 2) (k - 36) (by omega)]

def seqSmall (M : Morph18) (n : Nat) : Sym :=
  M.colM (n % 18) (M.colM (n / 18) .s1)

theorem seq_eq_small (M : Morph18) (n : Nat) (hn : n < 324) :
    M.seq n = M.seqSmall n := by
  unfold seqSmall
  rw [M.seq_div_mod n, M.seq_div_mod (n / 18)]
  have hq : n / 18 / 18 = 0 := by omega
  have hr : n / 18 % 18 = n / 18 := by omega
  rw [hq, hr]
  have h0 : M.seq 0 = .s1 := by unfold seq; simp [M.colM_0_s1]
  rw [h0]

/-- Generic regular 18-adic Toeplitz periodicity whenever column 0 is constant `s1`. -/
theorem toeplitz (M : Morph18) (hcol0 : ∀ a, M.colM 0 a = .s1)
    (k n q : Nat) (hn : n < 18 ^ k) :
    M.seq (n + 18 ^ (k + 1) * q) = M.seq n := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simp only [Nat.zero_add, Nat.pow_one]
    have h0 : M.seq 0 = .s1 := by unfold seq; simp [M.colM_0_s1]
    have hq := M.seq_18 q 0 (by omega)
    simpa [h0, hcol0] using hq
  | succ k ih =>
    have hpow : 18 ^ (k + 1) = 18 ^ k * 18 := Nat.pow_succ 18 k
    have hdiv_lt : n / 18 < 18 ^ k := by omega
    have hmod_lt : n % 18 < 18 := Nat.mod_lt n (by omega)
    have hpow2 : 18 ^ (k + 2) = 18 * 18 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : n + 18 ^ (k + 2) * q = 18 * (n / 18 + 18 ^ (k + 1) * q) + n % 18 := by
      rw [hpow2, Nat.mul_assoc]; omega
    have h2 : n = 18 * (n / 18) + n % 18 := (Nat.div_add_mod n 18).symm
    rw [h1, M.seq_18 _ _ hmod_lt, ih (n / 18) hdiv_lt]
    conv => rhs; rw [h2]
    exact (M.seq_18 _ _ hmod_lt).symm

/-- Generic mod-18 synchronization checker for length `L ≤ 18` restricted to `validPair`. -/
def syncBool (M : Morph18) (validPair : Sym → Sym → Bool) (L : Nat) : Bool :=
  forAllSym (fun a1 => forAllSym (fun b1 =>
    !validPair a1 b1 ||
    forAllSym (fun a2 => forAllSym (fun b2 =>
      !validPair a2 b2 ||
      forAllNat 18 (fun r1 => forAllNat 18 (fun r2 =>
        r1 == r2 || !(forAllNat L (fun t => M.col2 a1 b1 (r1 + t) == M.col2 a2 b2 (r2 + t)))))))))

theorem sync_of_bool (M : Morph18) (validPair : Sym → Sym → Bool) (L : Nat) (hL : L ≤ 18)
    (hsync : M.syncBool validPair L = true)
    (hvp : ∀ i, validPair (M.seq i) (M.seq (i + 1)) = true)
    {i j : Nat} (heq : ∀ t < L, M.seq (i + t) = M.seq (j + t)) :
    i % 18 = j % 18 := by
  have h1 := forAllSym_spec (forAllSym_spec hsync (M.seq (i / 18))) (M.seq (i / 18 + 1))
  simp only [hvp (i / 18), Bool.not_true, Bool.false_or] at h1
  have h2 := forAllSym_spec (forAllSym_spec h1 (M.seq (j / 18))) (M.seq (j / 18 + 1))
  simp only [hvp (j / 18), Bool.not_true, Bool.false_or] at h2
  have h3 := forAllNat_spec (forAllNat_spec h2 (i % 18) (Nat.mod_lt i (by omega)))
    (j % 18) (Nat.mod_lt j (by omega))
  have hall : forAllNat L (fun t =>
      M.col2 (M.seq (i / 18)) (M.seq (i / 18 + 1)) (i % 18 + t) ==
      M.col2 (M.seq (j / 18)) (M.seq (j / 18 + 1)) (j % 18 + t)) = true := by
    suffices ∀ m ≤ L, forAllNat m (fun t =>
        M.col2 (M.seq (i / 18)) (M.seq (i / 18 + 1)) (i % 18 + t) ==
        M.col2 (M.seq (j / 18)) (M.seq (j / 18 + 1)) (j % 18 + t)) = true from
      this L (Nat.le_refl L)
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [forAllNat, Bool.and_eq_true, beq_iff_eq]
      refine ⟨ih (by omega), ?_⟩
      rw [← M.seq_twoBlock_add i m (by omega), ← M.seq_twoBlock_add j m (by omega)]
      exact heq m (by omega)
  simp only [hall, Bool.not_true, Bool.or_false, beq_iff_eq] at h3
  exact h3

/-- Generic aperiodicity from synchronization + block injectivity. -/
theorem not_eventually_periodic (M : Morph18) (L : Nat)
    (hsync : ∀ i j, (∀ t < L, M.seq (i + t) = M.seq (j + t)) → i % 18 = j % 18)
    (hinj : ∀ a b, (∀ r < 18, M.colM r a = M.colM r b) → a = b)
    (p : Nat) (hp : p > 0) (N : Nat) :
    ¬ ∀ n ≥ N, M.seq (n + p) = M.seq n := by
  induction p using Nat.strongRecOn generalizing N with
  | ind p ih =>
    intro hper
    have hmod : N % 18 = (N + p) % 18 :=
      hsync N (N + p) (fun t _ => (hper (N + t) (by omega)).symm.trans (by
        have e : N + t + p = N + p + t := by omega
        rw [e]))
    have hdiv : 18 ∣ p := ⟨p / 18, by omega⟩
    obtain ⟨p', rfl⟩ := hdiv
    have hp' : p' > 0 := by omega
    apply ih p' (by omega) hp' (N / 18 + 1)
    intro n hn
    apply hinj
    intro r hr
    have h := hper (18 * n + r) (by omega)
    have e : 18 * n + r + 18 * p' = 18 * (n + p') + r := by omega
    rw [e, M.seq_18 (n + p') r hr, M.seq_18 n r hr] at h
    exact h

/-! #### Generic Critical Exponent Engine (Boundary-Aware Potential Proof) -/

def lcpAux (M : Morph18) (a b : Sym) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let idx := 17 - k
    if M.colM idx a == M.colM idx b then 1 + M.lcpAux a b k else 0

def lcp (M : Morph18) (a b : Sym) : Nat := M.lcpAux a b 18

def lcsAux (M : Morph18) (a b : Sym) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if M.colM k a == M.colM k b then 1 + M.lcsAux a b k else 0

def lcs (M : Morph18) (a b : Sym) : Nat := M.lcsAux a b 18

/-- Exact LCP specification for distinct symbols. -/
theorem lcp_spec (M : Morph18) (hinj : ∀ a b, (∀ r < 18, M.colM r a = M.colM r b) → a = b)
    {a b : Sym} (hab : a ≠ b) :
    M.lcp a b < 18 ∧
    (∀ t < M.lcp a b, M.colM t a = M.colM t b) ∧
    M.colM (M.lcp a b) a ≠ M.colM (M.lcp a b) b := by
  have haux : ∀ k ≤ 18,
      M.lcpAux a b k ≤ k ∧
      (∀ t < M.lcpAux a b k, M.colM (18 - k + t) a = M.colM (18 - k + t) b) ∧
      (M.lcpAux a b k < k → M.colM (18 - k + M.lcpAux a b k) a ≠ M.colM (18 - k + M.lcpAux a b k) b) := by
    intro k hk
    induction k with
    | zero => simp [lcpAux]
    | succ k ih =>
      unfold lcpAux
      by_cases heq : M.colM (17 - k) a = M.colM (17 - k) b
      · simp only [beq_iff_eq.mpr heq, ↓reduceIte]
        obtain ⟨hle, hmatch, hmis⟩ := ih (by omega)
        refine ⟨by omega, ?_, ?_⟩
        · intro t ht
          by_cases ht0 : t = 0
          · subst ht0
            have e : 18 - (k + 1) + 0 = 17 - k := by omega
            rw [e]; exact heq
          · have e : 18 - (k + 1) + t = 18 - k + (t - 1) := by omega
            rw [e]; exact hmatch (t - 1) (by omega)
        · intro hlt
          have e : 18 - (k + 1) + (1 + M.lcpAux a b k) = 18 - k + M.lcpAux a b k := by omega
          rw [e]; exact hmis (by omega)
      · have hne : (M.colM (17 - k) a == M.colM (17 - k) b) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by omega, fun t ht => by omega, fun _ => ?_⟩
        have e : 18 - (k + 1) + 0 = 17 - k := by omega
        rw [e]; exact heq
  obtain ⟨hle, hmatch, hmis⟩ := haux 18 (Nat.le_refl 18)
  have hlt : M.lcp a b < 18 := by
    unfold lcp
    by_cases he : M.lcpAux a b 18 = 18
    · exfalso; apply hab; apply hinj; intro r hr
      have := hmatch r (by omega); simpa using this
    · omega
  exact ⟨hlt, fun t ht => by simpa [lcp] using hmatch t ht, by simpa [lcp] using hmis hlt⟩

/-- Exact LCS specification for distinct symbols. -/
theorem lcs_spec (M : Morph18) (hinj : ∀ a b, (∀ r < 18, M.colM r a = M.colM r b) → a = b)
    {a b : Sym} (hab : a ≠ b) :
    M.lcs a b < 18 ∧
    (∀ t < M.lcs a b, M.colM (17 - t) a = M.colM (17 - t) b) ∧
    M.colM (17 - M.lcs a b) a ≠ M.colM (17 - M.lcs a b) b := by
  have haux : ∀ k ≤ 18,
      M.lcsAux a b k ≤ k ∧
      (∀ t < M.lcsAux a b k, M.colM (k - 1 - t) a = M.colM (k - 1 - t) b) ∧
      (M.lcsAux a b k < k → M.colM (k - 1 - M.lcsAux a b k) a ≠ M.colM (k - 1 - M.lcsAux a b k) b) := by
    intro k hk
    induction k with
    | zero => simp [lcsAux]
    | succ k ih =>
      unfold lcsAux
      by_cases heq : M.colM k a = M.colM k b
      · simp only [beq_iff_eq.mpr heq, ↓reduceIte]
        obtain ⟨hle, hmatch, hmis⟩ := ih (by omega)
        refine ⟨by omega, ?_, ?_⟩
        · intro t ht
          by_cases ht0 : t = 0
          · subst ht0; simpa using heq
          · have e : k + 1 - 1 - t = k - 1 - (t - 1) := by omega
            rw [e]; exact hmatch (t - 1) (by omega)
        · intro hlt
          have e : k + 1 - 1 - (1 + M.lcsAux a b k) = k - 1 - M.lcsAux a b k := by omega
          rw [e]; exact hmis (by omega)
      · have hne : (M.colM k a == M.colM k b) = false := beq_false_of_ne heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, fun t ht => by omega, fun _ => by simpa using heq⟩
  obtain ⟨hle, hmatch, hmis⟩ := haux 18 (Nat.le_refl 18)
  have hlt : M.lcs a b < 18 := by
    unfold lcs
    by_cases he : M.lcsAux a b 18 = 18
    · exfalso; apply hab; apply hinj; intro r hr
      have := hmatch (17 - r) (by omega)
      have e : 18 - 1 - (17 - r) = r := by omega
      rw [e] at this; exact this
    · omega
  exact ⟨hlt, fun t ht => by simpa [lcs] using hmatch t ht, by simpa [lcs] using hmis hlt⟩

/-- Configuration for the exact linear boundary-potential critical exponent proof. -/
structure CEConfig where
  syncL : Nat
  ceNum : Nat
  ceDen : Nat
  D : Nat
  bL : Sym → Sym → Nat
  bR : Sym → Sym → Nat
  maxNoFull : Nat

def runLenFrom (f : Nat → Sym) (i p lim : Nat) : Nat :=
  match lim with
  | 0 => 0
  | k + 1 => if f i == f (i + p) then 1 + runLenFrom f (i + 1) p k else 0

theorem runLenFrom_spec (f : Nat → Sym) :
    ∀ lim i p,
      runLenFrom f i p lim ≤ lim ∧
      (∀ t < runLenFrom f i p lim, f (i + t) = f (i + p + t)) ∧
      (runLenFrom f i p lim < lim → f (i + runLenFrom f i p lim) ≠ f (i + p + runLenFrom f i p lim)) := by
  intro lim
  induction lim with
  | zero => intro i p; simp [runLenFrom]
  | succ k ih =>
    intro i p
    unfold runLenFrom
    by_cases heq : f i = f (i + p)
    · simp only [beq_iff_eq.mpr heq, ↓reduceIte]
      obtain ⟨hle, hmatch, hmis⟩ := ih (i + 1) p
      refine ⟨by omega, ?_, ?_⟩
      · intro t ht
        by_cases ht0 : t = 0
        · subst ht0; simpa using heq
        · have e1 : i + t = i + 1 + (t - 1) := by omega
          have e2 : i + p + t = i + 1 + p + (t - 1) := by omega
          rw [e1, e2]; exact hmatch (t - 1) (by omega)
      · intro hlt
        have e1 : i + (1 + runLenFrom f (i + 1) p k) = i + 1 + runLenFrom f (i + 1) p k := by omega
        have e2 : i + p + (1 + runLenFrom f (i + 1) p k) = i + 1 + p + runLenFrom f (i + 1) p k := by omega
        rw [e1, e2]; exact hmis (by omega)
    · have hne : (f i == f (i + p)) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, fun t ht => by omega, fun _ => by simpa using heq⟩

def ceStepOk (M : Morph18) (cfg : CEConfig) : Bool :=
  forAllSym (fun a => forAllSym (fun b =>
    a == b || (
      let lR := M.lcp a b
      let lL := M.lcs a b
      (cfg.D * lR + cfg.bR (M.colM lR a) (M.colM lR b) == 18 * cfg.bR a b) &&
      (cfg.D * lL + cfg.bL (M.colM (17 - lL) a) (M.colM (17 - lL) b) == 18 * cfg.bL a b) &&
      (cfg.bR a b > 0) &&
      forAllSym (fun c => forAllSym (fun d => c == d || lL + M.lcp c d ≤ cfg.maxNoFull)) &&
      forAllNat 18 (fun s => runLenFrom (fun t => if t < 18 then M.colM t a else M.colM (t - 18) b) s 18 (18 - s) ≤ cfg.maxNoFull))))

def ceMarginOk (cfg : CEConfig) : Bool :=
  forAllSym (fun aL => forAllSym (fun bL => forAllSym (fun aR => forAllSym (fun bR =>
    (aL == bL) || (aR == bR) || (
      cfg.ceDen * (cfg.D * cfg.maxNoFull + cfg.bL aL bL + cfg.bR aR bR) ≤
        cfg.D * (cfg.ceNum - cfg.ceDen) * 18 &&
      cfg.ceDen * (cfg.D * cfg.syncL + cfg.bL aL bL + cfg.bR aR bR) ≤
        cfg.D * (cfg.ceNum - cfg.ceDen) * 18)))))

def ceBaseSmallPOk (M : Morph18) (validPair : Sym → Sym → Bool) (cfg : CEConfig) : Bool :=
  forAllSym (fun a => forAllSym (fun b =>
    !validPair a b ||
    forAllSym (fun c =>
      !validPair b c ||
      forAllNat 18 (fun r0m1 =>
        let r0 := r0m1 + 1
        forAllNat 17 (fun pm1 =>
          let p := pm1 + 1
          let f := M.col3 a b c
          (f (r0 - 1) == f (r0 - 1 + p)) ||
          (let r := runLenFrom f r0 p cfg.syncL
           r == 0 ||
           (r < cfg.syncL &&
            cfg.ceDen * (cfg.D * r + cfg.bL (f (r0 - 1)) (f (r0 - 1 + p)) +
              cfg.bR (f (r0 + r)) (f (r0 + p + r))) ≤ cfg.D * (cfg.ceNum - cfg.ceDen) * p)))))))

def ceBasePrefixPOk (M : Morph18) (cfg : CEConfig) : Bool :=
  let a := M.colM 0 .s1
  let b := M.colM 1 .s1
  let c := M.colM 2 .s1
  let f := M.col3 a b c
  forAllNat 17 (fun pm1 =>
    let p := pm1 + 1
    let r := runLenFrom f 0 p cfg.syncL
    r == 0 ||
    (r < cfg.syncL &&
     cfg.ceDen * (cfg.D * r + cfg.bR (f r) (f (p + r))) ≤ cfg.D * (cfg.ceNum - cfg.ceDen) * p))

def ceBaseNoFull0Ok (cfg : CEConfig) : Bool :=
  forAllSym (fun aR => forAllSym (fun bR =>
    aR == bR ||
    (cfg.ceDen * (cfg.D * cfg.maxNoFull + cfg.bR aR bR) ≤ cfg.D * (cfg.ceNum - cfg.ceDen) * 18 &&
     cfg.ceDen * (cfg.D * cfg.syncL + cfg.bR aR bR) ≤ cfg.D * (cfg.ceNum - cfg.ceDen) * 18)))

def IsRepM (M : Morph18) (i p r : Nat) : Prop :=
  ∀ t < r, M.seq (i + t) = M.seq (i + p + t)

def IsMaximalRepM (M : Morph18) (i p r : Nat) : Prop :=
  M.IsRepM i p r ∧
  (i > 0 → M.seq (i - 1) ≠ M.seq (i - 1 + p)) ∧
  M.seq (i + r) ≠ M.seq (i + p + r)

theorem extend_to_maximal (M : Morph18) (L : Nat)
    (hsync : ∀ i j, (∀ t < L, M.seq (i + t) = M.seq (j + t)) → i % 18 = j % 18)
    (hinj : ∀ a b, (∀ r < 18, M.colM r a = M.colM r b) → a = b)
    {i p r : Nat} (hp : p > 0) (hrep : M.IsRepM i p r) :
    ∃ i' r', i' ≤ i ∧ i + r ≤ i' + r' ∧ M.IsMaximalRepM i' p r' := by
  have hex_mis : ∃ m ≥ r, M.seq (i + m) ≠ M.seq (i + p + m) := by
    apply Classical.byContradiction
    intro hno
    apply M.not_eventually_periodic L hsync hinj p hp (i + r)
    intro n hn
    have hnot : ¬ (M.seq (i + (n - i)) ≠ M.seq (i + p + (n - i))) := fun hne =>
      hno ⟨n - i, by omega, hne⟩
    have heq : M.seq (i + (n - i)) = M.seq (i + p + (n - i)) := Classical.byContradiction hnot
    have e1 : i + (n - i) = n := by omega
    have e2 : i + p + (n - i) = n + p := by omega
    rw [e1, e2] at heq
    exact heq.symm
  -- Find smallest m ≥ r with mismatch
  have hfindR : ∀ d, (∃ m, r ≤ m ∧ m ≤ r + d ∧ M.seq (i + m) ≠ M.seq (i + p + m)) →
      ∃ r1, r ≤ r1 ∧ M.IsRepM i p r1 ∧ M.seq (i + r1) ≠ M.seq (i + p + r1) := by
    intro d
    induction d with
    | zero =>
      intro ⟨m, h1, h2, hne⟩
      have hm : m = r := by omega
      rw [hm] at hne
      exact ⟨r, Nat.le_refl r, hrep, hne⟩
    | succ d ih =>
      intro ⟨m, h1, h2, hne⟩
      by_cases hex : ∃ m', r ≤ m' ∧ m' ≤ r + d ∧ M.seq (i + m') ≠ M.seq (i + p + m')
      · exact ih hex
      · have hm : m = r + d + 1 := by
          by_cases hle : m ≤ r + d
          · exact False.elim (hex ⟨m, h1, hle, hne⟩)
          · omega
        rw [hm] at hne
        refine ⟨r + d + 1, by omega, ?_, hne⟩
        intro t ht
        by_cases htr : t < r
        · exact hrep t htr
        · apply Classical.byContradiction
          intro hne'
          exact hex ⟨t, by omega, by omega, hne'⟩
  obtain ⟨m0, hm0_ge, hm0_ne⟩ := hex_mis
  obtain ⟨r1, hr1_ge, hrep1, hmisR⟩ := hfindR (m0 - r) ⟨m0, hm0_ge, by omega, hm0_ne⟩
  -- Walk left to find left-maximal i' ≤ i
  have hleft : ∀ j rj, M.IsRepM j p rj → M.seq (j + rj) ≠ M.seq (j + p + rj) →
      ∃ i' r', i' ≤ j ∧ j + rj = i' + r' ∧ M.IsMaximalRepM i' p r' := by
    intro j
    induction j with
    | zero =>
      intro rj hrepj hmisj
      exact ⟨0, rj, Nat.le_refl 0, rfl, hrepj, fun h => by omega, hmisj⟩
    | succ j ih =>
      intro rj hrepj hmisj
      by_cases heq : M.seq j = M.seq (j + p)
      · have hrep' : M.IsRepM j p (rj + 1) := by
          intro t ht
          cases t with
          | zero => simpa using heq
          | succ t =>
            have e1 : j + (t + 1) = j + 1 + t := by omega
            have e2 : j + p + (t + 1) = j + 1 + p + t := by omega
            rw [e1, e2]; exact hrepj t (by omega)
        have hmis' : M.seq (j + (rj + 1)) ≠ M.seq (j + p + (rj + 1)) := by
          have e1 : j + (rj + 1) = j + 1 + rj := by omega
          have e2 : j + p + (rj + 1) = j + 1 + p + rj := by omega
          rw [e1, e2]; exact hmisj
        obtain ⟨i', r', hi', hsum, hmax⟩ := ih (rj + 1) hrep' hmis'
        exact ⟨i', r', by omega, by omega, hmax⟩
      · exact ⟨j + 1, rj, Nat.le_refl _, rfl, hrepj, fun _ => by simpa using heq, hmisj⟩
  obtain ⟨i', r', hi', hsum, hmax⟩ := hleft i r1 hrep1 hmisR
  exact ⟨i', r', hi', by omega, hmax⟩

/-- **Generic Critical Exponent Upper Bound Theorem:**
    Proves `ceDen * (p + r) < ceNum * p` for EVERY repetition `(i, p, r)` of `M.seq`,
    via strong induction on `p` with the exact scaling boundary potential! -/
theorem ce_upper (M : Morph18) (validPair : Sym → Sym → Bool) (cfg : CEConfig)
    (hce : cfg.ceDen < cfg.ceNum) (hL_le : cfg.syncL ≤ 18)
    (hsync_b : M.syncBool validPair cfg.syncL = true)
    (hvp : ∀ i, validPair (M.seq i) (M.seq (i + 1)) = true)
    (hinj : ∀ a b, (∀ r < 18, M.colM r a = M.colM r b) → a = b)
    (hstep : M.ceStepOk cfg = true)
    (hmargin : ceMarginOk cfg = true)
    (hmargin0 : ceBaseNoFull0Ok cfg = true)
    (hbase : M.ceBaseSmallPOk validPair cfg = true)
    (hpref : M.ceBasePrefixPOk cfg = true) :
    ∀ {i p r : Nat}, p > 0 → M.IsRepM i p r → cfg.ceDen * (p + r) < cfg.ceNum * p := by
  have hsync : ∀ i j, (∀ t < cfg.syncL, M.seq (i + t) = M.seq (j + t)) → i % 18 = j % 18 :=
    fun _ _ h => M.sync_of_bool validPair cfg.syncL hL_le hsync_b hvp h
  -- Extract step properties for distinct symbols a ≠ b
  have hstep_ab : ∀ {a b : Sym}, a ≠ b →
      cfg.D * M.lcp a b + cfg.bR (M.colM (M.lcp a b) a) (M.colM (M.lcp a b) b) = 18 * cfg.bR a b ∧
      cfg.D * M.lcs a b + cfg.bL (M.colM (17 - M.lcs a b) a) (M.colM (17 - M.lcs a b) b) = 18 * cfg.bL a b ∧
      cfg.bR a b > 0 ∧
      (∀ c d, c ≠ d → M.lcs a b + M.lcp c d ≤ cfg.maxNoFull) ∧
      (∀ s < 18, runLenFrom (fun t => if t < 18 then M.colM t a else M.colM (t - 18) b) s 18 (18 - s) ≤ cfg.maxNoFull) := by
    intro a b hab
    have h := forAllSym_spec (forAllSym_spec hstep a) b
    have hne : (a == b) = false := beq_false_of_ne hab
    simp only [hne, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, ?_, fun s hs =>
      of_decide_eq_true (forAllNat_spec h.2 s hs)⟩
    intro c d hcd
    have hcd' := forAllSym_spec (forAllSym_spec h.1.2 c) d
    have hnecd : (c == d) = false := beq_false_of_ne hcd
    simp only [hnecd, Bool.false_or, decide_eq_true_eq] at hcd'
    exact hcd'
  have hmarg : ∀ {aL bL aR bR : Sym}, aL ≠ bL → aR ≠ bR →
      cfg.ceDen * (cfg.D * cfg.maxNoFull + cfg.bL aL bL + cfg.bR aR bR) ≤ cfg.D * (cfg.ceNum - cfg.ceDen) * 18 ∧
      cfg.ceDen * (cfg.D * cfg.syncL + cfg.bL aL bL + cfg.bR aR bR) ≤ cfg.D * (cfg.ceNum - cfg.ceDen) * 18 := by
    intro aL bL aR bR h1 h2
    have h := forAllSym_spec (forAllSym_spec (forAllSym_spec (forAllSym_spec hmargin aL) bL) aR) bR
    have hn1 : (aL == bL) = false := beq_false_of_ne h1
    have hn2 : (aR == bR) = false := beq_false_of_ne h2
    simp only [hn1, hn2, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  have hmarg0 : ∀ {aR bR : Sym}, aR ≠ bR →
      cfg.ceDen * (cfg.D * cfg.maxNoFull + cfg.bR aR bR) ≤ cfg.D * (cfg.ceNum - cfg.ceDen) * 18 ∧
      cfg.ceDen * (cfg.D * cfg.syncL + cfg.bR aR bR) ≤ cfg.D * (cfg.ceNum - cfg.ceDen) * 18 := by
    intro aR bR h2
    have h := forAllSym_spec (forAllSym_spec hmargin0 aR) bR
    have hn2 : (aR == bR) = false := beq_false_of_ne h2
    simp only [hn2, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  -- Prove the potential invariant for ALL maximal repetitions by strong induction on p!
  have hpot : ∀ p > 0, ∀ i r, r ≥ 1 → M.IsMaximalRepM i p r →
      cfg.ceDen * (cfg.D * r + (if i > 0 then cfg.bL (M.seq (i - 1)) (M.seq (i - 1 + p)) else 0) +
        cfg.bR (M.seq (i + r)) (M.seq (i + p + r))) ≤ cfg.D * (cfg.ceNum - cfg.ceDen) * p := by
    intro p
    induction p using Nat.strongRecOn with
    | ind p ih =>
      intro hp i r hr hmax
      obtain ⟨hrep, hmisL, hmisR⟩ := hmax
      by_cases hp18 : p < 18
      · -- Base Case: 1 ≤ p ≤ 17
        have hr_lt : r < cfg.syncL := by
          by_cases hge : r ≥ cfg.syncL
          · have hm := hsync i (i + p) (fun t ht => hrep t (by omega))
            omega
          · omega
        by_cases hi0 : i = 0
        · subst hi0
          simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero, Nat.zero_add]
          have h := forAllNat_spec hpref (p - 1) (by omega)
          have hpm1 : p - 1 + 1 = p := by omega
          simp only [hpm1] at h
          let f := M.col3 (M.colM 0 .s1) (M.colM 1 .s1) (M.colM 2 .s1)
          have hf_eq : ∀ t < 54, M.seq t = f t := by
            intro t ht
            have hs0 : M.seq 0 = M.colM 0 .s1 := by rw [M.seq_eq_small 0 (by omega)]; simp [seqSmall, M.colM_0_s1]
            have hs1 : M.seq 1 = M.colM 1 .s1 := by rw [M.seq_eq_small 1 (by omega)]; simp [seqSmall, M.colM_0_s1]
            have hs2 : M.seq 2 = M.colM 2 .s1 := by rw [M.seq_eq_small 2 (by omega)]; simp [seqSmall, M.colM_0_s1]
            have h3 := M.seq_threeBlock 0 t ht
            simpa [f, hs0, hs1, hs2] using h3
          obtain ⟨hle, hrmatch, hrmis⟩ := runLenFrom_spec f cfg.syncL 0 p
          have hrl_eq : runLenFrom f 0 p cfg.syncL = r := by
            by_cases hlt : runLenFrom f 0 p cfg.syncL < r
            · exfalso
              have hm := hrmis (by omega)
              simp only [Nat.zero_add] at hm
              rw [← hf_eq _ (by omega), ← hf_eq _ (by omega)] at hm
              exact hm (by simpa using hrep _ hlt)
            · by_cases hgt : r < runLenFrom f 0 p cfg.syncL
              · exfalso
                have hm := hrmatch r hgt
                simp only [Nat.zero_add] at hm
                rw [← hf_eq _ (by omega), ← hf_eq _ (by omega)] at hm
                exact hmisR (by simpa using hm)
              · omega
          have hne0 : (runLenFrom f 0 p cfg.syncL == 0) = false := beq_false_of_ne (by omega)
          simp only [f] at hrl_eq hne0
          simp only [hne0, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
          rw [hrl_eq] at h
          rw [hf_eq r (by omega), hf_eq (p + r) (by omega)]
          exact h.2
        · have hi_pos : i > 0 := by omega
          simp only [hi_pos, ↓reduceIte]
          let q := (i - 1) / 18
          let r0 := (i - 1) % 18 + 1
          have h := forAllSym_spec (forAllSym_spec hbase (M.seq q)) (M.seq (q + 1))
          simp only [hvp q, Bool.not_true, Bool.false_or] at h
          have h2 := forAllSym_spec h (M.seq (q + 2))
          simp only [hvp (q + 1), Bool.not_true, Bool.false_or] at h2
          have h3 := forAllNat_spec (forAllNat_spec h2 ((i - 1) % 18) (Nat.mod_lt _ (by omega)))
            (p - 1) (by omega)
          have hpm1 : p - 1 + 1 = p := by omega
          simp only [hpm1] at h3
          let f := M.col3 (M.seq q) (M.seq (q + 1)) (M.seq (q + 2))
          have hf_eq : ∀ k < 54, M.seq (18 * q + k) = f k := fun k hk => M.seq_threeBlock q k hk
          have heq_m1 : i - 1 = 18 * q + (r0 - 1) := by omega
          have heq_i : i = 18 * q + r0 := by omega
          have hneL : (f (r0 - 1) == f (r0 - 1 + p)) = false := by
            apply beq_false_of_ne
            rw [← hf_eq (r0 - 1) (by omega), ← hf_eq (r0 - 1 + p) (by omega)]
            have e1 : 18 * q + (r0 - 1) = i - 1 := by omega
            have e2 : 18 * q + (r0 - 1 + p) = i - 1 + p := by omega
            rw [e1, e2]; exact hmisL hi_pos
          obtain ⟨hle, hrmatch, hrmis⟩ := runLenFrom_spec f cfg.syncL r0 p
          have hrl_eq : runLenFrom f r0 p cfg.syncL = r := by
            by_cases hlt : runLenFrom f r0 p cfg.syncL < r
            · exfalso
              have hm := hrmis (by omega)
              rw [← hf_eq _ (by omega), ← hf_eq _ (by omega)] at hm
              have e1 : 18 * q + (r0 + runLenFrom f r0 p cfg.syncL) = i + runLenFrom f r0 p cfg.syncL := by omega
              have e2 : 18 * q + (r0 + p + runLenFrom f r0 p cfg.syncL) = i + p + runLenFrom f r0 p cfg.syncL := by omega
              rw [e1, e2] at hm
              exact hm (hrep _ hlt)
            · by_cases hgt : r < runLenFrom f r0 p cfg.syncL
              · exfalso
                have hm := hrmatch r hgt
                rw [← hf_eq _ (by omega), ← hf_eq _ (by omega)] at hm
                have e1 : 18 * q + (r0 + r) = i + r := by omega
                have e2 : 18 * q + (r0 + p + r) = i + p + r := by omega
                rw [e1, e2] at hm
                exact hmisR hm
              · omega
          have hne0 : (runLenFrom f r0 p cfg.syncL == 0) = false := beq_false_of_ne (by omega)
          dsimp only [f, r0] at hneL hrl_eq hne0
          simp only [hneL, hne0, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h3
          rw [hrl_eq] at h3
          have eL2 : i - 1 + p = 18 * q + (r0 - 1 + p) := by omega
          have eL1 : i - 1 = 18 * q + (r0 - 1) := by omega
          have eR1 : i + r = 18 * q + (r0 + r) := by omega
          have eR2 : i + p + r = 18 * q + (r0 + p + r) := by omega
          rw [eL2, eL1, eR1, eR2, hf_eq _ (by omega), hf_eq _ (by omega), hf_eq _ (by omega), hf_eq _ (by omega)]
          exact h3.2
      · -- Case p ≥ 18
        by_cases hdiv : 18 ∣ p
        · -- Subcase p = 18 * p' (p' ≥ 1)
          obtain ⟨p', rfl⟩ := hdiv
          have hp' : p' ≥ 1 := by omega
          let q0 := (i + 17) / 18
          let q1 := (i + r) / 18
          by_cases hfull : q0 < q1
          · -- At least one full 18-block [18 * q0, 18 * q1) inside [i, i + r)!
            have hrep' : M.IsRepM q0 p' (q1 - q0) := by
              intro t ht
              apply hinj
              intro d hd
              have hlt : 18 * (q0 + t) + d - i < r := by omega
              have hm := hrep (18 * (q0 + t) + d - i) hlt
              have e1 : i + (18 * (q0 + t) + d - i) = 18 * (q0 + t) + d := by omega
              have e2 : i + 18 * p' + (18 * (q0 + t) + d - i) = 18 * (q0 + p' + t) + d := by omega
              rw [e1, e2, M.seq_18 _ d hd, M.seq_18 _ d hd] at hm
              exact hm
            -- Right boundary: M.seq q1 ≠ M.seq (q1 + p') and i + r = 18 * q1 + lcp
            have hmisR' : M.seq q1 ≠ M.seq (q1 + p') := by
              intro heq
              have hblock : ∀ d < 18, M.seq (18 * q1 + d) = M.seq (18 * (q1 + p') + d) := by
                intro d hd; rw [M.seq_18 _ d hd, M.seq_18 _ d hd, heq]
              have hd_lt : (i + r) % 18 < 18 := Nat.mod_lt _ (by omega)
              have h := hblock ((i + r) % 18) hd_lt
              have e1 : 18 * q1 + (i + r) % 18 = i + r := by omega
              have e2 : 18 * (q1 + p') + (i + r) % 18 = i + 18 * p' + r := by omega
              rw [e1, e2] at h
              exact hmisR h
            obtain ⟨hlcp_lt, hlcp_m, hlcp_ne⟩ := M.lcp_spec hinj hmisR'
            have hremR : (i + r) % 18 = M.lcp (M.seq q1) (M.seq (q1 + p')) := by
              by_cases hlt : (i + r) % 18 < M.lcp (M.seq q1) (M.seq (q1 + p'))
              · exfalso
                have hm := hlcp_m ((i + r) % 18) hlt
                rw [← M.seq_18 q1 _ (by omega), ← M.seq_18 (q1 + p') _ (by omega)] at hm
                have e1 : 18 * q1 + (i + r) % 18 = i + r := by omega
                have e2 : 18 * (q1 + p') + (i + r) % 18 = i + 18 * p' + r := by omega
                rw [e1, e2] at hm
                exact hmisR hm
              · by_cases hgt : M.lcp (M.seq q1) (M.seq (q1 + p')) < (i + r) % 18
                · exfalso
                  have hm := hrep (18 * q1 + M.lcp (M.seq q1) (M.seq (q1 + p')) - i) (by omega)
                  have e1 : i + (18 * q1 + M.lcp (M.seq q1) (M.seq (q1 + p')) - i) =
                      18 * q1 + M.lcp (M.seq q1) (M.seq (q1 + p')) := by omega
                  have e2 : i + 18 * p' + (18 * q1 + M.lcp (M.seq q1) (M.seq (q1 + p')) - i) =
                      18 * (q1 + p') + M.lcp (M.seq q1) (M.seq (q1 + p')) := by omega
                  rw [e1, e2, M.seq_18 _ _ hlcp_lt, M.seq_18 _ _ hlcp_lt] at hm
                  exact hlcp_ne hm
                · omega
            have hR_pair1 : M.seq (i + r) = M.colM (M.lcp (M.seq q1) (M.seq (q1 + p'))) (M.seq q1) := by
              have e : i + r = 18 * q1 + (i + r) % 18 := by omega
              rw [e, hremR, M.seq_18 _ _ hlcp_lt]
            have hR_pair2 : M.seq (i + 18 * p' + r) =
                M.colM (M.lcp (M.seq q1) (M.seq (q1 + p'))) (M.seq (q1 + p')) := by
              have e : i + 18 * p' + r = 18 * (q1 + p') + (i + r) % 18 := by omega
              rw [e, hremR, M.seq_18 _ _ hlcp_lt]
            have hstepR := (hstep_ab hmisR').1
            -- Left boundary: split on q0 = 0 vs q0 > 0
            by_cases hq0 : q0 = 0
            · have hi0 : i = 0 := by omega
              subst hi0
              have hmax' : M.IsMaximalRepM 0 p' (q1 - 0) :=
                ⟨by simpa [hq0] using hrep', fun h => by omega, by simpa [Nat.add_comm] using hmisR'⟩
              have hih := ih p' (by omega) hp' 0 (q1 - 0) (by omega) hmax'
              simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.sub_zero] at hih hR_pair1 hR_pair2 ⊢
              rw [Nat.add_comm p' q1] at hih
              rw [hR_pair1, hR_pair2]
              have hr_eq : r = 18 * q1 + M.lcp (M.seq q1) (M.seq (q1 + p')) := by omega
              have hscale : cfg.D * r + cfg.bR (M.colM (M.lcp (M.seq q1) (M.seq (q1 + p'))) (M.seq q1))
                    (M.colM (M.lcp (M.seq q1) (M.seq (q1 + p'))) (M.seq (q1 + p'))) =
                  18 * (cfg.D * q1 + cfg.bR (M.seq q1) (M.seq (q1 + p'))) := by
                rw [hr_eq, Nat.mul_add, Nat.add_assoc, hstepR, Nat.mul_add]
                congr 1; rw [← Nat.mul_assoc, Nat.mul_comm cfg.D 18, Nat.mul_assoc]
              rw [hscale]
              calc cfg.ceDen * (18 * (cfg.D * q1 + cfg.bR (M.seq q1) (M.seq (q1 + p'))))
                  = 18 * (cfg.ceDen * (cfg.D * q1 + cfg.bR (M.seq q1) (M.seq (q1 + p')))) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm cfg.ceDen 18, Nat.mul_assoc]
                _ ≤ 18 * (cfg.D * (cfg.ceNum - cfg.ceDen) * p') := Nat.mul_le_mul_left 18 hih
                _ = cfg.D * (cfg.ceNum - cfg.ceDen) * (18 * p') := by
                    rw [← Nat.mul_assoc, Nat.mul_comm 18, Nat.mul_assoc]
            · have hq0_pos : q0 > 0 := by omega
              have hmisL' : M.seq (q0 - 1) ≠ M.seq (q0 - 1 + p') := by
                intro heq
                by_cases hi_pos : i > 0
                · have h := M.seq_18 (q0 - 1) ((i - 1) % 18) (Nat.mod_lt _ (by omega))
                  have h2 := M.seq_18 (q0 - 1 + p') ((i - 1) % 18) (Nat.mod_lt _ (by omega))
                  have e1 : 18 * (q0 - 1) + (i - 1) % 18 = i - 1 := by omega
                  have e2 : 18 * (q0 - 1 + p') + (i - 1) % 18 = i - 1 + 18 * p' := by omega
                  rw [e1] at h; rw [e2] at h2
                  exact hmisL hi_pos (by rw [h, h2, heq])
                · omega
              obtain ⟨hlcs_lt, hlcs_m, hlcs_ne⟩ := M.lcs_spec hinj hmisL'
              have hremL : 18 * q0 - i = M.lcs (M.seq (q0 - 1)) (M.seq (q0 - 1 + p')) := by
                by_cases hlt : 18 * q0 - i < M.lcs (M.seq (q0 - 1)) (M.seq (q0 - 1 + p'))
                · exfalso
                  have hi_pos : i > 0 := by omega
                  have hm := hlcs_m (18 * q0 - i) hlt
                  rw [← M.seq_18 (q0 - 1) _ (by omega), ← M.seq_18 (q0 - 1 + p') _ (by omega)] at hm
                  have e1 : 18 * (q0 - 1) + (17 - (18 * q0 - i)) = i - 1 := by omega
                  have e2 : 18 * (q0 - 1 + p') + (17 - (18 * q0 - i)) = i - 1 + 18 * p' := by omega
                  rw [e1, e2] at hm
                  exact hmisL hi_pos hm
                · by_cases hgt : M.lcs (M.seq (q0 - 1)) (M.seq (q0 - 1 + p')) < 18 * q0 - i
                  · exfalso
                    let d := 17 - M.lcs (M.seq (q0 - 1)) (M.seq (q0 - 1 + p'))
                    have hm := hrep (18 * (q0 - 1) + d - i) (by omega)
                    have e1 : i + (18 * (q0 - 1) + d - i) = 18 * (q0 - 1) + d := by omega
                    have e2 : i + 18 * p' + (18 * (q0 - 1) + d - i) = 18 * (q0 - 1 + p') + d := by omega
                    rw [e1, e2, M.seq_18 _ _ (by omega), M.seq_18 _ _ (by omega)] at hm
                    exact hlcs_ne hm
                  · omega
              have hi_pos : i > 0 := by omega
              simp only [hi_pos, ↓reduceIte]
              have hL_pair1 : M.seq (i - 1) =
                  M.colM (17 - M.lcs (M.seq (q0 - 1)) (M.seq (q0 - 1 + p'))) (M.seq (q0 - 1)) := by
                have e : i - 1 = 18 * (q0 - 1) + (17 - M.lcs (M.seq (q0 - 1)) (M.seq (q0 - 1 + p'))) := by omega
                rw [e, M.seq_18 _ _ (by omega)]
              have hL_pair2 : M.seq (i - 1 + 18 * p') =
                  M.colM (17 - M.lcs (M.seq (q0 - 1)) (M.seq (q0 - 1 + p'))) (M.seq (q0 - 1 + p')) := by
                have e : i - 1 + 18 * p' = 18 * (q0 - 1 + p') + (17 - M.lcs (M.seq (q0 - 1)) (M.seq (q0 - 1 + p'))) := by omega
                rw [e, M.seq_18 _ _ (by omega)]
              have hstepL := (hstep_ab hmisL').2.1
              have hmax' : M.IsMaximalRepM q0 p' (q1 - q0) := by
                refine ⟨hrep', fun _ => hmisL', ?_⟩
                have e1 : q0 + (q1 - q0) = q1 := by omega
                have e2 : q0 + p' + (q1 - q0) = q1 + p' := by omega
                rw [e1, e2]; exact hmisR'
              have hih := ih p' (by omega) hp' q0 (q1 - q0) (by omega) hmax'
              simp only [hq0_pos, ↓reduceIte] at hih
              have e1 : q0 + (q1 - q0) = q1 := by omega
              have e2 : q0 + p' + (q1 - q0) = q1 + p' := by omega
              rw [e1, e2] at hih
              rw [hL_pair1, hL_pair2, hR_pair1, hR_pair2]
              have hr_eq : r = 18 * (q1 - q0) + M.lcs (M.seq (q0 - 1)) (M.seq (q0 - 1 + p')) +
                  M.lcp (M.seq q1) (M.seq (q1 + p')) := by omega
              have hscale : cfg.D * r +
                    cfg.bL (M.colM (17 - M.lcs (M.seq (q0 - 1)) (M.seq (q0 - 1 + p'))) (M.seq (q0 - 1)))
                      (M.colM (17 - M.lcs (M.seq (q0 - 1)) (M.seq (q0 - 1 + p'))) (M.seq (q0 - 1 + p'))) +
                    cfg.bR (M.colM (M.lcp (M.seq q1) (M.seq (q1 + p'))) (M.seq q1))
                      (M.colM (M.lcp (M.seq q1) (M.seq (q1 + p'))) (M.seq (q1 + p'))) =
                  18 * (cfg.D * (q1 - q0) + cfg.bL (M.seq (q0 - 1)) (M.seq (q0 - 1 + p')) +
                    cfg.bR (M.seq q1) (M.seq (q1 + p'))) := by
                rw [hr_eq, Nat.mul_add, Nat.mul_add]
                have h18d : cfg.D * (18 * (q1 - q0)) = 18 * (cfg.D * (q1 - q0)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm cfg.D 18, Nat.mul_assoc]
                rw [h18d]
                omega
              rw [hscale]
              calc cfg.ceDen * (18 * (cfg.D * (q1 - q0) + cfg.bL (M.seq (q0 - 1)) (M.seq (q0 - 1 + p')) +
                      cfg.bR (M.seq q1) (M.seq (q1 + p'))))
                  = 18 * (cfg.ceDen * (cfg.D * (q1 - q0) + cfg.bL (M.seq (q0 - 1)) (M.seq (q0 - 1 + p')) +
                      cfg.bR (M.seq q1) (M.seq (q1 + p')))) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm cfg.ceDen 18, Nat.mul_assoc]
                _ ≤ 18 * (cfg.D * (cfg.ceNum - cfg.ceDen) * p') := Nat.mul_le_mul_left 18 hih
                _ = cfg.D * (cfg.ceNum - cfg.ceDen) * (18 * p') := by
                    rw [← Nat.mul_assoc, Nat.mul_comm 18, Nat.mul_assoc]
          · -- No full 18-block inside [i, i + r) ⇒ r ≤ cfg.maxNoFull!
            have hr_le : r ≤ cfg.maxNoFull := by
              let q := i / 18
              by_cases hsame : i + r ≤ 18 * (q + 1)
              · -- Entirely inside block q
                have hqne : M.seq q ≠ M.seq (q + p') := by
                  intro heq
                  have hblock : ∀ d < 18, M.seq (18 * q + d) = M.seq (18 * (q + p') + d) := by
                    intro d hd; rw [M.seq_18 _ d hd, M.seq_18 _ d hd, heq]
                  by_cases hiq : i = 18 * q
                  · have hlt : i + r < 18 * (q + 1) := by omega
                    have hm := hblock ((i + r) % 18) (Nat.mod_lt _ (by omega))
                    have e1 : 18 * q + (i + r) % 18 = i + r := by omega
                    have e2 : 18 * (q + p') + (i + r) % 18 = i + 18 * p' + r := by omega
                    rw [e1, e2] at hm; exact hmisR hm
                  · have hi_pos : i > 0 := by omega
                    have hm := hblock ((i - 1) % 18) (Nat.mod_lt _ (by omega))
                    have e1 : 18 * q + (i - 1) % 18 = i - 1 := by omega
                    have e2 : 18 * (q + p') + (i - 1) % 18 = i - 1 + 18 * p' := by omega
                    rw [e1, e2] at hm; exact hmisL hi_pos hm
                have hbound := (hstep_ab hqne).2.2.2.2 (i % 18) (Nat.mod_lt i (by omega))
                let f := fun t => if t < 18 then M.colM t (M.seq q) else M.colM (t - 18) (M.seq (q + p'))
                obtain ⟨_, _, hrmis⟩ := runLenFrom_spec f (18 - i % 18) (i % 18) 18
                by_cases hlt : runLenFrom f (i % 18) 18 (18 - i % 18) < r
                · exfalso
                  have hm := hrmis (by omega)
                  have ht1 : i % 18 + runLenFrom f (i % 18) 18 (18 - i % 18) < 18 := by omega
                  have ht2 : ¬ (i % 18 + 18 + runLenFrom f (i % 18) 18 (18 - i % 18) < 18) := by omega
                  dsimp only [f] at hm
                  have hite1 : (if i % 18 + runLenFrom f (i % 18) 18 (18 - i % 18) < 18 then
                      M.colM (i % 18 + runLenFrom f (i % 18) 18 (18 - i % 18)) (M.seq q)
                    else M.colM (i % 18 + runLenFrom f (i % 18) 18 (18 - i % 18) - 18) (M.seq (q + p'))) =
                      M.colM (i % 18 + runLenFrom f (i % 18) 18 (18 - i % 18)) (M.seq q) := by
                    split
                    · rfl
                    · omega
                  have hite2 : (if i % 18 + 18 + runLenFrom f (i % 18) 18 (18 - i % 18) < 18 then
                      M.colM (i % 18 + 18 + runLenFrom f (i % 18) 18 (18 - i % 18)) (M.seq q)
                    else M.colM (i % 18 + 18 + runLenFrom f (i % 18) 18 (18 - i % 18) - 18) (M.seq (q + p'))) =
                      M.colM (i % 18 + 18 + runLenFrom f (i % 18) 18 (18 - i % 18) - 18) (M.seq (q + p')) := by
                    split
                    · omega
                    · rfl
                  dsimp only [f] at hite1 hite2
                  rw [hite1, hite2] at hm
                  have esub : i % 18 + 18 + runLenFrom f (i % 18) 18 (18 - i % 18) - 18 =
                      i % 18 + runLenFrom f (i % 18) 18 (18 - i % 18) := by omega
                  rw [esub, ← M.seq_18 q _ ht1, ← M.seq_18 (q + p') _ ht1] at hm
                  have e1 : 18 * q + (i % 18 + runLenFrom f (i % 18) 18 (18 - i % 18)) =
                      i + runLenFrom f (i % 18) 18 (18 - i % 18) := by omega
                  have e2 : 18 * (q + p') + (i % 18 + runLenFrom f (i % 18) 18 (18 - i % 18)) =
                      i + 18 * p' + runLenFrom f (i % 18) 18 (18 - i % 18) := by omega
                  rw [e1, e2] at hm
                  exact hm (hrep _ hlt)
                · dsimp only [f] at hlt; omega
              · -- Crosses boundary 18 * (q + 1)
                have hqne0 : M.seq q ≠ M.seq (q + p') := by
                  intro heq
                  have hi_pos : i > 0 := by omega
                  have h := M.seq_18 q ((i - 1) % 18) (Nat.mod_lt _ (by omega))
                  have h2 := M.seq_18 (q + p') ((i - 1) % 18) (Nat.mod_lt _ (by omega))
                  have e1 : 18 * q + (i - 1) % 18 = i - 1 := by omega
                  have e2 : 18 * (q + p') + (i - 1) % 18 = i - 1 + 18 * p' := by omega
                  rw [e1] at h; rw [e2] at h2
                  exact hmisL hi_pos (by rw [h, h2, heq])
                have hqne1 : M.seq (q + 1) ≠ M.seq (q + 1 + p') := by
                  intro heq
                  have h := M.seq_18 (q + 1) ((i + r) % 18) (Nat.mod_lt _ (by omega))
                  have h2 := M.seq_18 (q + 1 + p') ((i + r) % 18) (Nat.mod_lt _ (by omega))
                  have e1 : 18 * (q + 1) + (i + r) % 18 = i + r := by omega
                  have e2 : 18 * (q + 1 + p') + (i + r) % 18 = i + 18 * p' + r := by omega
                  rw [e1] at h; rw [e2] at h2
                  exact hmisR (by rw [h, h2, heq])
                obtain ⟨hlcs_lt, _, hlcs_ne⟩ := M.lcs_spec hinj hqne0
                obtain ⟨hlcp_lt, _, hlcp_ne⟩ := M.lcp_spec hinj hqne1
                have hL_le : 18 * (q + 1) - i ≤ M.lcs (M.seq q) (M.seq (q + p')) := by
                  by_cases hgt : M.lcs (M.seq q) (M.seq (q + p')) < 18 * (q + 1) - i
                  · exfalso
                    let d := 17 - M.lcs (M.seq q) (M.seq (q + p'))
                    have hm := hrep (18 * q + d - i) (by omega)
                    have e1 : i + (18 * q + d - i) = 18 * q + d := by omega
                    have e2 : i + 18 * p' + (18 * q + d - i) = 18 * (q + p') + d := by omega
                    rw [e1, e2, M.seq_18 _ _ (by omega), M.seq_18 _ _ (by omega)] at hm
                    exact hlcs_ne hm
                  · omega
                have hR_le : i + r - 18 * (q + 1) ≤ M.lcp (M.seq (q + 1)) (M.seq (q + 1 + p')) := by
                  by_cases hgt : M.lcp (M.seq (q + 1)) (M.seq (q + 1 + p')) < i + r - 18 * (q + 1)
                  · exfalso
                    let d := M.lcp (M.seq (q + 1)) (M.seq (q + 1 + p'))
                    have hm := hrep (18 * (q + 1) + d - i) (by omega)
                    have e1 : i + (18 * (q + 1) + d - i) = 18 * (q + 1) + d := by omega
                    have e2 : i + 18 * p' + (18 * (q + 1) + d - i) = 18 * (q + 1 + p') + d := by omega
                    rw [e1, e2, M.seq_18 _ _ (by omega), M.seq_18 _ _ (by omega)] at hm
                    exact hlcp_ne hm
                  · omega
                have hcross : M.lcs (M.seq q) (M.seq (q + p')) + M.lcp (M.seq (q + 1)) (M.seq (q + 1 + p')) ≤ cfg.maxNoFull :=
                  (hstep_ab hqne0).2.2.2.1 (M.seq (q + 1)) (M.seq (q + 1 + p')) hqne1
                omega
            -- Apply margin bound (since p = 18 * p' ≥ 18)
            have h18_le : cfg.D * (cfg.ceNum - cfg.ceDen) * 18 ≤ cfg.D * (cfg.ceNum - cfg.ceDen) * (18 * p') := by
              rw [← Nat.mul_assoc]
              calc cfg.D * (cfg.ceNum - cfg.ceDen) * 18
                  = cfg.D * (cfg.ceNum - cfg.ceDen) * 18 * 1 := (Nat.mul_one _).symm
                _ ≤ cfg.D * (cfg.ceNum - cfg.ceDen) * 18 * p' := Nat.mul_le_mul_left _ hp'
            by_cases hi_pos : i > 0
            · simp only [hi_pos, ↓reduceIte]
              have hm := (hmarg (hmisL hi_pos) hmisR).1
              have hmono : cfg.D * r ≤ cfg.D * cfg.maxNoFull := Nat.mul_le_mul_left cfg.D hr_le
              have hle1 : cfg.ceDen * (cfg.D * r + cfg.bL (M.seq (i - 1)) (M.seq (i - 1 + 18 * p')) +
                  cfg.bR (M.seq (i + r)) (M.seq (i + 18 * p' + r))) ≤
                  cfg.ceDen * (cfg.D * cfg.maxNoFull + cfg.bL (M.seq (i - 1)) (M.seq (i - 1 + 18 * p')) +
                  cfg.bR (M.seq (i + r)) (M.seq (i + 18 * p' + r))) :=
                Nat.mul_le_mul_left _ (by omega)
              omega
            · simp only [hi_pos, ↓reduceIte, Nat.add_zero]
              have hm := (hmarg0 hmisR).1
              have hmono : cfg.D * r ≤ cfg.D * cfg.maxNoFull := Nat.mul_le_mul_left cfg.D hr_le
              have hle1 : cfg.ceDen * (cfg.D * r + cfg.bR (M.seq (i + r)) (M.seq (i + 18 * p' + r))) ≤
                  cfg.ceDen * (cfg.D * cfg.maxNoFull + cfg.bR (M.seq (i + r)) (M.seq (i + 18 * p' + r))) :=
                Nat.mul_le_mul_left _ (by omega)
              omega
        · -- Subcase p ≥ 18 and 18 ∤ p ⇒ r < syncL ≤ syncL, apply margin bound!
          have hr_lt : r ≤ cfg.syncL := by
            by_cases hge : r ≥ cfg.syncL
            · have hm := hsync i (i + p) (fun t ht => hrep t (by omega))
              exact False.elim (hdiv ⟨p / 18, by omega⟩)
            · omega
          have h18_le : cfg.D * (cfg.ceNum - cfg.ceDen) * 18 ≤ cfg.D * (cfg.ceNum - cfg.ceDen) * p :=
            Nat.mul_le_mul_left _ (by omega)
          by_cases hi_pos : i > 0
          · simp only [hi_pos, ↓reduceIte]
            have hm := (hmarg (hmisL hi_pos) hmisR).2
            have hmono : cfg.D * r ≤ cfg.D * cfg.syncL := Nat.mul_le_mul_left cfg.D hr_lt
            have hle1 : cfg.ceDen * (cfg.D * r + cfg.bL (M.seq (i - 1)) (M.seq (i - 1 + p)) +
                cfg.bR (M.seq (i + r)) (M.seq (i + p + r))) ≤
                cfg.ceDen * (cfg.D * cfg.syncL + cfg.bL (M.seq (i - 1)) (M.seq (i - 1 + p)) +
                cfg.bR (M.seq (i + r)) (M.seq (i + p + r))) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          · simp only [hi_pos, ↓reduceIte, Nat.add_zero]
            have hm := (hmarg0 hmisR).2
            have hmono : cfg.D * r ≤ cfg.D * cfg.syncL := Nat.mul_le_mul_left cfg.D hr_lt
            have hle1 : cfg.ceDen * (cfg.D * r + cfg.bR (M.seq (i + r)) (M.seq (i + p + r))) ≤
                cfg.ceDen * (cfg.D * cfg.syncL + cfg.bR (M.seq (i + r)) (M.seq (i + p + r))) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
  -- Conclude strict bound for any repetition (i, p, r)
  intro i p r hp hrep
  by_cases hce0 : cfg.ceDen = 0
  · rw [hce0]; simp only [Nat.zero_mul]; exact Nat.mul_pos (by omega) hp
  · by_cases hr0 : r = 0
    · subst hr0; simp only [Nat.add_zero]; exact Nat.mul_lt_mul_of_pos_right hce hp
    · obtain ⟨i', r', hi', hsum, hmax⟩ := M.extend_to_maximal cfg.syncL hsync hinj hp hrep
      have hr'_ge : r' ≥ r := by omega
      have hp_bound := hpot p hp i' r' (by omega) hmax
      have hbR_pos : cfg.bR (M.seq (i' + r')) (M.seq (i' + p + r')) > 0 := (hstep_ab hmax.2.2).2.2.1
      have hstrict : cfg.ceDen * (cfg.D * r') < cfg.D * (cfg.ceNum - cfg.ceDen) * p := by
        have hpos_term : cfg.ceDen * cfg.bR (M.seq (i' + r')) (M.seq (i' + p + r')) > 0 :=
          Nat.mul_pos (by omega) hbR_pos
        rw [Nat.mul_add, Nat.mul_add] at hp_bound
        omega
      -- Cancel D > 0!
      have hlt_r : cfg.ceDen * r' < (cfg.ceNum - cfg.ceDen) * p := by
        have h1 : cfg.D * (cfg.ceDen * r') < cfg.D * ((cfg.ceNum - cfg.ceDen) * p) := by
          calc cfg.D * (cfg.ceDen * r') = cfg.ceDen * (cfg.D * r') := by
                rw [← Nat.mul_assoc, Nat.mul_comm cfg.D, Nat.mul_assoc]
            _ < cfg.D * (cfg.ceNum - cfg.ceDen) * p := hstrict
            _ = cfg.D * ((cfg.ceNum - cfg.ceDen) * p) := Nat.mul_assoc _ _ _
        exact Nat.lt_of_mul_lt_mul_left h1
      have hle_r : cfg.ceDen * r ≤ cfg.ceDen * r' := Nat.mul_le_mul_left _ hr'_ge
      have hsub : (cfg.ceNum - cfg.ceDen) * p + cfg.ceDen * p = cfg.ceNum * p := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_add]
      omega

/-- Generic lifting lemma for tightness: lifting a repetition `(i, p, r)` with boundary pairs
    `(aL, bL)` and `(aR, bR)` extends it to period `18 * p`, run `18 * r + lcs + lcp`,
    with the exact next boundary pairs! -/
theorem lift_rep (M : Morph18) (hinj : ∀ a b, (∀ r < 18, M.colM r a = M.colM r b) → a = b)
    {i p r : Nat} (hi : i > 0) (hrep : M.IsRepM i p r)
    {aL bL aR bR : Sym} (hLne : aL ≠ bL) (hRne : aR ≠ bR)
    (hL1 : M.seq (i - 1) = aL) (hL2 : M.seq (i - 1 + p) = bL)
    (hR1 : M.seq (i + r) = aR) (hR2 : M.seq (i + p + r) = bR) :
    let lL := M.lcs aL bL
    let lR := M.lcp aR bR
    let i' := 18 * i - lL
    let r' := 18 * r + lL + lR
    i' > 0 ∧ M.IsRepM i' (18 * p) r' ∧
    M.seq (i' - 1) = M.colM (17 - lL) aL ∧
    M.seq (i' - 1 + 18 * p) = M.colM (17 - lL) bL ∧
    M.seq (i' + r') = M.colM lR aR ∧
    M.seq (i' + 18 * p + r') = M.colM lR bR := by
  obtain ⟨hlL_lt, hlL_m, _⟩ := M.lcs_spec hinj hLne
  obtain ⟨hlR_lt, hlR_m, _⟩ := M.lcp_spec hinj hRne
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases h1 : t < M.lcs aL bL
    · have e1 : 18 * i - M.lcs aL bL + t = 18 * (i - 1) + (17 - (M.lcs aL bL - 1 - t)) := by omega
      have e2 : 18 * i - M.lcs aL bL + 18 * p + t = 18 * (i - 1 + p) + (17 - (M.lcs aL bL - 1 - t)) := by omega
      rw [e1, e2, M.seq_18 _ _ (by omega), M.seq_18 _ _ (by omega), hL1, hL2]
      exact hlL_m (M.lcs aL bL - 1 - t) (by omega)
    · by_cases h2 : t < M.lcs aL bL + 18 * r
      · let k := (t - M.lcs aL bL) / 18
        let d := (t - M.lcs aL bL) % 18
        have e1 : 18 * i - M.lcs aL bL + t = 18 * (i + k) + d := by omega
        have e2 : 18 * i - M.lcs aL bL + 18 * p + t = 18 * (i + p + k) + d := by omega
        rw [e1, e2, M.seq_18 _ d (by omega), M.seq_18 _ d (by omega), hrep k (by omega)]
      · let d := t - (M.lcs aL bL + 18 * r)
        have e1 : 18 * i - M.lcs aL bL + t = 18 * (i + r) + d := by omega
        have e2 : 18 * i - M.lcs aL bL + 18 * p + t = 18 * (i + p + r) + d := by omega
        rw [e1, e2, M.seq_18 _ d (by omega), M.seq_18 _ d (by omega), hR1, hR2]
        exact hlR_m d (by omega)
  · have e : 18 * i - M.lcs aL bL - 1 = 18 * (i - 1) + (17 - M.lcs aL bL) := by omega
    rw [e, M.seq_18 _ _ (by omega), hL1]
  · have e : 18 * i - M.lcs aL bL - 1 + 18 * p = 18 * (i - 1 + p) + (17 - M.lcs aL bL) := by omega
    rw [e, M.seq_18 _ _ (by omega), hL2]
  · have e : 18 * i - M.lcs aL bL + (18 * r + M.lcs aL bL + M.lcp aR bR) = 18 * (i + r) + M.lcp aR bR := by omega
    rw [e, M.seq_18 _ _ hlR_lt, hR1]
  · have e : 18 * i - M.lcs aL bL + 18 * p + (18 * r + M.lcs aL bL + M.lcp aR bR) =
        18 * (i + p + r) + M.lcp aR bR := by omega
    rw [e, M.seq_18 _ _ hlR_lt, hR2]

/-- Helper: `18^k > k` for all `k : Nat`. -/
theorem pow18_gt (k : Nat) : 18 ^ k > k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Helper: `324^k > k` for all `k : Nat`. -/
theorem pow324_gt (k : Nat) : 324 ^ k > k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Generalized 1-step tightness lemma allowing arbitrary initial `(i0, p0, r0)` in `good`:
    approaches `(17 * (p0 + r0) + add) / (17 * p0)` arbitrarily closely! -/
theorem ce_tight_const_gen (M : Morph18) (hinj : ∀ a b, (∀ r < 18, M.colM r a = M.colM r b) → a = b)
    (good : Sym × Sym × Sym × Sym → Bool) (add : Nat)
    (hclosed : forAllSym (fun aL => forAllSym (fun bL => forAllSym (fun aR => forAllSym (fun bR =>
      !good (aL, bL, aR, bR) ||
      (aL != bL && aR != bR &&
       M.lcs aL bL + M.lcp aR bR == add &&
       good (M.colM (17 - M.lcs aL bL) aL, M.colM (17 - M.lcs aL bL) bL,
             M.colM (M.lcp aR bR) aR, M.colM (M.lcp aR bR) bR)))))) = true)
    {i0 p0 r0 : Nat} (hi0 : i0 > 0) (hp0 : p0 > 0) (hrep0 : M.IsRepM i0 p0 r0)
    (hgood0 : good (M.seq (i0 - 1), M.seq (i0 - 1 + p0), M.seq (i0 + r0), M.seq (i0 + p0 + r0)) = true) :
    ∀ a b, b > 0 → (17 * p0) * a < (17 * (p0 + r0) + add) * b →
      ∃ i p r, p > 0 ∧ M.IsRepM i p r ∧ a * p < b * (p + r) := by
  have hfam : ∀ k, ∃ i r, i > 0 ∧ M.IsRepM i (p0 * 18 ^ k) r ∧
      17 * (p0 * 18 ^ k + r) + add = (17 * (p0 + r0) + add) * 18 ^ k ∧
      good (M.seq (i - 1), M.seq (i - 1 + p0 * 18 ^ k), M.seq (i + r), M.seq (i + p0 * 18 ^ k + r)) = true := by
    intro k
    induction k with
    | zero =>
      refine ⟨i0, r0, hi0, by simpa using hrep0, by simp, by simpa using hgood0⟩
    | succ k ih =>
      obtain ⟨i, r, hi, hrep, heq, hg⟩ := ih
      let aL := M.seq (i - 1)
      let bL := M.seq (i - 1 + p0 * 18 ^ k)
      let aR := M.seq (i + r)
      let bR := M.seq (i + p0 * 18 ^ k + r)
      have hst := forAllSym_spec (forAllSym_spec (forAllSym_spec (forAllSym_spec hclosed aL) bL) aR) bR
      dsimp only [aL, bL, aR, bR] at hst
      simp only [hg, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hst
      obtain ⟨⟨⟨hLne, hRne⟩, hadd⟩, hnext⟩ := hst
      obtain ⟨hi', hrep', hL1', hL2', hR1', hR2'⟩ :=
        M.lift_rep hinj hi hrep hLne hRne rfl rfl rfl rfl
      have hp : 18 * (p0 * 18 ^ k) = p0 * 18 ^ (k + 1) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 18 p0, Nat.mul_assoc, Nat.mul_comm 18]
      rw [hp] at hrep' hL2' hR2'
      refine ⟨18 * i - M.lcs aL bL, 18 * r + M.lcs aL bL + M.lcp aR bR, hi', hrep', ?_, ?_⟩
      · have hr_eq : 18 * r + M.lcs aL bL + M.lcp aR bR = 18 * r + add := by
          dsimp only [aL, bL, aR, bR]; omega
        rw [hr_eq, ← hp]
        have h1 : 17 * (18 * (p0 * 18 ^ k) + (18 * r + add)) + add =
            18 * (17 * (p0 * 18 ^ k + r) + add) := by omega
        rw [h1, heq, Nat.pow_succ, Nat.mul_comm 18, Nat.mul_assoc]
      · rw [hL1', hL2', hR1', hR2']; exact hnext
  intro a b hb hlt
  let k := add * b
  obtain ⟨i, r, _, hrep, heq, _⟩ := hfam k
  have hp_pos : p0 * 18 ^ k > 0 := Nat.mul_pos hp0 (by have := pow18_gt k; omega)
  refine ⟨i, p0 * 18 ^ k, r, hp_pos, hrep, ?_⟩
  have h18_gt : 18 ^ k > add * b := pow18_gt (add * b)
  have h1 : 17 * (a * (p0 * 18 ^ k)) < 17 * (b * (p0 * 18 ^ k + r)) := by
    calc 17 * (a * (p0 * 18 ^ k))
        = (17 * p0 * a) * 18 ^ k := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
          congr 1; rw [Nat.mul_assoc, Nat.mul_comm a p0, ← Nat.mul_assoc]
      _ ≤ ((17 * (p0 + r0) + add) * b - 1) * 18 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = (17 * (p0 + r0) + add) * b * 18 ^ k - 18 ^ k := by rw [Nat.sub_mul, Nat.one_mul]
      _ < (17 * (p0 + r0) + add) * b * 18 ^ k - add * b := by
        have hpos : (17 * (p0 + r0) + add) * b * 18 ^ k ≥ 18 ^ k := by
          have : (17 * (p0 + r0) + add) * b ≥ 1 := by omega
          calc 18 ^ k = 1 * 18 ^ k := (Nat.one_mul _).symm
            _ ≤ (17 * (p0 + r0) + add) * b * 18 ^ k := Nat.mul_le_mul_right _ this
        omega
      _ = b * ((17 * (p0 + r0) + add) * 18 ^ k - add) := by
        rw [Nat.mul_sub, Nat.mul_comm add b]
        congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (17 * (p0 + r0) + add), Nat.mul_assoc]
      _ = b * (17 * (p0 * 18 ^ k + r)) := by congr 1; omega
      _ = 17 * (b * (p0 * 18 ^ k + r)) := by rw [← Nat.mul_assoc, Nat.mul_comm b 17, Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_left h1

/-- Specialized 1-step tightness lemma for `(p0, r0) = (1, 1)` (wrapper around `ce_tight_const_gen`). -/
theorem ce_tight_const (M : Morph18) (hinj : ∀ a b, (∀ r < 18, M.colM r a = M.colM r b) → a = b)
    (good : Sym × Sym × Sym × Sym → Bool) (add : Nat)
    (hclosed : forAllSym (fun aL => forAllSym (fun bL => forAllSym (fun aR => forAllSym (fun bR =>
      !good (aL, bL, aR, bR) ||
      (aL != bL && aR != bR &&
       M.lcs aL bL + M.lcp aR bR == add &&
       good (M.colM (17 - M.lcs aL bL) aL, M.colM (17 - M.lcs aL bL) bL,
             M.colM (M.lcp aR bR) aR, M.colM (M.lcp aR bR) bR)))))) = true)
    {i0 : Nat} (hi0 : i0 > 0) (hrep0 : M.IsRepM i0 1 1)
    (hgood0 : good (M.seq (i0 - 1), M.seq i0, M.seq (i0 + 1), M.seq (i0 + 2)) = true) :
    ∀ a b, b > 0 → 17 * a < (34 + add) * b →
      ∃ i p r, p > 0 ∧ M.IsRepM i p r ∧ a * p < b * (p + r) := by
  have hg : good (M.seq (i0 - 1), M.seq (i0 - 1 + 1), M.seq (i0 + 1), M.seq (i0 + 1 + 1)) = true := by
    have e1 : i0 - 1 + 1 = i0 := by omega
    have e2 : i0 + 1 + 1 = i0 + 2 := by omega
    rw [e1, e2]; exact hgood0
  have h := M.ce_tight_const_gen hinj good add hclosed hi0 (by omega) hrep0 hg
  intro a b hb hlt
  exact h a b hb (by omega)

/-- Period-2 lifting tightness with a closed state set `good` (handles 4-cycles with period-2 additions):
    approaches `(323 * (p0 + r0) + 18 * add1 + add2) / (323 * p0)` arbitrarily closely! -/
theorem ce_tight_period2_set (M : Morph18) (hinj : ∀ a b, (∀ r < 18, M.colM r a = M.colM r b) → a = b)
    (good : Sym × Sym × Sym × Sym → Bool) (add1 add2 : Nat)
    (hclosed : forAllSym (fun aL => forAllSym (fun bL => forAllSym (fun aR => forAllSym (fun bR =>
      !good (aL, bL, aR, bR) ||
      (let lL1 := M.lcs aL bL; let lR1 := M.lcp aR bR
       let aL1 := M.colM (17 - lL1) aL; let bL1 := M.colM (17 - lL1) bL
       let aR1 := M.colM lR1 aR; let bR1 := M.colM lR1 bR
       let lL2 := M.lcs aL1 bL1; let lR2 := M.lcp aR1 bR1
       aL != bL && aR != bR && aL1 != bL1 && aR1 != bR1 &&
       lL1 + lR1 == add1 && lL2 + lR2 == add2 &&
       good (M.colM (17 - lL2) aL1, M.colM (17 - lL2) bL1,
             M.colM lR2 aR1, M.colM lR2 bR1)))))) = true)
    {i0 p0 r0 : Nat} (hi0 : i0 > 0) (hp0 : p0 > 0) (hrep0 : M.IsRepM i0 p0 r0)
    (hgood0 : good (M.seq (i0 - 1), M.seq (i0 - 1 + p0), M.seq (i0 + r0), M.seq (i0 + p0 + r0)) = true) :
    ∀ a b, b > 0 → (323 * p0) * a < (323 * (p0 + r0) + (18 * add1 + add2)) * b →
      ∃ i p r, p > 0 ∧ M.IsRepM i p r ∧ a * p < b * (p + r) := by
  let C := 18 * add1 + add2
  have hfam : ∀ k, ∃ i r, i > 0 ∧ M.IsRepM i (p0 * 324 ^ k) r ∧
      323 * (p0 * 324 ^ k + r) + C = (323 * (p0 + r0) + C) * 324 ^ k ∧
      good (M.seq (i - 1), M.seq (i - 1 + p0 * 324 ^ k), M.seq (i + r), M.seq (i + p0 * 324 ^ k + r)) = true := by
    intro k
    induction k with
    | zero =>
      refine ⟨i0, r0, hi0, by simpa using hrep0, by simp, by simpa using hgood0⟩
    | succ k ih =>
      obtain ⟨i, r, hi, hrep, heq, hg⟩ := ih
      let aL := M.seq (i - 1)
      let bL := M.seq (i - 1 + p0 * 324 ^ k)
      let aR := M.seq (i + r)
      let bR := M.seq (i + p0 * 324 ^ k + r)
      have hst := forAllSym_spec (forAllSym_spec (forAllSym_spec (forAllSym_spec hclosed aL) bL) aR) bR
      dsimp only [aL, bL, aR, bR] at hst
      simp only [hg, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hst
      obtain ⟨⟨⟨⟨⟨⟨hLne0, hRne0⟩, hLne1⟩, hRne1⟩, hadd1⟩, hadd2⟩, hnext⟩ := hst
      obtain ⟨i1_pos, hrep1, h1a, h2a, h3a, h4a⟩ := M.lift_rep hinj hi hrep hLne0 hRne0 rfl rfl rfl rfl
      obtain ⟨i2_pos, hrep2, h1b, h2b, h3b, h4b⟩ := M.lift_rep hinj i1_pos hrep1 hLne1 hRne1 h1a h2a h3a h4a
      have hp : 18 * (18 * (p0 * 324 ^ k)) = p0 * 324 ^ (k + 1) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc, show 18 * 18 = 324 from rfl,
            Nat.mul_comm 324 p0, Nat.mul_assoc, Nat.mul_comm 324]
      rw [hp] at hrep2 h2b h4b
      refine ⟨_, _, i2_pos, hrep2, ?_, ?_⟩
      · have hr2 : 18 * (18 * r + M.lcs aL bL + M.lcp aR bR) +
            M.lcs (M.colM (17 - M.lcs aL bL) aL) (M.colM (17 - M.lcs aL bL) bL) +
            M.lcp (M.colM (M.lcp aR bR) aR) (M.colM (M.lcp aR bR) bR) = 324 * r + C := by
          dsimp only [aL, bL, aR, bR, C]; omega
        rw [hr2]
        have hpow : p0 * 324 ^ (k + 1) = 324 * (p0 * 324 ^ k) := by
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (p0 * 324 ^ k) 324]
        rw [hpow]
        have h1 : 323 * (324 * (p0 * 324 ^ k) + (324 * r + C)) + C =
            324 * (323 * (p0 * 324 ^ k + r) + C) := by omega
        rw [h1, heq, Nat.pow_succ, Nat.mul_comm 324, Nat.mul_assoc]
      · rw [h1b, h2b, h3b, h4b]; exact hnext
  intro a b hb hlt
  let k := C * b
  obtain ⟨i, r, _, hrep, heq, _⟩ := hfam k
  have hp_pos : p0 * 324 ^ k > 0 := Nat.mul_pos hp0 (by have := pow324_gt k; omega)
  refine ⟨i, p0 * 324 ^ k, r, hp_pos, hrep, ?_⟩
  have h324_gt : 324 ^ k > C * b := pow324_gt (C * b)
  have h1 : 323 * (a * (p0 * 324 ^ k)) < 323 * (b * (p0 * 324 ^ k + r)) := by
    calc 323 * (a * (p0 * 324 ^ k))
        = (323 * p0 * a) * 324 ^ k := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
          congr 1; rw [Nat.mul_assoc, Nat.mul_comm a p0, ← Nat.mul_assoc]
      _ ≤ ((323 * (p0 + r0) + C) * b - 1) * 324 ^ k := Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
      _ = (323 * (p0 + r0) + C) * b * 324 ^ k - 324 ^ k := by rw [Nat.sub_mul, Nat.one_mul]
      _ < (323 * (p0 + r0) + C) * b * 324 ^ k - C * b := by
        have hpos : (323 * (p0 + r0) + C) * b * 324 ^ k ≥ 324 ^ k := by
          have : (323 * (p0 + r0) + C) * b ≥ 1 := by dsimp only [C]; omega
          calc 324 ^ k = 1 * 324 ^ k := (Nat.one_mul _).symm
            _ ≤ (323 * (p0 + r0) + C) * b * 324 ^ k := Nat.mul_le_mul_right _ this
        omega
      _ = b * ((323 * (p0 + r0) + C) * 324 ^ k - C) := by
        rw [Nat.mul_sub, Nat.mul_comm C b]
        congr 1; rw [← Nat.mul_assoc, Nat.mul_comm (323 * (p0 + r0) + C), Nat.mul_assoc]
      _ = b * (323 * (p0 * 324 ^ k + r)) := by congr 1; omega
      _ = 323 * (b * (p0 * 324 ^ k + r)) := by rw [← Nat.mul_assoc, Nat.mul_comm b 323, Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_left h1

/-- Singleton period-2 lifting tightness lemma (wrapper around `ce_tight_period2_set`). -/
theorem ce_tight_period2 (M : Morph18) (hinj : ∀ a b, (∀ r < 18, M.colM r a = M.colM r b) → a = b)
    {i0 p0 r0 add1 add2 : Nat} (hi0 : i0 > 0) (hp0 : p0 > 0) (hrep0 : M.IsRepM i0 p0 r0)
    {aL bL aR bR : Sym}
    (hL1 : M.seq (i0 - 1) = aL) (hL2 : M.seq (i0 - 1 + p0) = bL)
    (hR1 : M.seq (i0 + r0) = aR) (hR2 : M.seq (i0 + p0 + r0) = bR)
    (hcyc :
      let lL1 := M.lcs aL bL; let lR1 := M.lcp aR bR
      let aL1 := M.colM (17 - lL1) aL; let bL1 := M.colM (17 - lL1) bL
      let aR1 := M.colM lR1 aR; let bR1 := M.colM lR1 bR
      let lL2 := M.lcs aL1 bL1; let lR2 := M.lcp aR1 bR1
      (aL != bL && aR != bR && aL1 != bL1 && aR1 != bR1 &&
       lL1 + lR1 == add1 && lL2 + lR2 == add2 &&
       M.colM (17 - lL2) aL1 == aL && M.colM (17 - lL2) bL1 == bL &&
       M.colM lR2 aR1 == aR && M.colM lR2 bR1 == bR) = true) :
    ∀ a b, b > 0 → (323 * p0) * a < (323 * (p0 + r0) + (18 * add1 + add2)) * b →
      ∃ i p r, p > 0 ∧ M.IsRepM i p r ∧ a * p < b * (p + r) := by
  let good : Sym × Sym × Sym × Sym → Bool := fun st => st == (aL, bL, aR, bR)
  have hcl : forAllSym (fun x1 => forAllSym (fun x2 => forAllSym (fun x3 => forAllSym (fun x4 =>
      !good (x1, x2, x3, x4) ||
      (let lL1 := M.lcs x1 x2; let lR1 := M.lcp x3 x4
       let aL1 := M.colM (17 - lL1) x1; let bL1 := M.colM (17 - lL1) x2
       let aR1 := M.colM lR1 x3; let bR1 := M.colM lR1 x4
       let lL2 := M.lcs aL1 bL1; let lR2 := M.lcp aR1 bR1
       x1 != x2 && x3 != x4 && aL1 != bL1 && aR1 != bR1 &&
       lL1 + lR1 == add1 && lL2 + lR2 == add2 &&
       good (M.colM (17 - lL2) aL1, M.colM (17 - lL2) bL1,
             M.colM lR2 aR1, M.colM lR2 bR1)))))) = true := by
    have hpt : ∀ x1 x2 x3 x4,
        (!good (x1, x2, x3, x4) ||
        (let lL1 := M.lcs x1 x2; let lR1 := M.lcp x3 x4
         let aL1 := M.colM (17 - lL1) x1; let bL1 := M.colM (17 - lL1) x2
         let aR1 := M.colM lR1 x3; let bR1 := M.colM lR1 x4
         let lL2 := M.lcs aL1 bL1; let lR2 := M.lcp aR1 bR1
         x1 != x2 && x3 != x4 && aL1 != bL1 && aR1 != bR1 &&
         lL1 + lR1 == add1 && lL2 + lR2 == add2 &&
         good (M.colM (17 - lL2) aL1, M.colM (17 - lL2) bL1,
               M.colM lR2 aR1, M.colM lR2 bR1))) = true := by
      intro x1 x2 x3 x4
      by_cases heq : (x1, x2, x3, x4) = (aL, bL, aR, bR)
      · rcases Prod.mk.inj heq with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        simp only [good, beq_self_eq_true, Bool.not_true, Bool.false_or]
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcyc ⊢
        rcases hcyc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
        exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, by simp [h7, h8, h9, h10]⟩
      · have hng : good (x1, x2, x3, x4) = false := beq_false_of_ne heq
        simp [hng]
    have hfor : ∀ p : Sym → Bool, (∀ x, p x = true) → forAllSym p = true :=
      fun p h => by simp [forAllSym, h]
    exact hfor _ fun x1 => hfor _ fun x2 => hfor _ fun x3 => hfor _ fun x4 => hpt x1 x2 x3 x4
  have hgood0 : good (M.seq (i0 - 1), M.seq (i0 - 1 + p0), M.seq (i0 + r0), M.seq (i0 + p0 + r0)) = true := by
    simp [good, hL1, hL2, hR1, hR2]
  exact M.ce_tight_period2_set hinj good add1 add2 hcl hi0 hp0 hrep0 hgood0

/-- Three blocks plus constant `1, 2, 3` at indices `54, 55, 56` (when columns 0, 1, 2 are constant `1, 2, 3`). -/
def col3plus (M : Morph18) (a b c : Sym) (k : Nat) : Sym :=
  if k < 54 then M.col3 a b c k
  else if k = 54 then .s1
  else if k = 55 then .s2
  else .s3

theorem seq_threeBlockPlus (M : Morph18)
    (hcol0 : ∀ a, M.colM 0 a = .s1) (hcol1 : ∀ a, M.colM 1 a = .s2) (hcol2 : ∀ a, M.colM 2 a = .s3)
    (q k : Nat) (hk : k < 57) :
    M.seq (18 * q + k) = M.col3plus (M.seq q) (M.seq (q + 1)) (M.seq (q + 2)) k := by
  unfold col3plus
  by_cases h54 : k < 54
  · simp [h54, M.seq_threeBlock q k h54]
  · simp only [h54, ↓reduceIte]
    have hrem : k = 54 ∨ k = 55 ∨ k = 56 := by omega
    rcases hrem with rfl | rfl | rfl
    · have e : 18 * q + 54 = 18 * (q + 3) + 0 := by omega
      rw [e, M.seq_18 (q + 3) 0 (by omega), hcol0]; rfl
    · have e : 18 * q + 55 = 18 * (q + 3) + 1 := by omega
      rw [e, M.seq_18 (q + 3) 1 (by omega), hcol1]; rfl
    · have e : 18 * q + 56 = 18 * (q + 3) + 2 := by omega
      rw [e, M.seq_18 (q + 3) 2 (by omega), hcol2]; rfl

/-- Generic palindrome non-occurrence theorem for any `Morph18` with constant columns `0,1,2 = 1,2,3`:
    if no palindrome of length `L0 ≤ 40` occurs in `M.col3plus` over `validTriple`, then
    NO palindrome of length `≥ L0` with the same parity as `L0` occurs anywhere in `M.seq`! -/
def isPalInCol3PlusM (M : Morph18) (a b c : Sym) (r L : Nat) : Bool :=
  forAllNat (L / 2) (fun t => M.col3plus a b c (r + (L - 1 - t)) == M.col3plus a b c (r + t))

def noPalLenBool (M : Morph18) (validTriple : Sym → Sym → Sym → Bool) (L0 : Nat) : Bool :=
  forAllSym (fun a => forAllSym (fun b => forAllSym (fun c =>
    !validTriple a b c || forAllNat 18 (fun r => !M.isPalInCol3PlusM a b c r L0))))

theorem no_pal_of_bool (M : Morph18)
    (hcol0 : ∀ a, M.colM 0 a = .s1) (hcol1 : ∀ a, M.colM 1 a = .s2) (hcol2 : ∀ a, M.colM 2 a = .s3)
    (validTriple : Sym → Sym → Sym → Bool)
    (hvt : ∀ q, validTriple (M.seq q) (M.seq (q + 1)) (M.seq (q + 2)) = true)
    (L0 : Nat) (hL0_le : L0 ≤ 40)
    (hchk : M.noPalLenBool validTriple L0 = true)
    {w : List Sym} (hw : ∃ i, ∀ t (ht : t < w.length), M.seq (i + t) = w[t])
    (hpal : IsPalindrome w) (hlen : w.length ≥ L0) (hpar : w.length % 2 = L0 % 2) : False := by
  obtain ⟨i, hi⟩ := hw
  let d := (w.length - L0) / 2
  have h2d : 2 * d + L0 = w.length := by omega
  let j := i + d
  have hcent : ∀ t < L0, M.seq (j + (L0 - 1 - t)) = M.seq (j + t) := by
    intro t ht
    have e1 : j + (L0 - 1 - t) = i + (d + (L0 - 1 - t)) := by omega
    have e2 : j + t = i + (d + t) := by omega
    rw [e1, e2, hi (d + (L0 - 1 - t)) (by omega), hi (d + t) (by omega)]
    have hget := congrArg (fun l => l[d + t]?) hpal
    rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
        List.getElem?_eq_getElem (by omega), List.getElem_reverse] at hget
    have hidx : w.length - 1 - (d + t) = d + (L0 - 1 - t) := by omega
    simp only [hidx] at hget
    exact Option.some.inj hget
  have h1 := forAllSym_spec (forAllSym_spec (forAllSym_spec hchk
    (M.seq (j / 18))) (M.seq (j / 18 + 1))) (M.seq (j / 18 + 2))
  simp only [hvt (j / 18), Bool.not_true, Bool.false_or] at h1
  have h2 := forAllNat_spec h1 (j % 18) (Nat.mod_lt j (by omega))
  have hpalL0 : M.isPalInCol3PlusM (M.seq (j / 18)) (M.seq (j / 18 + 1)) (M.seq (j / 18 + 2)) (j % 18) L0 = true := by
    unfold isPalInCol3PlusM
    suffices ∀ m ≤ L0 / 2, forAllNat m (fun t =>
        M.col3plus (M.seq (j / 18)) (M.seq (j / 18 + 1)) (M.seq (j / 18 + 2)) (j % 18 + (L0 - 1 - t)) ==
        M.col3plus (M.seq (j / 18)) (M.seq (j / 18 + 1)) (M.seq (j / 18 + 2)) (j % 18 + t)) = true from
      this (L0 / 2) (Nat.le_refl _)
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      simp only [forAllNat, Bool.and_eq_true, beq_iff_eq]
      refine ⟨ihm (by omega), ?_⟩
      have hc := hcent m (by omega)
      have hjmod : j % 18 < 18 := Nat.mod_lt j (by omega)
      have hsL : M.seq (j + (L0 - 1 - m)) =
          M.col3plus (M.seq (j / 18)) (M.seq (j / 18 + 1)) (M.seq (j / 18 + 2)) (j % 18 + (L0 - 1 - m)) := by
        have e : j + (L0 - 1 - m) = 18 * (j / 18) + (j % 18 + (L0 - 1 - m)) := by omega
        rw [e]; exact M.seq_threeBlockPlus hcol0 hcol1 hcol2 _ _ (by omega)
      have hsR : M.seq (j + m) =
          M.col3plus (M.seq (j / 18)) (M.seq (j / 18 + 1)) (M.seq (j / 18 + 2)) (j % 18 + m) := by
        have e : j + m = 18 * (j / 18) + (j % 18 + m) := by omega
        rw [e]; exact M.seq_threeBlockPlus hcol0 hcol1 hcol2 _ _ (by omega)
      rw [hsL, hsR] at hc
      exact hc
  simp [hpalL0] at h2

end Morph18

/-! ### Section 8: Classification of All Six Letter Assignments -/

inductive Assign where
  | ABC | ACB | BAC | BCA | CAB | CBA
  deriving DecidableEq, Repr

def Assign.all : List Assign := [.ABC, .ACB, .BAC, .BCA, .CAB, .CBA]

/-- The permutation of `{A, B, C}` (indexed by `Sym`) associated to each assignment. -/
def permA : Assign → Sym → Sym
  | .ABC, x => x
  | .ACB, .s1 => .s1 | .ACB, .s2 => .s3 | .ACB, .s3 => .s2
  | .BAC, .s1 => .s2 | .BAC, .s2 => .s1 | .BAC, .s3 => .s3
  | .BCA, .s1 => .s2 | .BCA, .s2 => .s3 | .BCA, .s3 => .s1
  | .CAB, .s1 => .s3 | .CAB, .s2 => .s1 | .CAB, .s3 => .s2
  | .CBA, .s1 => .s3 | .CBA, .s2 => .s2 | .CBA, .s3 => .s1

def invPermA : Assign → Sym → Sym
  | .ABC, x => x
  | .ACB, .s1 => .s1 | .ACB, .s2 => .s3 | .ACB, .s3 => .s2
  | .BAC, .s1 => .s2 | .BAC, .s2 => .s1 | .BAC, .s3 => .s3
  | .BCA, .s1 => .s3 | .BCA, .s2 => .s1 | .BCA, .s3 => .s2
  | .CAB, .s1 => .s2 | .CAB, .s2 => .s3 | .CAB, .s3 => .s1
  | .CBA, .s1 => .s3 | .CBA, .s2 => .s2 | .CBA, .s3 => .s1

theorem permA_inv (a : Assign) (x : Sym) : permA a (invPermA a x) = x := by
  cases a <;> cases x <;> rfl

theorem invPermA_perm (a : Assign) (x : Sym) : invPermA a (permA a x) = x := by
  cases a <;> cases x <;> rfl

theorem permA_injective (a : Assign) {x y : Sym} (h : permA a x = permA a y) : x = y := by
  have := congrArg (invPermA a) h
  simpa [invPermA_perm] using this

def dualA : Assign → Assign
  | .ABC => .ABC | .CBA => .CBA
  | .ACB => .BAC | .BAC => .ACB
  | .BCA => .CAB | .CAB => .BCA

def morphA (a : Assign) : Morph18 where
  colM r x := col r (permA a x)
  colM_mod r x := by simp [col]
  colM_0_s1 := by cases a <;> rfl

theorem morphA_ABC_eq (n : Nat) : (morphA .ABC).seq n = seq n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [(morphA .ABC).seq_div_mod n, seq_div_mod n]
    by_cases h0 : n < 18
    · have hd : n / 18 = 0 := Nat.div_eq_of_lt h0
      rw [hd]
      have h1 : (morphA .ABC).seq 0 = .s1 := by unfold Morph18.seq; simp [morphA, col]
      rw [h1, seq_0]; rfl
    · have hlt : n / 18 < n := Nat.div_lt_self (by omega) (by omega)
      rw [ih (n / 18) hlt]; rfl

theorem morphA_col_injective (a : Assign) (x y : Sym)
    (h : ∀ r < 18, (morphA a).colM r x = (morphA a).colM r y) : x = y :=
  permA_injective a (col_injective h)

/-- Every assignment has exact mod-18 synchronization length 7 (zero extra `decide` — reuses `sync7_bool`!). -/
theorem assign_sync_7 (a : Assign) {i j : Nat}
    (heq : ∀ t < 7, (morphA a).seq (i + t) = (morphA a).seq (j + t)) : i % 18 = j % 18 := by
  have hok := forAllNat_spec (forAllNat_spec
    (forAllSym_spec (forAllSym_spec (forAllSym_spec (forAllSym_spec sync7_bool
      (permA a ((morphA a).seq (i / 18)))) (permA a ((morphA a).seq (i / 18 + 1))))
      (permA a ((morphA a).seq (j / 18)))) (permA a ((morphA a).seq (j / 18 + 1))))
    (i % 18) (Nat.mod_lt i (by omega))) (j % 18) (Nat.mod_lt j (by omega))
  have hm : ∀ t < 7,
      col2 (permA a ((morphA a).seq (i / 18))) (permA a ((morphA a).seq (i / 18 + 1))) (i % 18 + t) =
      col2 (permA a ((morphA a).seq (j / 18))) (permA a ((morphA a).seq (j / 18 + 1))) (j % 18 + t) := by
    intro t ht
    have h1 := (morphA a).seq_twoBlock_add i t (by omega)
    have h2 := (morphA a).seq_twoBlock_add j t (by omega)
    have he := heq t ht
    rw [h1, h2] at he
    simpa [Morph18.col2, col2, morphA] using he
  have h0 := hm 0 (by omega); have h1 := hm 1 (by omega); have h2 := hm 2 (by omega)
  have h3 := hm 3 (by omega); have h4 := hm 4 (by omega); have h5 := hm 5 (by omega)
  have h6 := hm 6 (by omega)
  unfold sync7PairOk at hok
  simp only [Nat.add_zero] at h0
  simp [h0, h1, h2, h3, h4, h5, h6] at hok
  exact hok

/-- Length 6 is NEVER sufficient for mod-18 synchronization in any of the 6 assignments
    (so exact synchronization length is 7 for ALL 6 assignments). -/
theorem assign_sync_6_not_enough (a : Assign) :
    ∃ i j, (∀ t < 6, (morphA a).seq (i + t) = (morphA a).seq (j + t)) ∧ i % 18 ≠ j % 18 := by
  let q1 := (invPermA a .s1).toNat
  let q2 := (invPermA a .s3).toNat
  refine ⟨18 * q1 + 3, 18 * q2 + 12, ?_, by omega⟩
  intro t ht
  have h1 : (morphA a).seq q1 = invPermA a .s1 := by
    rw [(morphA a).seq_eq_small q1 (by cases a <;> decide)]
    cases a <;> decide
  have h2 : (morphA a).seq q2 = invPermA a .s3 := by
    rw [(morphA a).seq_eq_small q2 (by cases a <;> decide)]
    cases a <;> decide
  have e1 : 18 * q1 + 3 + t = 18 * q1 + (3 + t) := by omega
  have e2 : 18 * q2 + 12 + t = 18 * q2 + (12 + t) := by omega
  rw [e1, e2, (morphA a).seq_18 q1 (3 + t) (by omega), (morphA a).seq_18 q2 (12 + t) (by omega), h1, h2]
  change col (3 + t) (permA a (invPermA a .s1)) = col (12 + t) (permA a (invPermA a .s3))
  rw [permA_inv, permA_inv]
  have hchk : forAllNat 6 (fun t => col (3 + t) .s1 == col (12 + t) .s3) = true := by decide
  exact beq_iff_eq.mp (forAllNat_spec hchk t ht)

/-- Exact self-copy columns (`x(18q + r) = x(q)`) across all 6 assignments:
    `[10]` for `ABC`, `[6, 11]` for `BCA`, `[9, 14]` for `CAB`, and `[]` for `ACB, BAC, CBA`. -/
def assignSelfCopyCols : Assign → List Nat
  | .ABC => [10]
  | .BCA => [6, 11]
  | .CAB => [9, 14]
  | .ACB | .BAC | .CBA => []

theorem assign_self_copy_cols (a : Assign) (r : Nat) (hr : r < 18) :
    (∀ q, (morphA a).seq (18 * q + r) = (morphA a).seq q) ↔ r ∈ assignSelfCopyCols a := by
  have hchk : Assign.all.all (fun a => forAllNat 18 (fun r =>
      forAllSym (fun x => (morphA a).colM r x == x) == (assignSelfCopyCols a).contains r)) = true := by
    decide
  have ha : a ∈ Assign.all := by cases a <;> decide
  have hr_eq := beq_iff_eq.mp (forAllNat_spec (List.all_eq_true.mp hchk a ha) r hr)
  constructor
  · intro hall
    have hcol : ∀ x : Sym, (morphA a).colM r x = x := by
      intro x
      let qx : Nat := x.toNat
      have hsq : (morphA a).seq qx = x := by
        rw [(morphA a).seq_eq_small qx (by cases x <;> decide)]
        cases a <;> cases x <;> decide
      have h := hall qx
      rw [(morphA a).seq_18 qx r hr, hsq] at h
      exact h
    have ht : forAllSym (fun x => (morphA a).colM r x == x) = true := by
      simp [forAllSym, hcol]
    rw [ht] at hr_eq
    exact List.contains_iff_mem.mp hr_eq.symm
  · intro hmem q
    rw [(morphA a).seq_18 q r hr]
    have ht : forAllSym (fun x => (morphA a).colM r x == x) = true :=
      hr_eq.trans (List.contains_iff_mem.mpr hmem)
    exact beq_iff_eq.mp (forAllSym_spec ht ((morphA a).seq q))

/-- All 6 assignments are aperiodic! -/
theorem assign_not_eventually_periodic (a : Assign) (p : Nat) (hp : p > 0) (N : Nat) :
    ¬ ∀ n ≥ N, (morphA a).seq (n + p) = (morphA a).seq n :=
  (morphA a).not_eventually_periodic 7 (fun _ _ h => assign_sync_7 a h) (morphA_col_injective a) p hp N

/-- 18-adic Toeplitz periodicity for all 6 assignments! -/
theorem assign_toeplitz (a : Assign) (k n q : Nat) (hn : n < 18 ^ k) :
    (morphA a).seq (n + 18 ^ (k + 1) * q) = (morphA a).seq n :=
  (morphA a).toeplitz (fun x => by cases a <;> cases x <;> rfl) k n q hn

/-- Exact `123`-uniqueness for all 6 assignments: `123` occurs at index i iff 18 ∣ i. -/
theorem assign_123_iff (a : Assign) (i : Nat) :
    ((morphA a).seq i = .s1 ∧ (morphA a).seq (i + 1) = .s2 ∧ (morphA a).seq (i + 2) = .s3) ↔
    i % 18 = 0 := by
  constructor
  · intro ⟨h0, h1, h2⟩
    have hchk : forAllSym (fun x => forAllSym (fun y => forAllNat 18 (fun r =>
        r == 0 || !(col2 x y r == .s1 && col2 x y (r + 1) == .s2 && col2 x y (r + 2) == .s3)))) = true := by
      decide
    have h := forAllNat_spec (forAllSym_spec (forAllSym_spec hchk
      (permA a ((morphA a).seq (i / 18)))) (permA a ((morphA a).seq (i / 18 + 1))))
      (i % 18) (Nat.mod_lt i (by omega))
    have hc0 : col2 (permA a ((morphA a).seq (i / 18))) (permA a ((morphA a).seq (i / 18 + 1))) (i % 18) = .s1 := by
      have := (morphA a).seq_twoBlock_add i 0 (by omega); simpa [Morph18.col2, col2, morphA] using this.symm.trans h0
    have hc1 : col2 (permA a ((morphA a).seq (i / 18))) (permA a ((morphA a).seq (i / 18 + 1))) (i % 18 + 1) = .s2 := by
      have := (morphA a).seq_twoBlock_add i 1 (by omega); simpa [Morph18.col2, col2, morphA] using this.symm.trans h1
    have hc2 : col2 (permA a ((morphA a).seq (i / 18))) (permA a ((morphA a).seq (i / 18 + 1))) (i % 18 + 2) = .s3 := by
      have := (morphA a).seq_twoBlock_add i 2 (by omega); simpa [Morph18.col2, col2, morphA] using this.symm.trans h2
    simp [hc0, hc1, hc2] at h; exact h
  · intro hmod
    have ei : i = 18 * (i / 18) + 0 := by omega
    have ei1 : i + 1 = 18 * (i / 18) + 1 := by omega
    have ei2 : i + 2 = 18 * (i / 18) + 2 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [ei, (morphA a).seq_18 (i / 18) 0 (by omega)]
      change col 0 (permA a ((morphA a).seq (i / 18))) = .s1
      cases permA a ((morphA a).seq (i / 18)) <;> rfl
    · rw [ei1, (morphA a).seq_18 (i / 18) 1 (by omega)]
      change col 1 (permA a ((morphA a).seq (i / 18))) = .s2
      cases permA a ((morphA a).seq (i / 18)) <;> rfl
    · rw [ei2, (morphA a).seq_18 (i / 18) 2 (by omega)]
      change col 2 (permA a ((morphA a).seq (i / 18))) = .s3
      cases permA a ((morphA a).seq (i / 18)) <;> rfl

/-! #### Exact 18-Kernel Sizes for All 6 Assignments (24 vs 27) -/

def colMapM (M : Morph18) (r : Nat) : Map3 :=
  (M.colM r .s1, M.colM r .s2, M.colM r .s3)

def symIdx : Sym → Nat | .s1 => 0 | .s2 => 1 | .s3 => 2

def map3Idx (g : Map3) : Nat :=
  9 * symIdx g.1 + 3 * symIdx g.2.1 + symIdx g.2.2

def maskHas (mask : Nat) (g : Map3) : Bool :=
  (mask / (2 ^ map3Idx g)) % 2 == 1

def maskAdd (mask : Nat) (g : Map3) : Nat :=
  if maskHas mask g then mask else mask + 2 ^ map3Idx g

def maskCountAux (mask : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => ((mask / (2 ^ k)) % 2) + maskCountAux mask k

def maskCount (mask : Nat) : Nat := maskCountAux mask 27

def allMap3List : List Map3 :=
  Sym.all.flatMap (fun a => Sym.all.flatMap (fun b => Sym.all.map (fun c => (a, b, c))))

def kernelStepMask (gens : List Map3) (mask : Nat) : Nat :=
  allMap3List.foldl (fun acc f =>
    if maskHas mask f then
      gens.foldl (fun acc2 g => maskAdd acc2 (compMap g f)) acc
    else acc) mask

def kernelMaskM (M : Morph18) : Nat :=
  let gens := ((List.range 18).map (colMapM M)).eraseDups
  let m0 := maskAdd 0 idMap
  let m1 := kernelStepMask gens m0
  let m2 := kernelStepMask gens m1
  let m3 := kernelStepMask gens m2
  kernelStepMask gens m3

def kernelClosedMaskM (M : Morph18) : Bool :=
  let gens := ((List.range 18).map (colMapM M)).eraseDups
  let m := kernelMaskM M
  kernelStepMask gens m == m

/-- Explicit 18-kernel map for any `Morph18`: `q ↦ M.seq (18^k * q + r)` = `applyMap (M.kerMap k r) (M.seq q)`. -/
def Morph18.kerMap (M : Morph18) : Nat → Nat → Map3
  | 0, _ => idMap
  | k + 1, r => compMap (colMapM M (r % 18)) (M.kerMap k (r / 18))

theorem Morph18.seq_kerMap (M : Morph18) (k r q : Nat) (hr : r < 18 ^ k) :
    M.seq (18 ^ k * q + r) = applyMap (M.kerMap k r) (M.seq q) := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    simp [Morph18.kerMap, idMap, applyMap]
    cases M.seq q <;> rfl
  | succ k ih =>
    have hsplit : 18 ^ (k + 1) * q + r = 18 * (18 ^ k * q + r / 18) + r % 18 := by
      rw [Nat.pow_succ, Nat.mul_comm (18 ^ k) 18, Nat.mul_assoc]
      have hdm := Nat.div_add_mod r 18
      omega
    rw [hsplit, M.seq_18 _ _ (Nat.mod_lt r (by omega))]
    have hdiv_lt : r / 18 < 18 ^ k := by
      have : 18 ^ (k + 1) = 18 ^ k * 18 := Nat.pow_succ 18 k
      omega
    rw [ih (r / 18) hdiv_lt, Morph18.kerMap, applyMap_comp]
    cases applyMap (M.kerMap k (r / 18)) (M.seq q) <;> rfl

/-- Exact bitmask algebra connecting `maskHas`, `maskAdd`, and `maskCount` to `allMap3List`. -/
private theorem map3Idx_inj {g1 g2 : Map3} (h : map3Idx g1 = map3Idx g2) : g1 = g2 := by
  have hchk : forAllMap3 (fun g1 => forAllMap3 (fun g2 =>
      !(map3Idx g1 == map3Idx g2) || (g1 == g2))) = true := by decide
  have h1 := forAllMap3_spec (forAllMap3_spec hchk g1) g2
  simp [h] at h1
  exact h1

private theorem bit_add_eq (m i1 i2 : Nat) (h0 : (m / 2 ^ i1) % 2 = 0) :
    ((m + 2 ^ i1) / 2 ^ i2) % 2 = if i1 = i2 then 1 else (m / 2 ^ i2) % 2 := by
  by_cases heq : i1 = i2
  · subst heq
    have hpos : 0 < 2 ^ i1 := Nat.pow_pos (by omega)
    rw [Nat.add_div_right m hpos]
    simp; omega
  · simp only [heq, ↓reduceIte]
    by_cases hgt : i2 < i1
    · have hexp : 2 ^ i1 = 2 ^ i2 * (2 * 2 ^ (i1 - i2 - 1)) := by
        have h1 : i1 = i2 + (i1 - i2 - 1 + 1) := by omega
        conv => lhs; rw [h1, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ (i1 - i2 - 1)) 2]
      have hpos : 0 < 2 ^ i2 := Nat.pow_pos (by omega)
      rw [hexp, Nat.add_mul_div_left m _ hpos]
      omega
    · have hlt : i1 + 1 ≤ i2 := by omega
      have hdvd : 2 ^ (i1 + 1) ∣ 2 ^ i2 := ⟨2 ^ (i2 - (i1 + 1)), by
        rw [← Nat.pow_add]; congr 1; omega⟩
      obtain ⟨t, ht⟩ := hdvd
      have hpos2 : 0 < 2 ^ i2 := Nat.pow_pos (by omega)
      have hpos1 : 0 < 2 ^ i1 := Nat.pow_pos (by omega)
      let q := m / 2 ^ i2
      let r := m % 2 ^ i2
      have hm_eq : m = 2 ^ i2 * q + r := (Nat.div_add_mod m (2 ^ i2)).symm
      have hr_lt : r < 2 ^ i2 := Nat.mod_lt m hpos2
      have hr_bit : (r / 2 ^ i1) % 2 = 0 := by
        have h2p : 2 ^ (i1 + 1) = 2 ^ i1 * 2 := Nat.pow_succ 2 i1
        have hdiv_m : m / 2 ^ i1 = 2 * (t * q) + r / 2 ^ i1 := by
          have e : m = 2 ^ i1 * (2 * (t * q)) + r := by
            rw [hm_eq, ht, h2p]
            congr 1; rw [Nat.mul_assoc, Nat.mul_assoc]
          rw [e, Nat.mul_add_div hpos1]
        rw [hdiv_m] at h0; omega
      -- Since r < 2^i2 = 2^(i1+1) * t and bit i1 of r is 0, r + 2^i1 < 2^i2!
      have hr_add_lt : r + 2 ^ i1 < 2 ^ i2 := by
        have h2p : 2 ^ (i1 + 1) = 2 ^ i1 * 2 := Nat.pow_succ 2 i1
        let a := r / 2 ^ (i1 + 1)
        let b := r % 2 ^ (i1 + 1)
        have hr_eq : r = 2 ^ (i1 + 1) * a + b := (Nat.div_add_mod r (2 ^ (i1 + 1))).symm
        have ha_lt : a < t := by
          have : 2 ^ (i1 + 1) * a < 2 ^ (i1 + 1) * t := by rw [← ht]; omega
          exact Nat.lt_of_mul_lt_mul_left this
        have hb_lt : b < 2 ^ i1 := by
          have hdiv_r : r / 2 ^ i1 = 2 * a + b / 2 ^ i1 := by
            have e : r = 2 ^ i1 * (2 * a) + b := by
              rw [hr_eq, h2p, Nat.mul_assoc]
            rw [e, Nat.mul_add_div hpos1]
          rw [hdiv_r] at hr_bit
          have hb2 : b < 2 ^ (i1 + 1) := Nat.mod_lt r (by omega)
          have hbd : b / 2 ^ i1 < 2 := Nat.div_lt_of_lt_mul (by rw [← h2p]; exact hb2)
          have hb0 : b / 2 ^ i1 = 0 := by
            generalize b / 2 ^ i1 = d at hbd hr_bit ⊢; omega
          have hdm := Nat.div_add_mod b (2 ^ i1)
          rw [hb0, Nat.mul_zero, Nat.zero_add] at hdm
          rw [← hdm]
          exact Nat.mod_lt b hpos1
        have hle : 2 ^ (i1 + 1) * (a + 1) ≤ 2 ^ (i1 + 1) * t := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hle
        rw [ht]
        omega
      have heq_m : m + 2 ^ i1 = 2 ^ i2 * q + (r + 2 ^ i1) := by omega
      rw [heq_m, Nat.mul_add_div hpos2, Nat.div_eq_of_lt hr_add_lt, Nat.add_zero]

theorem maskHas_zero (g : Map3) : maskHas 0 g = false := by
  simp [maskHas]

theorem maskHas_maskAdd (m : Nat) (g1 g2 : Map3) :
    maskHas (maskAdd m g1) g2 = (maskHas m g2 || (g1 == g2)) := by
  unfold maskAdd
  by_cases h1 : maskHas m g1 = true
  · simp only [h1, ↓reduceIte]
    by_cases heq : g1 = g2
    · subst heq; simp [h1]
    · simp [beq_false_of_ne heq]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have h0 : (m / 2 ^ map3Idx g1) % 2 = 0 := by
      unfold maskHas at h1
      have hmod : (m / 2 ^ map3Idx g1) % 2 < 2 := Nat.mod_lt _ (by omega)
      cases hv : (m / 2 ^ map3Idx g1) % 2 with
      | zero => rfl
      | succ n =>
        have hn0 : n = 0 := by omega
        subst hn0; simp [hv] at h1
    unfold maskHas
    rw [bit_add_eq m (map3Idx g1) (map3Idx g2) h0]
    by_cases heq : g1 = g2
    · subst heq; simp
    · have hne : map3Idx g1 ≠ map3Idx g2 := fun h => heq (map3Idx_inj h)
      simp [hne, beq_false_of_ne heq]

theorem maskCount_eq_filter_length (m : Nat) :
    maskCount m = (allMap3List.filter (maskHas m)).length := by
  have haux : ∀ k, maskCountAux m k =
      ((List.range k).filter (fun idx => (m / 2 ^ idx) % 2 == 1)).length := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [maskCountAux, List.range_succ, List.filter_append, List.length_append, ih]
      simp only [List.filter_cons, List.filter_nil]
      have hlt : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
      cases hv : (m / 2 ^ k) % 2 with
      | zero => simp
      | succ n =>
        have hn0 : n = 0 := by omega
        subst hn0; simp; omega
  have hmap : allMap3List.map map3Idx = List.range 27 := by decide
  have hfilt : (allMap3List.filter (maskHas m)).length =
      ((allMap3List.map map3Idx).filter (fun idx => (m / 2 ^ idx) % 2 == 1)).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [maskCount, haux 27, ← hmap, hfilt]

private theorem kernelStepMask_mem (gens : List Map3) (mask : Nat) (h : Map3) :
    maskHas (kernelStepMask gens mask) h = true ↔
    maskHas mask h = true ∨ ∃ f g, maskHas mask f = true ∧ g ∈ gens ∧ compMap g f = h := by
  unfold kernelStepMask
  have hinner : ∀ (gs : List Map3) (acc : Nat) (f : Map3),
      maskHas (gs.foldl (fun acc2 g => maskAdd acc2 (compMap g f)) acc) h = true ↔
      maskHas acc h = true ∨ ∃ g ∈ gs, compMap g f = h := by
    intro gs
    induction gs with
    | nil => intro acc f; simp
    | cons g gs ih =>
      intro acc f
      rw [List.foldl_cons, ih, maskHas_maskAdd, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ((ha | heq) | ⟨g', hg', heq⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨g, List.mem_cons_self, heq⟩
        · exact Or.inr ⟨g', List.mem_cons_of_mem g hg', heq⟩
      · rintro (ha | ⟨g', hg', heq⟩)
        · exact Or.inl (Or.inl ha)
        · rcases List.mem_cons.mp hg' with rfl | htail
          · exact Or.inl (Or.inr heq)
          · exact Or.inr ⟨g', htail, heq⟩
  have houter : ∀ (fs : List Map3) (acc : Nat),
      maskHas (fs.foldl (fun acc f =>
        if maskHas mask f then gens.foldl (fun acc2 g => maskAdd acc2 (compMap g f)) acc else acc) acc) h = true ↔
      maskHas acc h = true ∨ ∃ f ∈ fs, maskHas mask f = true ∧ ∃ g ∈ gens, compMap g f = h := by
    intro fs
    induction fs with
    | nil => intro acc; simp
    | cons f fs ih =>
      intro acc
      rw [List.foldl_cons, ih]
      by_cases hf : maskHas mask f = true
      · simp only [hf, ↓reduceIte, hinner]
        constructor
        · rintro ((ha | ⟨g, hg, heq⟩) | ⟨f', hf', hmf', g, hg, heq⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨f, List.mem_cons_self, hf, g, hg, heq⟩
          · exact Or.inr ⟨f', List.mem_cons_of_mem f hf', hmf', g, hg, heq⟩
        · rintro (ha | ⟨f', hf', hmf', g, hg, heq⟩)
          · exact Or.inl (Or.inl ha)
          · rcases List.mem_cons.mp hf' with rfl | htail
            · exact Or.inl (Or.inr ⟨g, hg, heq⟩)
            · exact Or.inr ⟨f', htail, hmf', g, hg, heq⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (ha | ⟨f', hf', hmf', g, hg, heq⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨f', List.mem_cons_of_mem f hf', hmf', g, hg, heq⟩
        · rintro (ha | ⟨f', hf', hmf', g, hg, heq⟩)
          · exact Or.inl ha
          · rcases List.mem_cons.mp hf' with rfl | htail
            · exact absurd hmf' hf
            · exact Or.inr ⟨f', htail, hmf', g, hg, heq⟩
  rw [houter allMap3List mask]
  have hall_mem : ∀ f : Map3, f ∈ allMap3List := fun ⟨a, b, c⟩ => by
    simp [allMap3List, Sym.mem_all]
  constructor
  · rintro (hm | ⟨f, _, hmf, g, hg, heq⟩)
    · exact Or.inl hm
    · exact Or.inr ⟨f, g, hmf, hg, heq⟩
  · rintro (hm | ⟨f, g, hmf, hg, heq⟩)
    · exact Or.inl hm
    · exact Or.inr ⟨f, hall_mem f, hmf, g, hg, heq⟩

/-- Explicit duplicate-free list of 18-kernel maps of `M`. -/
def kernelListM (M : Morph18) : List Map3 :=
  allMap3List.filter (maskHas (kernelMaskM M))

/-- **Sound & Complete 18-Kernel Bridge Theorem for `Morph18`:**
    Whenever `kernelClosedMaskM M = true` and `M.seq` contains all 3 symbols `{1, 2, 3}`,
    `kernelListM M` is a duplicate-free list of length `maskCount (kernelMaskM M)` containing
    **precisely** the maps `g : Sym → Sym` realized as 18-kernel subsequences
    `q ↦ M.seq (18^k * q + r)` (`r < 18^k`), with distinct maps yielding distinct subsequences! -/
theorem Morph18.kernel_exact (M : Morph18)
    (hclosed : kernelClosedMaskM M = true)
    (h1 : ∃ i, M.seq i = .s1) (h2 : ∃ i, M.seq i = .s2) (h3 : ∃ i, M.seq i = .s3) :
    (kernelListM M).Nodup ∧
    (kernelListM M).length = maskCount (kernelMaskM M) ∧
    (∀ g1 g2 : Map3, (∀ q, applyMap g1 (M.seq q) = applyMap g2 (M.seq q)) → g1 = g2) ∧
    ∀ g : Map3, g ∈ kernelListM M ↔
      ∃ k r, r < 18 ^ k ∧ ∀ q, M.seq (18 ^ k * q + r) = applyMap g (M.seq q) := by
  have hall_nd : allMap3List.Nodup := by decide
  have hall_mem : ∀ g : Map3, g ∈ allMap3List := fun ⟨a, b, c⟩ => by simp [allMap3List, Sym.mem_all]
  have hnd : (kernelListM M).Nodup := by
    have hfilt : ∀ (l : List Map3), l.Nodup → (l.filter (maskHas (kernelMaskM M))).Nodup := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hn; rw [List.nodup_cons] at hn; rw [List.filter_cons]
        split
        · rw [List.nodup_cons]; exact ⟨fun hm => hn.1 (List.mem_filter.mp hm).1, ih hn.2⟩
        · exact ih hn.2
    exact hfilt allMap3List hall_nd
  have hinj_seq : ∀ g1 g2 : Map3, (∀ q, applyMap g1 (M.seq q) = applyMap g2 (M.seq q)) → g1 = g2 := by
    intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
    obtain ⟨i1, hi1⟩ := h1; obtain ⟨i2, hi2⟩ := h2; obtain ⟨i3, hi3⟩ := h3
    have e1 := h i1; have e2 := h i2; have e3 := h i3
    rw [hi1] at e1; rw [hi2] at e2; rw [hi3] at e3
    simp [applyMap] at e1 e2 e3
    simp [e1, e2, e3]
  let gens := ((List.range 18).map (colMapM M)).eraseDups
  have hgens_iff : ∀ g : Map3, g ∈ gens ↔ ∃ d < 18, colMapM M d = g := by
    intro g; simp [gens, List.mem_eraseDups, List.mem_map, List.mem_range]
  have hstep_sound : ∀ mask,
      (∀ f, maskHas mask f = true → ∃ k r, r < 18 ^ k ∧ M.kerMap k r = f) →
      ∀ h, maskHas (kernelStepMask gens mask) h = true → ∃ k r, r < 18 ^ k ∧ M.kerMap k r = h := by
    intro mask hmask h hh
    rcases (kernelStepMask_mem gens mask h).mp hh with hold | ⟨f, g, hmf, hg, rfl⟩
    · exact hmask h hold
    · obtain ⟨k, r, hr, rfl⟩ := hmask f hmf
      obtain ⟨d, hd, rfl⟩ := (hgens_iff g).mp hg
      refine ⟨k + 1, 18 * r + d, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [Morph18.kerMap]
        have hmod : (18 * r + d) % 18 = d := by omega
        have hdiv : (18 * r + d) / 18 = r := by omega
        rw [hmod, hdiv]
  have hm0_sound : ∀ f, maskHas (maskAdd 0 idMap) f = true → ∃ k r, r < 18 ^ k ∧ M.kerMap k r = f := by
    intro f hf
    rw [maskHas_maskAdd, maskHas_zero, Bool.false_or, beq_iff_eq] at hf
    subst hf; exact ⟨0, 0, by omega, rfl⟩
  have hkm_sound : ∀ f, maskHas (kernelMaskM M) f = true → ∃ k r, r < 18 ^ k ∧ M.kerMap k r = f := by
    unfold kernelMaskM
    exact hstep_sound _ (hstep_sound _ (hstep_sound _ (hstep_sound _ hm0_sound)))
  have hclosed_eq : kernelStepMask gens (kernelMaskM M) = kernelMaskM M := by
    unfold kernelClosedMaskM at hclosed
    exact beq_iff_eq.mp hclosed
  have hid_in : maskHas (kernelMaskM M) idMap = true := by
    have h0 : maskHas (maskAdd 0 idMap) idMap = true := by rw [maskHas_maskAdd]; simp
    have hmono : ∀ m, maskHas m idMap = true → maskHas (kernelStepMask gens m) idMap = true :=
      fun m hm => (kernelStepMask_mem gens m idMap).mpr (Or.inl hm)
    unfold kernelMaskM
    exact hmono _ (hmono _ (hmono _ (hmono _ h0)))
  have hkm_comp : ∀ k r, maskHas (kernelMaskM M) (M.kerMap k r) = true := by
    intro k
    induction k with
    | zero => intro r; exact hid_in
    | succ k ih =>
      intro r
      rw [Morph18.kerMap, ← hclosed_eq, kernelStepMask_mem]
      exact Or.inr ⟨M.kerMap k (r / 18), colMapM M (r % 18), ih (r / 18),
        (hgens_iff _).mpr ⟨r % 18, Nat.mod_lt r (by omega), rfl⟩, rfl⟩
  refine ⟨hnd, (maskCount_eq_filter_length (kernelMaskM M)).symm, hinj_seq, fun g => ?_⟩
  simp only [kernelListM, List.mem_filter, hall_mem, true_and]
  constructor
  · intro hg
    obtain ⟨k, r, hr, rfl⟩ := hkm_sound g hg
    exact ⟨k, r, hr, fun q => M.seq_kerMap k r q hr⟩
  · rintro ⟨k, r, hr, hseq⟩
    have hge : M.kerMap k r = g := hinj_seq _ _ fun q => (M.seq_kerMap k r q hr).symm.trans (hseq q)
    rw [← hge]
    exact hkm_comp k r

section KernelSizes
set_option maxRecDepth 8000

/-- Exact 18-kernel sizes across all 6 assignments:
    24 for `ABC, BCA, CAB` and 27 for `ACB, BAC, CBA` (full transformation monoid T₃)! -/
theorem assign_kernel_sizes :
    maskCount (kernelMaskM (morphA .ABC)) = 24 ∧ kernelClosedMaskM (morphA .ABC) = true ∧
    maskCount (kernelMaskM (morphA .BCA)) = 24 ∧ kernelClosedMaskM (morphA .BCA) = true ∧
    maskCount (kernelMaskM (morphA .CAB)) = 24 ∧ kernelClosedMaskM (morphA .CAB) = true ∧
    maskCount (kernelMaskM (morphA .ACB)) = 27 ∧ kernelClosedMaskM (morphA .ACB) = true ∧
    maskCount (kernelMaskM (morphA .BAC)) = 27 ∧ kernelClosedMaskM (morphA .BAC) = true ∧
    maskCount (kernelMaskM (morphA .CBA)) = 27 ∧ kernelClosedMaskM (morphA .CBA) = true := by
  decide

end KernelSizes

def assignKerSize : Assign → Nat
  | .ABC | .BCA | .CAB => 24
  | _ => 27

/-- **Sound & Complete 18-Kernel Characterization for All 6 Assignments:**
    `kernelListM (morphA a)` is a duplicate-free list of exact size 24 (`ABC, BCA, CAB`) or
    27 (`ACB, BAC, CBA`) containing *precisely* the distinct 18-kernel subsequences of `morphA a`. -/
theorem assign_kernel_exact (a : Assign) :
    (kernelListM (morphA a)).Nodup ∧
    (kernelListM (morphA a)).length = assignKerSize a ∧
    (∀ g1 g2 : Map3, (∀ q, applyMap g1 ((morphA a).seq q) = applyMap g2 ((morphA a).seq q)) → g1 = g2) ∧
    ∀ g : Map3, g ∈ kernelListM (morphA a) ↔
      ∃ k r, r < 18 ^ k ∧ ∀ q, (morphA a).seq (18 ^ k * q + r) = applyMap g ((morphA a).seq q) := by
  have h1 : ∃ i, (morphA a).seq i = .s1 := ⟨0, by rw [(morphA a).seq_eq_small 0 (by omega)]; cases a <;> decide⟩
  have h2 : ∃ i, (morphA a).seq i = .s2 := ⟨1, by rw [(morphA a).seq_eq_small 1 (by omega)]; cases a <;> decide⟩
  have h3 : ∃ i, (morphA a).seq i = .s3 := ⟨2, by rw [(morphA a).seq_eq_small 2 (by omega)]; cases a <;> decide⟩
  rcases assign_kernel_sizes with ⟨cABC, kABC, cBCA, kBCA, cCAB, kCAB, cACB, kACB, cBAC, kBAC, cCBA, kCBA⟩
  have hcl : kernelClosedMaskM (morphA a) = true := by
    cases a with
    | ABC => exact kABC | ACB => exact kACB | BAC => exact kBAC
    | BCA => exact kBCA | CAB => exact kCAB | CBA => exact kCBA
  have hcnt : maskCount (kernelMaskM (morphA a)) = assignKerSize a := by
    cases a with
    | ABC => exact cABC | ACB => exact cACB | BAC => exact cBAC
    | BCA => exact cBCA | CAB => exact cCAB | CBA => exact cCBA
  obtain ⟨hnd, hlen, hinj, hiff⟩ := (morphA a).kernel_exact hcl h1 h2 h3
  exact ⟨hnd, hlen.trans hcnt, hinj, hiff⟩

/-! #### Generic `Morph18` Toeplitz Regularity & Exact `M₃` Matrices/Charpolys for All 6 Assignments -/

/-- Image-set transition induced by an arbitrary map `f : Map3` on `ImgSet`. -/
def applyMapImg (f : Map3) : ImgSet → Option ImgSet
  | .s123 => mapImgSet f
  | .s12  =>
    let a := applyMap f .s1; let b := applyMap f .s2
    if a == b then none
    else if (a == .s1 && b == .s2) || (a == .s2 && b == .s1) then some .s12
    else if (a == .s1 && b == .s3) || (a == .s3 && b == .s1) then some .s13
    else some .s23
  | .s13  =>
    let a := applyMap f .s1; let b := applyMap f .s3
    if a == b then none
    else if (a == .s1 && b == .s2) || (a == .s2 && b == .s1) then some .s12
    else if (a == .s1 && b == .s3) || (a == .s3 && b == .s1) then some .s13
    else some .s23
  | .s23  =>
    let a := applyMap f .s2; let b := applyMap f .s3
    if a == b then none
    else if (a == .s1 && b == .s2) || (a == .s2 && b == .s1) then some .s12
    else if (a == .s1 && b == .s3) || (a == .s3 && b == .s1) then some .s13
    else some .s23

theorem mapImgSet_comp_map (f g : Map3) :
    mapImgSet (compMap f g) = (mapImgSet g).bind (applyMapImg f) := by
  have hchk : forAllMap3 (fun f => forAllMap3 (fun g =>
      mapImgSet (compMap f g) == (mapImgSet g).bind (applyMapImg f))) = true := by decide
  exact beq_iff_eq.mp (forAllMap3_spec (forAllMap3_spec hchk f) g)

def Morph18.m4Entry (M : Morph18) (dst src : ImgSet) : Nat :=
  ((List.range 18).filter (fun d => applyMapImg (colMapM M d) src == some dst)).length

def Morph18.unfixedVec (M : Morph18) : Nat → Nat × Nat × Nat × Nat
  | 0 => (1, 0, 0, 0)
  | k + 1 =>
    let (v0, v1, v2, v3) := M.unfixedVec k
    (M.m4Entry .s123 .s123 * v0 + M.m4Entry .s123 .s12 * v1 + M.m4Entry .s123 .s13 * v2 + M.m4Entry .s123 .s23 * v3,
     M.m4Entry .s12  .s123 * v0 + M.m4Entry .s12  .s12 * v1 + M.m4Entry .s12  .s13 * v2 + M.m4Entry .s12  .s23 * v3,
     M.m4Entry .s13  .s123 * v0 + M.m4Entry .s13  .s12 * v1 + M.m4Entry .s13  .s13 * v2 + M.m4Entry .s13  .s23 * v3,
     M.m4Entry .s23  .s123 * v0 + M.m4Entry .s23  .s12 * v1 + M.m4Entry .s23  .s13 * v2 + M.m4Entry .s23  .s23 * v3)

def Morph18.unfixedCount (M : Morph18) (k : Nat) : Nat :=
  let (v0, v1, v2, v3) := M.unfixedVec k
  v0 + v1 + v2 + v3

def Morph18.countResWithImg (M : Morph18) (k : Nat) (S : ImgSet) : Nat :=
  ((List.range (18 ^ k)).filter (fun r => mapImgSet (M.kerMap k r) == some S)).length

theorem Morph18.isConst_seq_iff_mapImgSet_none (M : Morph18)
    (h1 : ∃ i, M.seq i = .s1) (h2 : ∃ i, M.seq i = .s2) (h3 : ∃ i, M.seq i = .s3)
    (k r : Nat) (hr : r < 18 ^ k) :
    (∀ q₁ q₂ : Nat, M.seq (18 ^ k * q₁ + r) = M.seq (18 ^ k * q₂ + r)) ↔
    mapImgSet (M.kerMap k r) = none := by
  have hmap_const : ∀ g : Map3,
      (∀ a b : Sym, applyMap g a = applyMap g b) ↔ mapImgSet g = none := by
    intro g
    have hchk : forAllMap3 (fun g =>
        decide (g.1 = g.2.1 ∧ g.2.1 = g.2.2) == (mapImgSet g == none)) = true := by decide
    have h := beq_iff_eq.mp (forAllMap3_spec hchk g)
    constructor
    · intro hall
      have e1 := hall .s1 .s2; have e2 := hall .s2 .s3
      simp only [applyMap] at e1 e2
      have ht : decide (g.1 = g.2.1 ∧ g.2.1 = g.2.2) = true := decide_eq_true ⟨e1, e2⟩
      rw [ht] at h; exact beq_iff_eq.mp h.symm
    · intro hnone a b
      have hf : (mapImgSet g == none) = true := beq_iff_eq.mpr hnone
      rw [hf] at h
      have ⟨e1, e2⟩ := of_decide_eq_true h
      cases a <;> cases b <;> simp [applyMap, e1, e2]
  rw [← hmap_const (M.kerMap k r)]
  constructor
  · intro hall a b
    obtain ⟨i1, hi1⟩ := h1; obtain ⟨i2, hi2⟩ := h2; obtain ⟨i3, hi3⟩ := h3
    let qa := match a with | .s1 => i1 | .s2 => i2 | .s3 => i3
    let qb := match b with | .s1 => i1 | .s2 => i2 | .s3 => i3
    have hqa : M.seq qa = a := by cases a <;> simp [qa, hi1, hi2, hi3]
    have hqb : M.seq qb = b := by cases b <;> simp [qb, hi1, hi2, hi3]
    have e1 := M.seq_kerMap k r qa hr; rw [hqa] at e1
    have e2 := M.seq_kerMap k r qb hr; rw [hqb] at e2
    rw [← e1, ← e2]; exact hall qa qb
  · intro hall q₁ q₂
    rw [M.seq_kerMap k r q₁ hr, M.seq_kerMap k r q₂ hr]
    exact hall (M.seq q₁) (M.seq q₂)

theorem Morph18.unfixedVec_exact (M : Morph18) (k : Nat) :
    let (v0, v1, v2, v3) := M.unfixedVec k
    M.countResWithImg k .s123 = v0 ∧
    M.countResWithImg k .s12  = v1 ∧
    M.countResWithImg k .s13  = v2 ∧
    M.countResWithImg k .s23  = v3 := by
  induction k with
  | zero => simp [Morph18.unfixedVec, Morph18.countResWithImg, Morph18.kerMap, idMap, mapImgSet]
  | succ k ih =>
    rcases ih with ⟨h0, h1, h2, h3⟩
    have hstep : ∀ S : ImgSet,
        M.countResWithImg (k + 1) S =
          M.m4Entry S .s123 * M.countResWithImg k .s123 +
          M.m4Entry S .s12  * M.countResWithImg k .s12 +
          M.m4Entry S .s13  * M.countResWithImg k .s13 +
          M.m4Entry S .s23  * M.countResWithImg k .s23 := by
      intro S
      unfold Morph18.countResWithImg
      have hpow : 18 ^ (k + 1) = 18 * 18 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, filter_range_mul18]
      have hinner : ∀ q,
          ((List.range 18).filter (fun d => mapImgSet (M.kerMap (k + 1) (18 * q + d)) == some S)).length =
          match mapImgSet (M.kerMap k q) with
          | none => 0
          | some src => M.m4Entry S src := by
        intro q
        have hfeq : (List.range 18).filter (fun d => mapImgSet (M.kerMap (k + 1) (18 * q + d)) == some S) =
            (List.range 18).filter (fun d =>
              match mapImgSet (M.kerMap k q) with
              | none => false
              | some src => applyMapImg (colMapM M d) src == some S) := by
          apply List.filter_congr
          intro d hd
          have hd18 : d < 18 := List.mem_range.mp hd
          have hmod : (18 * q + d) % 18 = d := by omega
          have hdiv : (18 * q + d) / 18 = q := by omega
          rw [Morph18.kerMap, hmod, hdiv, mapImgSet_comp_map]
          cases mapImgSet (M.kerMap k q) <;> rfl
        rw [hfeq]
        cases mapImgSet (M.kerMap k q) with
        | none => simp
        | some src => rfl
      have hmap : ((List.range (18 ^ k)).map (fun q =>
          ((List.range 18).filter (fun d => mapImgSet (M.kerMap (k + 1) (18 * q + d)) == some S)).length)) =
          ((List.range (18 ^ k)).map (fun q =>
            match mapImgSet (M.kerMap k q) with
            | none => 0
            | some src => M.m4Entry S src)) := by
        apply List.map_congr_left; intro q _; exact hinner q
      rw [hmap]
      have hsum_gen : ∀ (xs : List Nat),
          (xs.map (fun q => match mapImgSet (M.kerMap k q) with
            | none => 0 | some src => M.m4Entry S src)).sum =
          M.m4Entry S .s123 * (xs.filter (fun q => mapImgSet (M.kerMap k q) == some .s123)).length +
          M.m4Entry S .s12  * (xs.filter (fun q => mapImgSet (M.kerMap k q) == some .s12)).length +
          M.m4Entry S .s13  * (xs.filter (fun q => mapImgSet (M.kerMap k q) == some .s13)).length +
          M.m4Entry S .s23  * (xs.filter (fun q => mapImgSet (M.kerMap k q) == some .s23)).length := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ihx]
          cases mapImgSet (M.kerMap k x) with
          | none => simp
          | some src =>
            cases src <;> simp <;> rw [Nat.mul_succ] <;> omega
      exact hsum_gen (List.range (18 ^ k))
    rcases hv : M.unfixedVec k with ⟨v0, v1, v2, v3⟩
    rw [hv] at h0 h1 h2 h3
    dsimp only at h0 h1 h2 h3
    simp [Morph18.unfixedVec, hv, hstep, h0, h1, h2, h3]

theorem Morph18.unfixedCount_eq_nonconst (M : Morph18) (k : Nat) :
    M.unfixedCount k =
      ((List.range (18 ^ k)).filter (fun r => mapImgSet (M.kerMap k r) != none)).length := by
  have hpart : ∀ (xs : List Nat),
      (xs.filter (fun r => mapImgSet (M.kerMap k r) != none)).length =
      (xs.filter (fun r => mapImgSet (M.kerMap k r) == some .s123)).length +
      (xs.filter (fun r => mapImgSet (M.kerMap k r) == some .s12)).length +
      (xs.filter (fun r => mapImgSet (M.kerMap k r) == some .s13)).length +
      (xs.filter (fun r => mapImgSet (M.kerMap k r) == some .s23)).length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases mapImgSet (M.kerMap k x) with
      | none => simp [ih]
      | some S => cases S <;> simp [ih] <;> omega
  have hex := M.unfixedVec_exact k
  rw [hpart (List.range (18 ^ k))]
  unfold Morph18.countResWithImg at hex
  rcases hv : M.unfixedVec k with ⟨v0, v1, v2, v3⟩
  rw [hv] at hex
  unfold Morph18.unfixedCount
  rw [hv]
  dsimp only at hex ⊢
  omega

theorem Morph18.m4ColSum_le_17 (M : Morph18) (hcol0 : ∀ a, M.colM 0 a = .s1) (src : ImgSet) :
    M.m4Entry .s123 src + M.m4Entry .s12 src + M.m4Entry .s13 src + M.m4Entry .s23 src ≤ 17 := by
  have hpart : ∀ (xs : List Nat),
      (xs.filter (fun d => applyMapImg (colMapM M d) src != none)).length =
      (xs.filter (fun d => applyMapImg (colMapM M d) src == some .s123)).length +
      (xs.filter (fun d => applyMapImg (colMapM M d) src == some .s12)).length +
      (xs.filter (fun d => applyMapImg (colMapM M d) src == some .s13)).length +
      (xs.filter (fun d => applyMapImg (colMapM M d) src == some .s23)).length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases applyMapImg (colMapM M x) src with
      | none => simp [ih]
      | some S => cases S <;> simp [ih] <;> omega
  unfold Morph18.m4Entry
  rw [← hpart (List.range 18)]
  have hr : List.range 18 = 0 :: ((List.range 17).map (· + 1)) := by decide
  rw [hr, List.filter_cons]
  have h0 : applyMapImg (colMapM M 0) src = none := by
    have hcm : colMapM M 0 = (.s1, .s1, .s1) := by
      simp [colMapM, hcol0 .s1, hcol0 .s2, hcol0 .s3]
    rw [hcm]; cases src <;> rfl
  simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hle := List.length_filter_le (fun d => applyMapImg (colMapM M d) src != none) ((List.range 17).map (· + 1))
  simpa using hle

theorem Morph18.unfixedCount_le_pow17 (M : Morph18) (hcol0 : ∀ a, M.colM 0 a = .s1) (k : Nat) :
    M.unfixedCount k ≤ 17 ^ k := by
  induction k with
  | zero => unfold Morph18.unfixedCount Morph18.unfixedVec; simp
  | succ k ih =>
    rcases hv : M.unfixedVec k with ⟨v0, v1, v2, v3⟩
    unfold Morph18.unfixedCount at ih ⊢
    rw [Morph18.unfixedVec, hv]
    rw [hv] at ih
    dsimp only at ih ⊢
    have c0 := M.m4ColSum_le_17 hcol0 .s123
    have c1 := M.m4ColSum_le_17 hcol0 .s12
    have c2 := M.m4ColSum_le_17 hcol0 .s13
    have c3 := M.m4ColSum_le_17 hcol0 .s23
    have hsum :
        (M.m4Entry .s123 .s123 * v0 + M.m4Entry .s123 .s12 * v1 + M.m4Entry .s123 .s13 * v2 + M.m4Entry .s123 .s23 * v3) +
        (M.m4Entry .s12  .s123 * v0 + M.m4Entry .s12  .s12 * v1 + M.m4Entry .s12  .s13 * v2 + M.m4Entry .s12  .s23 * v3) +
        (M.m4Entry .s13  .s123 * v0 + M.m4Entry .s13  .s12 * v1 + M.m4Entry .s13  .s13 * v2 + M.m4Entry .s13  .s23 * v3) +
        (M.m4Entry .s23  .s123 * v0 + M.m4Entry .s23  .s12 * v1 + M.m4Entry .s23  .s13 * v2 + M.m4Entry .s23  .s23 * v3) =
        (M.m4Entry .s123 .s123 + M.m4Entry .s12 .s123 + M.m4Entry .s13 .s123 + M.m4Entry .s23 .s123) * v0 +
        (M.m4Entry .s123 .s12  + M.m4Entry .s12 .s12  + M.m4Entry .s13 .s12  + M.m4Entry .s23 .s12)  * v1 +
        (M.m4Entry .s123 .s13  + M.m4Entry .s12 .s13  + M.m4Entry .s13 .s13  + M.m4Entry .s23 .s13)  * v2 +
        (M.m4Entry .s123 .s23  + M.m4Entry .s12 .s23  + M.m4Entry .s13 .s23  + M.m4Entry .s23 .s23)  * v3 := by
      simp only [Nat.add_mul]; omega
    rw [hsum, Nat.pow_succ, Nat.mul_comm (17 ^ k) 17]
    calc _ ≤ 17 * v0 + 17 * v1 + 17 * v2 + 17 * v3 :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Nat.mul_le_mul_right v0 c0) (Nat.mul_le_mul_right v1 c1))
            (Nat.mul_le_mul_right v2 c2)) (Nat.mul_le_mul_right v3 c3)
      _ = 17 * (v0 + v1 + v2 + v3) := by omega
      _ ≤ 17 * 17 ^ k := Nat.mul_le_mul_left 17 ih

/-- **Generic Regular 18-adic Toeplitz Density Theorem:**
    For ANY `M : Morph18` with constant column 0 (`∀ a, M.colM 0 a = .s1`), the unfixed residue
    density `M.unfixedCount k / 18^k` tends to `0` (`≤ (17/18)^k`). -/
theorem Morph18.toeplitz_regular (M : Morph18) (hcol0 : ∀ a, M.colM 0 a = .s1)
    (a b : Nat) (ha : a > 0) :
    ∃ k : Nat, b * M.unfixedCount k < a * 18 ^ k := by
  have h18 : 2 * 17 ^ 18 < 18 ^ 18 := by decide
  have hpow2 : ∀ m : Nat, 2 ^ m * 17 ^ (18 * m) ≤ 18 ^ (18 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e1 : 18 * (m + 1) = 18 * m + 18 := by omega
      rw [e1, Nat.pow_add 17, Nat.pow_add 18, Nat.pow_succ 2]
      calc 2 ^ m * 2 * (17 ^ (18 * m) * 17 ^ 18)
          = (2 ^ m * 17 ^ (18 * m)) * (2 * 17 ^ 18) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc 2, Nat.mul_comm 2 (17 ^ (18 * m)), Nat.mul_assoc, ← Nat.mul_assoc]
        _ ≤ 18 ^ (18 * m) * 18 ^ 18 := Nat.mul_le_mul ih (Nat.le_of_lt h18)
  have hlt2 : ∀ n : Nat, n < 2 ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Nat.pow_succ]; omega
  refine ⟨18 * (b + 1), ?_⟩
  have hu := M.unfixedCount_le_pow17 hcol0 (18 * (b + 1))
  have h2 := hpow2 (b + 1)
  have hb2 : b < 2 ^ (b + 1) := by have := hlt2 (b + 1); omega
  have hpos17 : 0 < 17 ^ (18 * (b + 1)) := Nat.pow_pos (by omega)
  calc b * M.unfixedCount (18 * (b + 1))
      ≤ b * 17 ^ (18 * (b + 1)) := Nat.mul_le_mul_left b hu
    _ < 2 ^ (b + 1) * 17 ^ (18 * (b + 1)) := Nat.mul_lt_mul_of_pos_right hb2 hpos17
    _ ≤ 18 ^ (18 * (b + 1)) := h2
    _ = 1 * 18 ^ (18 * (b + 1)) := (Nat.one_mul _).symm
    _ ≤ a * 18 ^ (18 * (b + 1)) := Nat.mul_le_mul_right _ ha

/-- **Section 8 Toeplitz Regularity:** All 6 assignments are regular 18-adic Toeplitz sequences
    (density of unfixed residues mod `18^k` tends to `0`). -/
theorem assign_toeplitz_regular (a : Assign) (p q : Nat) (hp : p > 0) :
    ∃ k : Nat, q * (morphA a).unfixedCount k < p * 18 ^ k :=
  (morphA a).toeplitz_regular (fun x => by cases a <;> cases x <;> rfl) p q hp

private theorem m4_assign_ABC :
    (morphA .ABC).m4Entry .s123 .s123 = 5 ∧ (morphA .ABC).m4Entry .s123 .s12 = 0 ∧ (morphA .ABC).m4Entry .s123 .s13 = 0 ∧ (morphA .ABC).m4Entry .s123 .s23 = 0 ∧
    (morphA .ABC).m4Entry .s12 .s123 = 3 ∧ (morphA .ABC).m4Entry .s12 .s12 = 4 ∧ (morphA .ABC).m4Entry .s12 .s13 = 5 ∧ (morphA .ABC).m4Entry .s12 .s23 = 2 ∧
    (morphA .ABC).m4Entry .s13 .s123 = 2 ∧ (morphA .ABC).m4Entry .s13 .s12 = 4 ∧ (morphA .ABC).m4Entry .s13 .s13 = 1 ∧ (morphA .ABC).m4Entry .s13 .s23 = 4 ∧
    (morphA .ABC).m4Entry .s23 .s123 = 3 ∧ (morphA .ABC).m4Entry .s23 .s12 = 2 ∧ (morphA .ABC).m4Entry .s23 .s13 = 5 ∧ (morphA .ABC).m4Entry .s23 .s23 = 4 := by
  decide

private theorem m4_assign_CBA :
    (morphA .CBA).m4Entry .s123 .s123 = 5 ∧ (morphA .CBA).m4Entry .s123 .s12 = 0 ∧ (morphA .CBA).m4Entry .s123 .s13 = 0 ∧ (morphA .CBA).m4Entry .s123 .s23 = 0 ∧
    (morphA .CBA).m4Entry .s12 .s123 = 3 ∧ (morphA .CBA).m4Entry .s12 .s12 = 2 ∧ (morphA .CBA).m4Entry .s12 .s13 = 5 ∧ (morphA .CBA).m4Entry .s12 .s23 = 4 ∧
    (morphA .CBA).m4Entry .s13 .s123 = 2 ∧ (morphA .CBA).m4Entry .s13 .s12 = 4 ∧ (morphA .CBA).m4Entry .s13 .s13 = 1 ∧ (morphA .CBA).m4Entry .s13 .s23 = 4 ∧
    (morphA .CBA).m4Entry .s23 .s123 = 3 ∧ (morphA .CBA).m4Entry .s23 .s12 = 4 ∧ (morphA .CBA).m4Entry .s23 .s13 = 5 ∧ (morphA .CBA).m4Entry .s23 .s23 = 2 := by
  decide

private theorem m4_assign_ACB :
    (morphA .ACB).m4Entry .s123 .s123 = 5 ∧ (morphA .ACB).m4Entry .s123 .s12 = 0 ∧ (morphA .ACB).m4Entry .s123 .s13 = 0 ∧ (morphA .ACB).m4Entry .s123 .s23 = 0 ∧
    (morphA .ACB).m4Entry .s12 .s123 = 3 ∧ (morphA .ACB).m4Entry .s12 .s12 = 5 ∧ (morphA .ACB).m4Entry .s12 .s13 = 4 ∧ (morphA .ACB).m4Entry .s12 .s23 = 2 ∧
    (morphA .ACB).m4Entry .s13 .s123 = 2 ∧ (morphA .ACB).m4Entry .s13 .s12 = 1 ∧ (morphA .ACB).m4Entry .s13 .s13 = 4 ∧ (morphA .ACB).m4Entry .s13 .s23 = 4 ∧
    (morphA .ACB).m4Entry .s23 .s123 = 3 ∧ (morphA .ACB).m4Entry .s23 .s12 = 5 ∧ (morphA .ACB).m4Entry .s23 .s13 = 2 ∧ (morphA .ACB).m4Entry .s23 .s23 = 4 := by
  decide

private theorem m4_assign_BAC :
    (morphA .BAC).m4Entry .s123 .s123 = 5 ∧ (morphA .BAC).m4Entry .s123 .s12 = 0 ∧ (morphA .BAC).m4Entry .s123 .s13 = 0 ∧ (morphA .BAC).m4Entry .s123 .s23 = 0 ∧
    (morphA .BAC).m4Entry .s12 .s123 = 3 ∧ (morphA .BAC).m4Entry .s12 .s12 = 4 ∧ (morphA .BAC).m4Entry .s12 .s13 = 2 ∧ (morphA .BAC).m4Entry .s12 .s23 = 5 ∧
    (morphA .BAC).m4Entry .s13 .s123 = 2 ∧ (morphA .BAC).m4Entry .s13 .s12 = 4 ∧ (morphA .BAC).m4Entry .s13 .s13 = 4 ∧ (morphA .BAC).m4Entry .s13 .s23 = 1 ∧
    (morphA .BAC).m4Entry .s23 .s123 = 3 ∧ (morphA .BAC).m4Entry .s23 .s12 = 2 ∧ (morphA .BAC).m4Entry .s23 .s13 = 4 ∧ (morphA .BAC).m4Entry .s23 .s23 = 5 := by
  decide

private theorem m4_assign_BCA :
    (morphA .BCA).m4Entry .s123 .s123 = 5 ∧ (morphA .BCA).m4Entry .s123 .s12 = 0 ∧ (morphA .BCA).m4Entry .s123 .s13 = 0 ∧ (morphA .BCA).m4Entry .s123 .s23 = 0 ∧
    (morphA .BCA).m4Entry .s12 .s123 = 3 ∧ (morphA .BCA).m4Entry .s12 .s12 = 2 ∧ (morphA .BCA).m4Entry .s12 .s13 = 4 ∧ (morphA .BCA).m4Entry .s12 .s23 = 5 ∧
    (morphA .BCA).m4Entry .s13 .s123 = 2 ∧ (morphA .BCA).m4Entry .s13 .s12 = 4 ∧ (morphA .BCA).m4Entry .s13 .s13 = 4 ∧ (morphA .BCA).m4Entry .s13 .s23 = 1 ∧
    (morphA .BCA).m4Entry .s23 .s123 = 3 ∧ (morphA .BCA).m4Entry .s23 .s12 = 4 ∧ (morphA .BCA).m4Entry .s23 .s13 = 2 ∧ (morphA .BCA).m4Entry .s23 .s23 = 5 := by
  decide

private theorem m4_assign_CAB :
    (morphA .CAB).m4Entry .s123 .s123 = 5 ∧ (morphA .CAB).m4Entry .s123 .s12 = 0 ∧ (morphA .CAB).m4Entry .s123 .s13 = 0 ∧ (morphA .CAB).m4Entry .s123 .s23 = 0 ∧
    (morphA .CAB).m4Entry .s12 .s123 = 3 ∧ (morphA .CAB).m4Entry .s12 .s12 = 5 ∧ (morphA .CAB).m4Entry .s12 .s13 = 2 ∧ (morphA .CAB).m4Entry .s12 .s23 = 4 ∧
    (morphA .CAB).m4Entry .s13 .s123 = 2 ∧ (morphA .CAB).m4Entry .s13 .s12 = 1 ∧ (morphA .CAB).m4Entry .s13 .s13 = 4 ∧ (morphA .CAB).m4Entry .s13 .s23 = 4 ∧
    (morphA .CAB).m4Entry .s23 .s123 = 3 ∧ (morphA .CAB).m4Entry .s23 .s12 = 5 ∧ (morphA .CAB).m4Entry .s23 .s13 = 4 ∧ (morphA .CAB).m4Entry .s23 .s23 = 2 := by
  decide

/-- **Section 8 Exact `M₃` Matrices, Characteristic Polynomials, and Recurrences:**
    For all 6 assignments, `d_k := u_{k+1} - 5 u_k` satisfies the exact `M₃` characteristic
    polynomial recurrence:
    - `ABC` (`M₃` charpoly `(x - 2)(x² - 7x - 34)`) and `CBA` (`M₃` charpoly `(x + 2)(x² - 7x - 34)`):
      both yield the identical unfixed-residue sequence `u_k` satisfying `d_{k+2} = 7 d_{k+1} + 34 d_k`!
    - `ACB` and `BAC` (`M₃` charpoly `x³ - 13x² + 34x - 68`): `d_{k+3} = 13 d_{k+2} - 34 d_{k+1} + 68 d_k`.
    - `BCA` and `CAB` (`M₃` charpoly `x³ - 11x² + 68`): `d_{k+3} = 11 d_{k+2} - 68 d_k`. -/
theorem assign_toeplitz_M3_exact :
    -- Exact M₃ entries for all 6 assignments
    ((morphA .ABC).m4Entry .s12 .s12 = 4 ∧ (morphA .ABC).m4Entry .s12 .s13 = 5 ∧ (morphA .ABC).m4Entry .s12 .s23 = 2 ∧
     (morphA .ABC).m4Entry .s13 .s12 = 4 ∧ (morphA .ABC).m4Entry .s13 .s13 = 1 ∧ (morphA .ABC).m4Entry .s13 .s23 = 4 ∧
     (morphA .ABC).m4Entry .s23 .s12 = 2 ∧ (morphA .ABC).m4Entry .s23 .s13 = 5 ∧ (morphA .ABC).m4Entry .s23 .s23 = 4) ∧
    ((morphA .CBA).m4Entry .s12 .s12 = 2 ∧ (morphA .CBA).m4Entry .s12 .s13 = 5 ∧ (morphA .CBA).m4Entry .s12 .s23 = 4 ∧
     (morphA .CBA).m4Entry .s13 .s12 = 4 ∧ (morphA .CBA).m4Entry .s13 .s13 = 1 ∧ (morphA .CBA).m4Entry .s13 .s23 = 4 ∧
     (morphA .CBA).m4Entry .s23 .s12 = 4 ∧ (morphA .CBA).m4Entry .s23 .s13 = 5 ∧ (morphA .CBA).m4Entry .s23 .s23 = 2) ∧
    ((morphA .ACB).m4Entry .s12 .s12 = 5 ∧ (morphA .ACB).m4Entry .s12 .s13 = 4 ∧ (morphA .ACB).m4Entry .s12 .s23 = 2 ∧
     (morphA .ACB).m4Entry .s13 .s12 = 1 ∧ (morphA .ACB).m4Entry .s13 .s13 = 4 ∧ (morphA .ACB).m4Entry .s13 .s23 = 4 ∧
     (morphA .ACB).m4Entry .s23 .s12 = 5 ∧ (morphA .ACB).m4Entry .s23 .s13 = 2 ∧ (morphA .ACB).m4Entry .s23 .s23 = 4) ∧
    ((morphA .BAC).m4Entry .s12 .s12 = 4 ∧ (morphA .BAC).m4Entry .s12 .s13 = 2 ∧ (morphA .BAC).m4Entry .s12 .s23 = 5 ∧
     (morphA .BAC).m4Entry .s13 .s12 = 4 ∧ (morphA .BAC).m4Entry .s13 .s13 = 4 ∧ (morphA .BAC).m4Entry .s13 .s23 = 1 ∧
     (morphA .BAC).m4Entry .s23 .s12 = 2 ∧ (morphA .BAC).m4Entry .s23 .s13 = 4 ∧ (morphA .BAC).m4Entry .s23 .s23 = 5) ∧
    ((morphA .BCA).m4Entry .s12 .s12 = 2 ∧ (morphA .BCA).m4Entry .s12 .s13 = 4 ∧ (morphA .BCA).m4Entry .s12 .s23 = 5 ∧
     (morphA .BCA).m4Entry .s13 .s12 = 4 ∧ (morphA .BCA).m4Entry .s13 .s13 = 4 ∧ (morphA .BCA).m4Entry .s13 .s23 = 1 ∧
     (morphA .BCA).m4Entry .s23 .s12 = 4 ∧ (morphA .BCA).m4Entry .s23 .s13 = 2 ∧ (morphA .BCA).m4Entry .s23 .s23 = 5) ∧
    ((morphA .CAB).m4Entry .s12 .s12 = 5 ∧ (morphA .CAB).m4Entry .s12 .s13 = 2 ∧ (morphA .CAB).m4Entry .s12 .s23 = 4 ∧
     (morphA .CAB).m4Entry .s13 .s12 = 1 ∧ (morphA .CAB).m4Entry .s13 .s13 = 4 ∧ (morphA .CAB).m4Entry .s13 .s23 = 4 ∧
     (morphA .CAB).m4Entry .s23 .s12 = 5 ∧ (morphA .CAB).m4Entry .s23 .s13 = 4 ∧ (morphA .CAB).m4Entry .s23 .s23 = 2) ∧
    -- Exact recurrences for all k ≥ 0
    (∀ k, (morphA .ABC).unfixedCount k = (morphA .CBA).unfixedCount k ∧
          ((morphA .ABC).unfixedCount (k + 3) : Int) =
            12 * (morphA .ABC).unfixedCount (k + 2) - (morphA .ABC).unfixedCount (k + 1) - 170 * (morphA .ABC).unfixedCount k) ∧
    (∀ k, ((morphA .ACB).unfixedCount (k + 4) : Int) =
            18 * (morphA .ACB).unfixedCount (k + 3) - 99 * (morphA .ACB).unfixedCount (k + 2) +
            238 * (morphA .ACB).unfixedCount (k + 1) - 340 * (morphA .ACB).unfixedCount k ∧
          ((morphA .BAC).unfixedCount (k + 4) : Int) =
            18 * (morphA .BAC).unfixedCount (k + 3) - 99 * (morphA .BAC).unfixedCount (k + 2) +
            238 * (morphA .BAC).unfixedCount (k + 1) - 340 * (morphA .BAC).unfixedCount k) ∧
    (∀ k, ((morphA .BCA).unfixedCount (k + 4) : Int) =
            16 * (morphA .BCA).unfixedCount (k + 3) - 55 * (morphA .BCA).unfixedCount (k + 2) -
            68 * (morphA .BCA).unfixedCount (k + 1) + 340 * (morphA .BCA).unfixedCount k ∧
          ((morphA .CAB).unfixedCount (k + 4) : Int) =
            16 * (morphA .CAB).unfixedCount (k + 3) - 55 * (morphA .CAB).unfixedCount (k + 2) -
            68 * (morphA .CAB).unfixedCount (k + 1) + 340 * (morphA .CAB).unfixedCount k) := by
  have habc_vec : ∀ k,
      let v := (morphA .ABC).unfixedVec k
      v.2.1 = v.2.2.2 ∧ (morphA .CBA).unfixedVec k = v := by
    intro k
    induction k with
    | zero => simp [Morph18.unfixedVec]
    | succ k ih =>
      rcases hv : (morphA .ABC).unfixedVec k with ⟨v0, v1, v2, v3⟩
      rw [hv] at ih
      rcases ih with ⟨hsym, hcba⟩
      dsimp only at hsym
      simp only [Morph18.unfixedVec, hv, hcba, m4_assign_ABC, m4_assign_CBA]
      constructor
      · omega
      · refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega
  have hstep_let : ∀ (M : Morph18) (r11 r12 r13 r21 r22 r23 r31 r32 r33 : Nat),
      (M.m4Entry .s123 .s123 = 5 ∧ M.m4Entry .s123 .s12 = 0 ∧ M.m4Entry .s123 .s13 = 0 ∧ M.m4Entry .s123 .s23 = 0 ∧
       M.m4Entry .s12 .s123 = 3 ∧ M.m4Entry .s12 .s12 = r11 ∧ M.m4Entry .s12 .s13 = r12 ∧ M.m4Entry .s12 .s23 = r13 ∧
       M.m4Entry .s13 .s123 = 2 ∧ M.m4Entry .s13 .s12 = r21 ∧ M.m4Entry .s13 .s13 = r22 ∧ M.m4Entry .s13 .s23 = r23 ∧
       M.m4Entry .s23 .s123 = 3 ∧ M.m4Entry .s23 .s12 = r31 ∧ M.m4Entry .s23 .s13 = r32 ∧ M.m4Entry .s23 .s23 = r33) →
      ∀ k v0 v1 v2 v3, M.unfixedVec k = (v0, v1, v2, v3) →
        ∃ a0 a1 a2 a3,
          a0 = 5 * v0 ∧
          a1 = 3 * v0 + r11 * v1 + r12 * v2 + r13 * v3 ∧
          a2 = 2 * v0 + r21 * v1 + r22 * v2 + r23 * v3 ∧
          a3 = 3 * v0 + r31 * v1 + r32 * v2 + r33 * v3 ∧
          M.unfixedVec (k + 1) = (a0, a1, a2, a3) := by
    intro M r11 r12 r13 r21 r22 r23 r31 r32 r33 hm k v0 v1 v2 v3 hv
    refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
    simp only [Morph18.unfixedVec, hv, hm, Nat.zero_mul, Nat.add_zero]
  refine ⟨by simp [m4_assign_ABC], by simp [m4_assign_CBA], by simp [m4_assign_ACB],
          by simp [m4_assign_BAC], by simp [m4_assign_BCA], by simp [m4_assign_CAB], ?_, ?_, ?_⟩
  · intro k
    have hvec := habc_vec k
    rcases hv0 : (morphA .ABC).unfixedVec k with ⟨v0, v1, v2, v3⟩
    rw [hv0] at hvec
    dsimp only at hvec
    refine ⟨by simp [Morph18.unfixedCount, hv0, hvec.2], ?_⟩
    obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hv1⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_ABC k _ _ _ _ hv0
    obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hv2⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_ABC (k + 1) _ _ _ _ hv1
    obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hv3⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_ABC (k + 2) _ _ _ _ hv2
    simp only [Morph18.unfixedCount, hv0, hv1, hv2, hv3]
    omega
  · intro k
    constructor
    · rcases hv0 : (morphA .ACB).unfixedVec k with ⟨v0, v1, v2, v3⟩
      obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hv1⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_ACB k _ _ _ _ hv0
      obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hv2⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_ACB (k + 1) _ _ _ _ hv1
      obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hv3⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_ACB (k + 2) _ _ _ _ hv2
      obtain ⟨d0, d1, d2, d3, hd0, hd1, hd2, hd3, hv4⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_ACB (k + 3) _ _ _ _ hv3
      simp only [Morph18.unfixedCount, hv0, hv1, hv2, hv3, hv4]
      omega
    · rcases hv0 : (morphA .BAC).unfixedVec k with ⟨v0, v1, v2, v3⟩
      obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hv1⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_BAC k _ _ _ _ hv0
      obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hv2⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_BAC (k + 1) _ _ _ _ hv1
      obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hv3⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_BAC (k + 2) _ _ _ _ hv2
      obtain ⟨d0, d1, d2, d3, hd0, hd1, hd2, hd3, hv4⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_BAC (k + 3) _ _ _ _ hv3
      simp only [Morph18.unfixedCount, hv0, hv1, hv2, hv3, hv4]
      omega
  · intro k
    constructor
    · rcases hv0 : (morphA .BCA).unfixedVec k with ⟨v0, v1, v2, v3⟩
      obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hv1⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_BCA k _ _ _ _ hv0
      obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hv2⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_BCA (k + 1) _ _ _ _ hv1
      obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hv3⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_BCA (k + 2) _ _ _ _ hv2
      obtain ⟨d0, d1, d2, d3, hd0, hd1, hd2, hd3, hv4⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_BCA (k + 3) _ _ _ _ hv3
      simp only [Morph18.unfixedCount, hv0, hv1, hv2, hv3, hv4]
      omega
    · rcases hv0 : (morphA .CAB).unfixedVec k with ⟨v0, v1, v2, v3⟩
      obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hv1⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_CAB k _ _ _ _ hv0
      obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hv2⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_CAB (k + 1) _ _ _ _ hv1
      obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hv3⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_CAB (k + 2) _ _ _ _ hv2
      obtain ⟨d0, d1, d2, d3, hd0, hd1, hd2, hd3, hv4⟩ := hstep_let _ _ _ _ _ _ _ _ _ _ m4_assign_CAB (k + 3) _ _ _ _ hv3
      simp only [Morph18.unfixedCount, hv0, hv1, hv2, hv3, hv4]
      omega

/-! #### Exact Factor Sets for ALL 6 Assignments: Identical for L ≤ 58, Diverge at L = 59, Θ-Duality -/

def Morph18.OccursAtM (M : Morph18) (w : List Sym) (i : Nat) : Prop :=
  ∀ t (ht : t < w.length), M.seq (i + t) = w[t]

def Morph18.IsFactorM (M : Morph18) (w : List Sym) : Prop :=
  ∃ i, M.OccursAtM w i

def phiBlockA (a : Assign) (x : Sym) : List Sym := phiBlock (permA a x)
def phiA (a : Assign) (u : List Sym) : List Sym := u.flatMap (phiBlockA a)

theorem phiA_length (a : Assign) (u : List Sym) : (phiA a u).length = 18 * u.length := by
  induction u with
  | nil => simp [phiA]
  | cons x xs ih =>
    simp only [phiA, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have hb : (phiBlockA a x).length = 18 := by cases a <;> cases x <;> rfl
    rw [hb, ih]; omega

theorem phiA_eq_phi_map (a : Assign) (u : List Sym) :
    phiA a u = phi (u.map (permA a)) := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    simp only [phiA, phi, phiBlockA, List.flatMap_cons, List.map_cons]
    congr 1

theorem occursAtM_phiA_123 (a : Assign) {u : List Sym} {i : Nat}
    (hu : (morphA a).OccursAtM u i) :
    (morphA a).OccursAtM (phiA a u ++ [Sym.s1, Sym.s2, Sym.s3]) (18 * i) := by
  intro t ht
  rw [List.length_append, phiA_length] at ht
  simp only [List.length_cons, List.length_nil] at ht
  by_cases hlt : t < 18 * u.length
  · rw [List.getElem_append_left (by rw [phiA_length]; exact hlt)]
    have hq : t / 18 < u.length := by omega
    have hr : t % 18 < 18 := Nat.mod_lt t (by omega)
    have e : 18 * i + t = 18 * (i + t / 18) + t % 18 := by omega
    rw [e, (morphA a).seq_18 _ _ hr, hu (t / 18) hq]
    have hget : (phiA a u)[t]'(by rw [phiA_length]; exact hlt) = col (t % 18) (permA a u[t / 18]) := by
      simp only [phiA_eq_phi_map]
      rw [phi_getElem (u.map (permA a)) t (by rw [phi_length, List.length_map]; exact hlt)]
      simp
    rw [hget]; rfl
  · rw [List.getElem_append_right (by rw [phiA_length]; omega)]
    have hrem : t - 18 * u.length = 0 ∨ t - 18 * u.length = 1 ∨ t - 18 * u.length = 2 := by omega
    have e0 : 18 * i + t = 18 * (i + u.length) + (t - 18 * u.length) := by omega
    rw [e0, (morphA a).seq_18 _ _ (by omega)]
    have hlen : (phiA a u).length = 18 * u.length := phiA_length a u
    rcases hrem with h0 | h1 | h2
    · simp only [hlen, h0, List.getElem_cons_zero]
      change col 0 (permA a ((morphA a).seq (i + u.length))) = .s1
      cases permA a ((morphA a).seq (i + u.length)) <;> rfl
    · simp only [hlen, h1, List.getElem_cons_succ, List.getElem_cons_zero]
      change col 1 (permA a ((morphA a).seq (i + u.length))) = .s2
      cases permA a ((morphA a).seq (i + u.length)) <;> rfl
    · simp only [hlen, h2, List.getElem_cons_succ, List.getElem_cons_zero]
      change col 2 (permA a ((morphA a).seq (i + u.length))) = .s3
      cases permA a ((morphA a).seq (i + u.length)) <;> rfl

/-- All 9 pairs of `Sym × Sym` occur in `morphA a` (within the first 54 letters!) for EVERY assignment a. -/
theorem assign_all_pairs_occur (a : Assign) (x y : Sym) :
    ∃ i < 53, (morphA a).seq i = x ∧ (morphA a).seq (i + 1) = y := by
  have hchk : Assign.all.all (fun a => forAllSym (fun x => forAllSym (fun y =>
      (List.range 53).any (fun i =>
        (morphA a).seqSmall i == x && (morphA a).seqSmall (i + 1) == y)))) = true := by
    decide
  have ha : a ∈ Assign.all := by cases a <;> decide
  have h1 := forAllSym_spec (forAllSym_spec (List.all_eq_true.mp hchk a ha) x) y
  rw [List.any_eq_true] at h1
  obtain ⟨i, hi_mem, hi_eq⟩ := h1
  have hi : i < 53 := List.mem_range.mp hi_mem
  simp only [Bool.and_eq_true, beq_iff_eq] at hi_eq
  refine ⟨i, hi, ?_, ?_⟩
  · rw [(morphA a).seq_eq_small i (by omega)]; exact hi_eq.1
  · rw [(morphA a).seq_eq_small (i + 1) (by omega)]; exact hi_eq.2

/-- O(1) decision tree for the 36 length-4 factors of `x` (S₃-invariant!). -/
def isF4A : Sym → Sym → Sym → Sym → Bool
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

/-- Exact 4-factor language is identical across all 6 assignments and S₃-invariant! -/
theorem assign_L4_invariant (a b : Assign) {u : List Sym} (hlen : u.length = 4)
    (hu : (morphA a).IsFactorM u) :
    (morphA b).IsFactorM (u.map (fun x => invPermA b (permA a x))) := by
  obtain ⟨i, hi⟩ := hu
  let x0 := permA a ((morphA a).seq (i / 18))
  let x1 := permA a ((morphA a).seq (i / 18 + 1))
  let r := i % 18
  -- Fast 2-stage check: (1) every col2 4-window is in isF4A, (2) isF4A is S₃-invariant,
  -- (3) every isF4A 4-tuple occurs in col2! (Total < 1,100 checks instead of 1,000,000!)
  have hcol2_in : forAllSym (fun x0 => forAllSym (fun x1 => forAllNat 18 (fun r =>
      isF4A (col2 x0 x1 r) (col2 x0 x1 (r + 1)) (col2 x0 x1 (r + 2)) (col2 x0 x1 (r + 3))))) = true := by
    decide
  have hf4_s3 : Assign.all.all (fun a => Assign.all.all (fun b =>
      forAllSym (fun c0 => forAllSym (fun c1 => forAllSym (fun c2 => forAllSym (fun c3 =>
        !isF4A c0 c1 c2 c3 ||
        isF4A (invPermA b (permA a c0)) (invPermA b (permA a c1))
              (invPermA b (permA a c2)) (invPermA b (permA a c3)))))))) = true := by
    decide
  have hf4_real : forAllSym (fun c0 => forAllSym (fun c1 => forAllSym (fun c2 => forAllSym (fun c3 =>
      !isF4A c0 c1 c2 c3 ||
      Sym.all.any (fun y0 => Sym.all.any (fun y1 => (List.range 18).any (fun r' =>
        col2 y0 y1 r' == c0 && col2 y0 y1 (r' + 1) == c1 &&
        col2 y0 y1 (r' + 2) == c2 && col2 y0 y1 (r' + 3) == c3))))))) = true := by
    decide
  have h1 := forAllNat_spec (forAllSym_spec (forAllSym_spec hcol2_in x0) x1) r (Nat.mod_lt i (by omega))
  have ha : a ∈ Assign.all := by cases a <;> decide
  have hb : b ∈ Assign.all := by cases b <;> decide
  have h2 := forAllSym_spec (forAllSym_spec (forAllSym_spec (forAllSym_spec
    (List.all_eq_true.mp (List.all_eq_true.mp hf4_s3 a ha) b hb)
    (col2 x0 x1 r)) (col2 x0 x1 (r + 1))) (col2 x0 x1 (r + 2))) (col2 x0 x1 (r + 3))
  simp only [h1, Bool.not_true, Bool.false_or] at h2
  have h3 := forAllSym_spec (forAllSym_spec (forAllSym_spec (forAllSym_spec hf4_real
    (invPermA b (permA a (col2 x0 x1 r)))) (invPermA b (permA a (col2 x0 x1 (r + 1)))))
    (invPermA b (permA a (col2 x0 x1 (r + 2))))) (invPermA b (permA a (col2 x0 x1 (r + 3))))
  simp only [h2, Bool.not_true, Bool.false_or] at h3
  rw [List.any_eq_true] at h3; obtain ⟨y0, _, h3⟩ := h3
  rw [List.any_eq_true] at h3; obtain ⟨y1, _, h3⟩ := h3
  rw [List.any_eq_true] at h3; obtain ⟨r', hr'_mem, hmatch⟩ := h3
  have hr' : r' < 18 := List.mem_range.mp hr'_mem
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩ := hmatch
  obtain ⟨q, _, hq0, hq1⟩ := assign_all_pairs_occur b (invPermA b y0) (invPermA b y1)
  refine ⟨18 * q + r', ?_⟩
  intro t ht
  rw [List.length_map] at ht
  rw [List.getElem_map]
  have hseq_b : (morphA b).seq (18 * q + r' + t) = col2 y0 y1 (r' + t) := by
    have e : 18 * q + r' + t = 18 * q + (r' + t) := by omega
    rw [e, (morphA b).seq_twoBlock q (r' + t) (by omega), hq0, hq1]
    unfold Morph18.col2 col2
    change (if r' + t < 18 then col (r' + t) (permA b (invPermA b y0))
            else col (r' + t - 18) (permA b (invPermA b y1))) = _
    rw [permA_inv, permA_inv]
  have hseq_a : u[t] = col2 x0 x1 (r + t) := by
    rw [← hi t ht, (morphA a).seq_twoBlock_add i t (by omega)]
    rfl
  rw [hseq_b, hseq_a]
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simpa using hm0
  · exact hm1
  · exact hm2
  · exact hm3

/-- **Theorem 8.1(2a) (Identical Factor Sets up to Length 58):**
    ALL 6 letter assignments have the **exact same** set of factors of every length `L ≤ 58`! -/
theorem assign_factors_eq_le_58 (a b : Assign) {w : List Sym} (hlen : w.length ≤ 58) :
    (morphA a).IsFactorM w ↔ (morphA b).IsFactorM w := by
  have hdir : ∀ (a b : Assign), (morphA a).IsFactorM w → (morphA b).IsFactorM w := by
    intro a b ⟨i, hi⟩
    let q := i / 18
    let s := i % 18
    -- Extract the length-4 parent factor `u` in `morphA a` starting at `q`
    let u : List Sym := [(morphA a).seq q, (morphA a).seq (q + 1),
                         (morphA a).seq (q + 2), (morphA a).seq (q + 3)]
    have hu_occ : (morphA a).OccursAtM u q := by
      intro t ht
      simp only [u, List.length_cons, List.length_nil] at ht ⊢
      have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> simp
    have hv := assign_L4_invariant a b (u := u) rfl ⟨q, hu_occ⟩
    obtain ⟨q', hq'⟩ := hv
    have hphi_b := occursAtM_phiA_123 b hq'
    have hphi_a := occursAtM_phiA_123 a hu_occ
    -- Notice: `phiA b (u.map (invPermA b ∘ permA a)) = phiA a u` IDENTICALLY!
    have hphi_eq : phiA b (u.map (fun x => invPermA b (permA a x))) = phiA a u := by
      rw [phiA_eq_phi_map, phiA_eq_phi_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _; simp [permA_inv]
    rw [hphi_eq] at hphi_b
    refine ⟨18 * q' + s, ?_⟩
    intro t ht
    have hst : s + t < (phiA a u ++ [Sym.s1, Sym.s2, Sym.s3]).length := by
      rw [List.length_append, phiA_length]; simp [u]; omega
    have h1 := hphi_b (s + t) hst
    have h2 := hphi_a (s + t) hst
    have e1 : 18 * q' + s + t = 18 * q' + (s + t) := by omega
    have e2 : 18 * q + (s + t) = i + t := by omega
    rw [e1, h1, ← h2, e2, hi t ht]
  exact ⟨hdir a b, hdir b a⟩

/-- **Theorem 8.1(1) (Identical Palindromes across All 6 Assignments):**
    Every assignment has the exact same 108 palindromes (max odd 3, max even 36, none ≥ 37)! -/
theorem assign_palindromes_eq (a : Assign) {w : List Sym} (hw : IsPalindrome w) (hne : w ≠ []) :
    (morphA a).IsFactorM w ↔ w ∈ allPalindromes := by
  have habc : ∀ v, (morphA .ABC).IsFactorM v ↔ IsFactor v := by
    intro v
    constructor
    · intro ⟨i, hi⟩
      refine ⟨i, (occursAt_iff v i).mpr fun t ht => ?_⟩
      rw [← morphA_ABC_eq (i + t)]; exact hi t ht
    · intro ⟨i, hi⟩
      rw [occursAt_iff] at hi
      refine ⟨i, fun t ht => ?_⟩
      rw [morphA_ABC_eq (i + t)]; exact hi t ht
  by_cases hlen : w.length ≤ 38
  · rw [assign_factors_eq_le_58 a .ABC (by omega), habc, exact_palindromes_characterization.2.2 w]
    exact ⟨fun h => ⟨h, hw, hne⟩, fun h => h.1⟩
  · -- Any palindrome of length ≥ 39 contains a centered palindromic factor of length 37 or 38!
    constructor
    · intro ⟨i, hi⟩
      exfalso
      let m := if w.length % 2 = 0 then 38 else 37
      have hm_eq : (w.length % 2 = 0 ∧ m = 38) ∨ (w.length % 2 = 1 ∧ m = 37) := by
        dsimp [m]; split
        · exact Or.inl ⟨by assumption, rfl⟩
        · exact Or.inr ⟨by omega, rfl⟩
      have hm_bounds : m = 37 ∨ m = 38 := by omega
      let off := (w.length - m) / 2
      have hoff_sym : 2 * off + m = w.length := by rcases hm_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp [off] <;> omega
      let sub := (w.drop off).take m
      have hsub_len : sub.length = m := by simp [sub]; omega
      have hsub_pal : IsPalindrome sub := by
        unfold IsPalindrome
        apply List.ext_getElem (by simp)
        intro t ht1 _
        rw [List.getElem_reverse]
        have ht_m : t < m := by simp only [List.length_reverse, hsub_len] at ht1; exact ht1
        have h1 : sub[t]'(by omega) = w[off + t]'(by omega) := by simp [sub]
        have h2 : sub[sub.length - 1 - t]'(by omega) = w[off + (m - 1 - t)]'(by omega) := by
          simp [sub, hsub_len]
        rw [h1, h2]
        have hpal_get := congrArg (fun l => l[off + t]?) hw
        rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
            List.getElem?_eq_getElem (by omega), List.getElem_reverse] at hpal_get
        have hidx : w.length - 1 - (off + t) = off + (m - 1 - t) := by omega
        simp only [hidx] at hpal_get
        exact Option.some.inj hpal_get
      have hsub_fac : (morphA a).IsFactorM sub := by
        refine ⟨i + off, ?_⟩
        intro t ht
        rw [hsub_len] at ht
        have e : i + off + t = i + (off + t) := by omega
        rw [e, hi (off + t) (by omega)]
        simp [sub]
      have hsub_abc : IsFactor sub :=
        (habc sub).mp ((assign_factors_eq_le_58 a .ABC (by omega)).mp hsub_fac)
      exact no_palindrome_ge_37 hsub_abc hsub_pal (by omega)
    · intro hmem
      have hfac := ((exact_palindromes_characterization.2.2 w).mp hmem).1
      exact False.elim (no_palindrome_ge_37 hfac hw (by omega))

/-- **Theorem 8.1(2b) (Divergence at Length 59):**
    The explicit length-59 word `w59 = [1] ++ A ++ B ++ C ++ [1, 2, 3, 3]` occurs in `ABC`
    (at index 1943) and does NOT occur in ANY of the other five assignments! -/
def w59 : List Sym :=
  [Sym.s1] ++ phiBlock .s1 ++ phiBlock .s2 ++ phiBlock .s3 ++ [Sym.s1, Sym.s2, Sym.s3, Sym.s3]

theorem w59_length : w59.length = 59 := by decide

theorem assign_diverge_at_59 :
    (morphA .ABC).IsFactorM w59 ∧
    ∀ a : Assign, a ≠ .ABC → ¬ (morphA a).IsFactorM w59 := by
  constructor
  · -- Witness: in ABC, seq[107..111] = [1, 1, 2, 3, 3] ⇒ index 18 * 107 + 17 = 1943 gives w59!
    have hu : (morphA .ABC).OccursAtM [Sym.s1, Sym.s1, Sym.s2, Sym.s3, Sym.s3] 107 := by
      intro t ht
      rw [(morphA .ABC).seq_eq_small (107 + t) (by simp at ht; omega)]
      have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by simp at ht; omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;> decide
    have hphi := occursAtM_phiA_123 .ABC hu
    have hw59_eq :
        ((phiA .ABC [Sym.s1, Sym.s1, Sym.s2, Sym.s3, Sym.s3] ++ [Sym.s1, Sym.s2, Sym.s3]).drop 17).take 59 = w59 := by
      decide
    refine ⟨1943, ?_⟩
    intro t ht
    have ht59 : t < 59 := by rw [w59_length] at ht; exact ht
    have hget : w59[t] = (phiA .ABC [Sym.s1, Sym.s1, Sym.s2, Sym.s3, Sym.s3] ++ [Sym.s1, Sym.s2, Sym.s3])[17 + t]'(by
        rw [List.length_append, phiA_length]; simp; omega) := by
      have h1 := congrArg (fun l => l[t]?) hw59_eq
      rw [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem (by rw [hw59_eq]; exact ht)] at h1
      have h2 := Option.some.inj h1
      simp only [List.getElem_take, List.getElem_drop] at h2
      exact h2.symm
    have e : 1943 + t = 18 * 107 + (17 + t) := by omega
    rw [e]
    exact (hphi (17 + t) (by rw [List.length_append, phiA_length]; simp; omega)).trans hget.symm
  · -- Non-occurrence in any assignment a ≠ ABC!
    intro a hne ⟨i, hi⟩
    have hw0  : w59[0]'(by decide)  = .s1 := by decide
    have hw1  : w59[1]'(by decide)  = .s1 := by decide
    have hw2  : w59[2]'(by decide)  = .s2 := by decide
    have hw3  : w59[3]'(by decide)  = .s3 := by decide
    have hw7  : w59[7]'(by decide)  = .s3 := by decide
    have hw18 : w59[18]'(by decide) = .s1 := by decide
    have hw25 : w59[25]'(by decide) = .s1 := by decide
    have hw36 : w59[36]'(by decide) = .s2 := by decide
    have hw40 : w59[40]'(by decide) = .s3 := by decide
    have hw58 : w59[58]'(by decide) = .s3 := by decide
    -- w59[1..3] = 1, 2, 3 ⇒ by assign_123_iff, (i + 1) % 18 = 0, so i = 18 * q + 17!
    have h123 : (morphA a).seq (i + 1) = .s1 ∧ (morphA a).seq (i + 2) = .s2 ∧ (morphA a).seq (i + 3) = .s3 :=
      ⟨(hi 1 (by decide)).trans hw1, (hi 2 (by decide)).trans hw2, (hi 3 (by decide)).trans hw3⟩
    have hmod := (assign_123_iff a (i + 1)).mp h123
    let q := i / 18
    have hi_eq : i = 18 * q + 17 := by omega
    -- Deduce the 5 parent blocks permA a (seq (q + k)) = [s1, s1, s2, s3, s3]!
    have hp0 : permA a ((morphA a).seq q) = .s1 := by
      have h0 := (hi 0 (by decide)).trans hw0
      have e : i + 0 = 18 * q + 17 := by omega
      rw [e, (morphA a).seq_18 q 17 (by omega)] at h0
      change col 17 (permA a ((morphA a).seq q)) = .s1 at h0
      generalize permA a ((morphA a).seq q) = v at h0 ⊢
      cases v <;> simp [col] at h0 ⊢
    have hp1 : permA a ((morphA a).seq (q + 1)) = .s1 := by
      have h7 := (hi 7 (by decide)).trans hw7
      have h18 := (hi 18 (by decide)).trans hw18
      have e7 : i + 7 = 18 * (q + 1) + 6 := by omega
      have e18 : i + 18 = 18 * (q + 1) + 17 := by omega
      rw [e7, (morphA a).seq_18 (q + 1) 6 (by omega)] at h7
      rw [e18, (morphA a).seq_18 (q + 1) 17 (by omega)] at h18
      change col 6 (permA a ((morphA a).seq (q + 1))) = .s3 at h7
      change col 17 (permA a ((morphA a).seq (q + 1))) = .s1 at h18
      generalize permA a ((morphA a).seq (q + 1)) = v at h7 h18 ⊢
      cases v <;> simp [col] at h7 h18 ⊢
    have hp2 : permA a ((morphA a).seq (q + 2)) = .s2 := by
      have h25 := (hi 25 (by decide)).trans hw25
      have h36 := (hi 36 (by decide)).trans hw36
      have e25 : i + 25 = 18 * (q + 2) + 6 := by omega
      have e36 : i + 36 = 18 * (q + 2) + 17 := by omega
      rw [e25, (morphA a).seq_18 (q + 2) 6 (by omega)] at h25
      rw [e36, (morphA a).seq_18 (q + 2) 17 (by omega)] at h36
      change col 6 (permA a ((morphA a).seq (q + 2))) = .s1 at h25
      change col 17 (permA a ((morphA a).seq (q + 2))) = .s2 at h36
      generalize permA a ((morphA a).seq (q + 2)) = v at h25 h36 ⊢
      cases v <;> simp [col] at h25 h36 ⊢
    have hp3 : permA a ((morphA a).seq (q + 3)) = .s3 := by
      have h40 := (hi 40 (by decide)).trans hw40
      have e40 : i + 40 = 18 * (q + 3) + 3 := by omega
      rw [e40, (morphA a).seq_18 (q + 3) 3 (by omega)] at h40
      change col 3 (permA a ((morphA a).seq (q + 3))) = .s3 at h40
      generalize permA a ((morphA a).seq (q + 3)) = v at h40 ⊢
      cases v <;> simp [col] at h40 ⊢
    have hp4 : permA a ((morphA a).seq (q + 4)) = .s3 := by
      have h58 := (hi 58 (by decide)).trans hw58
      have e58 : i + 58 = 18 * (q + 4) + 3 := by omega
      rw [e58, (morphA a).seq_18 (q + 4) 3 (by omega)] at h58
      change col 3 (permA a ((morphA a).seq (q + 4))) = .s3 at h58
      generalize permA a ((morphA a).seq (q + 4)) = v at h58 ⊢
      cases v <;> simp [col] at h58 ⊢
    -- Thus seq[q..q+4] = [invPermA a s1, invPermA a s1, invPermA a s2, invPermA a s3, invPermA a s3]!
    -- Check that for a ≠ ABC, NO 5-window in col2 matches this 5-tuple!
    have hno5 : Assign.all.all (fun a =>
        a == .ABC ||
        forAllSym (fun x => forAllSym (fun y => forAllNat 18 (fun r =>
          !(col2 x y r == invPermA a .s1 && col2 x y (r + 1) == invPermA a .s1 &&
            col2 x y (r + 2) == invPermA a .s2 && col2 x y (r + 3) == invPermA a .s3 &&
            col2 x y (r + 4) == invPermA a .s3))))) = true := by
      decide
    have ha : a ∈ Assign.all := by cases a <;> decide
    have hchk := List.all_eq_true.mp hno5 a ha
    have hneb : (a == .ABC) = false := beq_false_of_ne hne
    simp only [hneb, Bool.false_or] at hchk
    have h2 := forAllNat_spec (forAllSym_spec (forAllSym_spec hchk
      (permA a ((morphA a).seq (q / 18)))) (permA a ((morphA a).seq (q / 18 + 1))))
      (q % 18) (Nat.mod_lt q (by omega))
    have hc : ∀ t ≤ 4, col2 (permA a ((morphA a).seq (q / 18))) (permA a ((morphA a).seq (q / 18 + 1))) (q % 18 + t) =
        (morphA a).seq (q + t) := by
      intro t ht
      have := (morphA a).seq_twoBlock_add q t (by omega)
      simpa [Morph18.col2, col2, morphA] using this.symm
    have hc0 : col2 (permA a ((morphA a).seq (q / 18))) (permA a ((morphA a).seq (q / 18 + 1))) (q % 18) =
        (morphA a).seq q := by simpa using hc 0 (by omega)
    have hq0 : (morphA a).seq q = invPermA a .s1 := by rw [← hp0, invPermA_perm]
    have hq1 : (morphA a).seq (q + 1) = invPermA a .s1 := by rw [← hp1, invPermA_perm]
    have hq2 : (morphA a).seq (q + 2) = invPermA a .s2 := by rw [← hp2, invPermA_perm]
    have hq3 : (morphA a).seq (q + 3) = invPermA a .s3 := by rw [← hp3, invPermA_perm]
    have hq4 : (morphA a).seq (q + 4) = invPermA a .s3 := by rw [← hp4, invPermA_perm]
    simp [hc0, hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), hc 4 (by omega),
          hq0, hq1, hq2, hq3, hq4] at h2

/-- **Theorem 8.1(3a) (Exact Θ-Duality across All 6 Assignments):**
    `Theta (phiA a u ++ [1,2,3]) = phiA (dualA a) (Theta u) ++ [1,2,3]`,
    and therefore `Theta (L(x_a)) = L(x_(dualA a))`! -/
def tailA (a : Assign) (x : Sym) : List Sym := (phiBlockA a x).drop 3

theorem phiBlockA_eq_123_tail (a : Assign) (x : Sym) :
    phiBlockA a x = [Sym.s1, Sym.s2, Sym.s3] ++ tailA a x := by
  cases a <;> cases x <;> decide

theorem theta_tailA (a : Assign) (x : Sym) :
    theta (tailA a x) = tailA (dualA a) x.flip := by
  cases a <;> cases x <;> decide

theorem phiA_append (a : Assign) (u v : List Sym) :
    phiA a (u ++ v) = phiA a u ++ phiA a v := by
  simp [phiA, List.flatMap_append]

theorem theta_phiA_123 (a : Assign) (u : List Sym) :
    theta (phiA a u ++ [Sym.s1, Sym.s2, Sym.s3]) =
    phiA (dualA a) (theta u) ++ [Sym.s1, Sym.s2, Sym.s3] := by
  induction u with
  | nil => simp [phiA, theta, Sym.flip]
  | cons x xs ih =>
    have h123 : theta [Sym.s1, Sym.s2, Sym.s3] = [Sym.s1, Sym.s2, Sym.s3] := by decide
    have hsplit : phiA a (x :: xs) ++ [Sym.s1, Sym.s2, Sym.s3] =
        ([Sym.s1, Sym.s2, Sym.s3] ++ tailA a x) ++ (phiA a xs ++ [Sym.s1, Sym.s2, Sym.s3]) := by
      simp [phiA, phiBlockA_eq_123_tail, List.append_assoc]
    rw [hsplit, theta_append, ih, theta_append, theta_tailA, h123]
    have hcons : theta (x :: xs) = theta xs ++ [x.flip] := by
      simp [theta, List.reverse_cons]
    rw [hcons, phiA_append]
    simp only [phiA, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      phiBlockA_eq_123_tail, List.append_assoc]

theorem assign_theta_isFactor (a : Assign) (w : List Sym) :
    (morphA a).IsFactorM w → (morphA (dualA a)).IsFactorM (theta w) := by
  induction hn : w.length using Nat.strongRecOn generalizing w with
  | ind n ih =>
    intro hw
    by_cases hle : n ≤ 58
    · -- For all lengths ≤ 58, reuse `assign_factors_eq_le_58` + `theta_isFactor` on ABC!
      have habc : IsFactor w := by
        obtain ⟨i, hi⟩ := (assign_factors_eq_le_58 a .ABC (by omega)).mp hw
        refine ⟨i, (occursAt_iff w i).mpr fun t ht => ?_⟩
        rw [← morphA_ABC_eq (i + t)]; exact hi t ht
      have hth := theta_isFactor habc
      have hth_m : (morphA .ABC).IsFactorM (theta w) := by
        obtain ⟨i, hi⟩ := hth
        rw [occursAt_iff] at hi
        refine ⟨i, fun t ht => ?_⟩
        rw [morphA_ABC_eq (i + t)]; exact hi t ht
      have hth_len : (theta w).length ≤ 58 := by simp [theta]; omega
      exact (assign_factors_eq_le_58 .ABC (dualA a) hth_len).mp hth_m
    · -- For n ≥ 59, lift through `theta_phiA_123` from a strictly shorter parent u!
      obtain ⟨i, hi⟩ := hw
      let q := i / 18
      let s := i % 18
      let k := (s + n) / 18 + 1
      have hk_lt : k < n := by omega
      let u := (List.range k).map (fun t => (morphA a).seq (q + t))
      have hu_len : u.length = k := by simp [u]
      have hu_occ : (morphA a).OccursAtM u q := by
        intro t ht; simp [u]
      have htu : (morphA (dualA a)).IsFactorM (theta u) := ih k hk_lt u hu_len ⟨q, hu_occ⟩
      obtain ⟨q', hq'⟩ := htu
      have hphi_dual := occursAtM_phiA_123 (dualA a) hq'
      rw [← theta_phiA_123 a u] at hphi_dual
      have hphi_a := occursAtM_phiA_123 a hu_occ
      -- `w` is the slice of `V = phiA a u ++ [1,2,3]` at offset `s` of length `n`!
      let V := phiA a u ++ [Sym.s1, Sym.s2, Sym.s3]
      have hV_len : V.length = 18 * k + 3 := by
        simp [V, phiA_length, hu_len]
      have hfit : s + n ≤ V.length := by omega
      -- Therefore `theta w` occurs in `theta V` at offset `V.length - (s + n)`!
      refine ⟨18 * q' + (V.length - (s + n)), ?_⟩
      intro t ht
      have ht_n : t < n := by simp [theta] at ht; omega
      have hpos : V.length - (s + n) + t < (theta V).length := by simp [theta]; omega
      have h1 := hphi_dual (V.length - (s + n) + t) hpos
      have e1 : 18 * q' + (V.length - (s + n)) + t = 18 * q' + (V.length - (s + n) + t) := by omega
      rw [e1, h1]
      -- Now evaluate `(theta V)[V.length - (s + n) + t]` = `(V[s + n - 1 - t]).flip` = `(w[n - 1 - t]).flip` = `(theta w)[t]`!
      have hth_get : ∀ (L : List Sym) (j : Nat) (hj : j < L.length),
          (theta L)[j]'(by simp [theta]; exact hj) = (L[L.length - 1 - j]'(by omega)).flip := by
        intro L j hj
        simp [theta, List.getElem_reverse]
      rw [hth_get V _ (by omega), hth_get w t (by omega)]
      congr 1
      have hidx : V.length - 1 - (V.length - (s + n) + t) = s + (w.length - 1 - t) := by omega
      have h2 := hphi_a (s + (w.length - 1 - t)) (by change s + (w.length - 1 - t) < V.length; omega)
      have e2 : 18 * q + (s + (w.length - 1 - t)) = i + (w.length - 1 - t) := by omega
      rw [e2, hi (w.length - 1 - t) (by omega)] at h2
      simpa only [hidx] using h2.symm

/-! #### Exact Critical Exponents for All 6 Assignments (`40/17` and `763/323`) -/

def symPairFn (v12 v13 v23 : Nat) (a b : Sym) : Nat :=
  match a, b with
  | .s1, .s2 | .s2, .s1 => v12
  | .s1, .s3 | .s3, .s1 => v13
  | .s2, .s3 | .s3, .s2 => v23
  | _, _ => 0

def cfgCBA : Morph18.CEConfig := ⟨7, 40, 17, 323, symPairFn 54 3 3, symPairFn 60 60 111, 10⟩
def cfgACB : Morph18.CEConfig := ⟨7, 40, 17, 102, symPairFn 0 0 17, symPairFn 18 36 18, 10⟩
def cfgBAC : Morph18.CEConfig := ⟨7, 40, 17, 102, symPairFn 0 18 0, symPairFn 35 18 18, 10⟩
def cfgBCA : Morph18.CEConfig := ⟨7, 763, 323, 323, symPairFn 54 3 3, symPairFn 57 114 57, 10⟩
def cfgCAB : Morph18.CEConfig := ⟨7, 763, 323, 323, symPairFn 0 57 0, symPairFn 60 60 111, 10⟩

def allPairs (_ _ : Sym) : Bool := true

theorem ce_CBA_upper {i p r : Nat} (hp : p > 0) (hrep : (morphA .CBA).IsRepM i p r) :
    17 * (p + r) < 40 * p :=
  (morphA .CBA).ce_upper allPairs cfgCBA (by decide) (by decide)
    (by decide) (fun _ => rfl) (morphA_col_injective .CBA)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp hrep

theorem ce_ACB_upper {i p r : Nat} (hp : p > 0) (hrep : (morphA .ACB).IsRepM i p r) :
    17 * (p + r) < 40 * p :=
  (morphA .ACB).ce_upper allPairs cfgACB (by decide) (by decide)
    (by decide) (fun _ => rfl) (morphA_col_injective .ACB)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp hrep

theorem ce_BAC_upper {i p r : Nat} (hp : p > 0) (hrep : (morphA .BAC).IsRepM i p r) :
    17 * (p + r) < 40 * p :=
  (morphA .BAC).ce_upper allPairs cfgBAC (by decide) (by decide)
    (by decide) (fun _ => rfl) (morphA_col_injective .BAC)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp hrep

theorem ce_BCA_upper {i p r : Nat} (hp : p > 0) (hrep : (morphA .BCA).IsRepM i p r) :
    323 * (p + r) < 763 * p :=
  (morphA .BCA).ce_upper allPairs cfgBCA (by decide) (by decide)
    (by decide) (fun _ => rfl) (morphA_col_injective .BCA)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp hrep

theorem ce_CAB_upper {i p r : Nat} (hp : p > 0) (hrep : (morphA .CAB).IsRepM i p r) :
    323 * (p + r) < 763 * p :=
  (morphA .CAB).ce_upper allPairs cfgCAB (by decide) (by decide)
    (by decide) (fun _ => rfl) (morphA_col_injective .CAB)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp hrep

theorem ce_CBA_tight : ∀ a b, b > 0 → 17 * a < 40 * b →
    ∃ i p r, p > 0 ∧ (morphA .CBA).IsRepM i p r ∧ a * p < b * (p + r) := by
  let good : Sym × Sym × Sym × Sym → Bool := fun st =>
    st == (.s2, .s3, .s3, .s2) || st == (.s2, .s1, .s3, .s1) ||
    st == (.s3, .s1, .s2, .s3) || st == (.s1, .s2, .s1, .s3) || st == (.s1, .s3, .s3, .s2)
  have hrep : (morphA .CBA).IsRepM 2 1 1 := by
    intro t ht; have : t = 0 := by omega
    subst this; rw [(morphA .CBA).seq_eq_small 2 (by omega), (morphA .CBA).seq_eq_small 3 (by omega)]; decide
  have hgood0 : good ((morphA .CBA).seq 1, (morphA .CBA).seq 2, (morphA .CBA).seq 3, (morphA .CBA).seq 4) = true := by
    rw [(morphA .CBA).seq_eq_small 1 (by omega), (morphA .CBA).seq_eq_small 2 (by omega),
        (morphA .CBA).seq_eq_small 3 (by omega), (morphA .CBA).seq_eq_small 4 (by omega)]; decide
  exact (morphA .CBA).ce_tight_const (morphA_col_injective .CBA) good 6 (by decide) (by omega) hrep hgood0

theorem ce_ACB_tight : ∀ a b, b > 0 → 17 * a < 40 * b →
    ∃ i p r, p > 0 ∧ (morphA .ACB).IsRepM i p r ∧ a * p < b * (p + r) := by
  let good : Sym × Sym × Sym × Sym → Bool := fun st =>
    st == (.s3, .s1, .s1, .s3) || st == (.s2, .s1, .s3, .s1) || st == (.s2, .s1, .s1, .s3)
  have hrep : (morphA .ACB).IsRepM 41 1 1 := by
    intro t ht; have : t = 0 := by omega
    subst this; rw [(morphA .ACB).seq_eq_small 41 (by omega), (morphA .ACB).seq_eq_small 42 (by omega)]; decide
  have hgood0 : good ((morphA .ACB).seq 40, (morphA .ACB).seq 41, (morphA .ACB).seq 42, (morphA .ACB).seq 43) = true := by
    rw [(morphA .ACB).seq_eq_small 40 (by omega), (morphA .ACB).seq_eq_small 41 (by omega),
        (morphA .ACB).seq_eq_small 42 (by omega), (morphA .ACB).seq_eq_small 43 (by omega)]; decide
  exact (morphA .ACB).ce_tight_const (morphA_col_injective .ACB) good 6 (by decide) (by omega) hrep hgood0

theorem ce_BAC_tight : ∀ a b, b > 0 → 17 * a < 40 * b →
    ∃ i p r, p > 0 ∧ (morphA .BAC).IsRepM i p r ∧ a * p < b * (p + r) := by
  let good : Sym × Sym × Sym × Sym → Bool := fun st =>
    st == (.s3, .s1, .s1, .s3) || st == (.s1, .s3, .s2, .s3) || st == (.s3, .s1, .s2, .s3)
  have hrep : (morphA .BAC).IsRepM 5 1 1 := by
    intro t ht; have : t = 0 := by omega
    subst this; rw [(morphA .BAC).seq_eq_small 5 (by omega), (morphA .BAC).seq_eq_small 6 (by omega)]; decide
  have hgood0 : good ((morphA .BAC).seq 4, (morphA .BAC).seq 5, (morphA .BAC).seq 6, (morphA .BAC).seq 7) = true := by
    rw [(morphA .BAC).seq_eq_small 4 (by omega), (morphA .BAC).seq_eq_small 5 (by omega),
        (morphA .BAC).seq_eq_small 6 (by omega), (morphA .BAC).seq_eq_small 7 (by omega)]; decide
  exact (morphA .BAC).ce_tight_const (morphA_col_injective .BAC) good 6 (by decide) (by omega) hrep hgood0

theorem ce_BCA_tight : ∀ a b, b > 0 → 323 * a < 763 * b →
    ∃ i p r, p > 0 ∧ (morphA .BCA).IsRepM i p r ∧ a * p < b * (p + r) := by
  have hrep : (morphA .BCA).IsRepM 5 1 1 := by
    intro t ht; have : t = 0 := by omega
    subst this; rw [(morphA .BCA).seq_eq_small 5 (by omega), (morphA .BCA).seq_eq_small 6 (by omega)]; decide
  have hL1 : (morphA .BCA).seq 4 = .s3 := by rw [(morphA .BCA).seq_eq_small 4 (by omega)]; decide
  have hL2 : (morphA .BCA).seq 5 = .s1 := by rw [(morphA .BCA).seq_eq_small 5 (by omega)]; decide
  have hR1 : (morphA .BCA).seq 6 = .s1 := by rw [(morphA .BCA).seq_eq_small 6 (by omega)]; decide
  have hR2 : (morphA .BCA).seq 7 = .s3 := by rw [(morphA .BCA).seq_eq_small 7 (by omega)]; decide
  exact (morphA .BCA).ce_tight_period2 (morphA_col_injective .BCA) (i0 := 5) (p0 := 1) (r0 := 1)
    (add1 := 6) (add2 := 9) (by omega) (by omega) hrep hL1 hL2 hR1 hR2 (by decide)

theorem ce_CAB_tight : ∀ a b, b > 0 → 323 * a < 763 * b →
    ∃ i p r, p > 0 ∧ (morphA .CAB).IsRepM i p r ∧ a * p < b * (p + r) := by
  have hrep : (morphA .CAB).IsRepM 41 1 1 := by
    intro t ht; have : t = 0 := by omega
    subst this; rw [(morphA .CAB).seq_eq_small 41 (by omega), (morphA .CAB).seq_eq_small 42 (by omega)]; decide
  have hL1 : (morphA .CAB).seq 40 = .s3 := by rw [(morphA .CAB).seq_eq_small 40 (by omega)]; decide
  have hL2 : (morphA .CAB).seq 41 = .s1 := by rw [(morphA .CAB).seq_eq_small 41 (by omega)]; decide
  have hR1 : (morphA .CAB).seq 42 = .s1 := by rw [(morphA .CAB).seq_eq_small 42 (by omega)]; decide
  have hR2 : (morphA .CAB).seq 43 = .s3 := by rw [(morphA .CAB).seq_eq_small 43 (by omega)]; decide
  exact (morphA .CAB).ce_tight_period2 (morphA_col_injective .CAB) (i0 := 41) (p0 := 1) (r0 := 1)
    (add1 := 6) (add2 := 9) (by omega) (by omega) hrep hL1 hL2 hR1 hR2 (by decide)

/-! #### Exact 4 Symmetry Classes (All 12 `S₃ × {id, rev}` Symmetries) & Bispecial Non-Collapse at L = 7 -/

/-- Helper to certify an occurrence inside the first 324 letters via `seqSmall`. -/
private theorem occursAtM_of_small (M : Morph18) (w : List Sym) (i : Nat)
    (hbound : i + w.length ≤ 324)
    (hchk : forAllNat w.length (fun t => M.seqSmall (i + t) == w.getD t .s1) = true) :
    M.OccursAtM w i := by
  intro t ht
  rw [M.seq_eq_small (i + t) (by omega)]
  have h := beq_iff_eq.mp (forAllNat_spec hchk t ht)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using h

/-- Apply any letter relabeling `π : Sym → Sym` and optional reversal `rev : Bool` to a word. -/
def applySym (π : Sym → Sym) (rev : Bool) (w : List Sym) : List Sym :=
  let w' := w.map π
  if rev then w'.reverse else w'

theorem applySym_length (π : Sym → Sym) (rev : Bool) (w : List Sym) :
    (applySym π rev w).length = w.length := by
  unfold applySym; cases rev <;> simp

/-- Language equivalence up to all 12 symmetries in `S₃ × {id, rev}` (letter permutation and/or reversal). -/
def LangEquiv (M1 M2 : Morph18) : Prop :=
  ∃ (π : Sym → Sym) (rev : Bool),
    (∀ x y, π x = π y → x = y) ∧
    ∀ w, M1.IsFactorM w ↔ M2.IsFactorM (applySym π rev w)

private theorem perm_eq_permA (π : Sym → Sym) (hinj : ∀ x y, π x = π y → x = y) :
    ∃ b : Assign, ∀ x, π x = permA b x := by
  have h12 : π .s1 ≠ π .s2 := fun h => by have := hinj .s1 .s2 h; cases this
  have h13 : π .s1 ≠ π .s3 := fun h => by have := hinj .s1 .s3 h; cases this
  have h23 : π .s2 ≠ π .s3 := fun h => by have := hinj .s2 .s3 h; cases this
  cases e1 : π .s1 <;> cases e2 : π .s2 <;> cases e3 : π .s3 <;>
    simp_all only [ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true]
  · exact ⟨.ABC, fun x => by cases x <;> simp [permA, e1, e2, e3]⟩
  · exact ⟨.ACB, fun x => by cases x <;> simp [permA, e1, e2, e3]⟩
  · exact ⟨.BAC, fun x => by cases x <;> simp [permA, e1, e2, e3]⟩
  · exact ⟨.BCA, fun x => by cases x <;> simp [permA, e1, e2, e3]⟩
  · exact ⟨.CAB, fun x => by cases x <;> simp [permA, e1, e2, e3]⟩
  · exact ⟨.CBA, fun x => by cases x <;> simp [permA, e1, e2, e3]⟩

theorem langEquiv_refl (M : Morph18) : LangEquiv M M :=
  ⟨id, false, fun _ _ h => h, fun w => by simp [applySym]⟩

theorem langEquiv_symm {M1 M2 : Morph18} (h : LangEquiv M1 M2) : LangEquiv M2 M1 := by
  obtain ⟨π, rev, hinj, hiff⟩ := h
  obtain ⟨b, hb⟩ := perm_eq_permA π hinj
  refine ⟨invPermA b, rev, fun x y hxy => by
    have := congrArg (permA b) hxy; simpa [permA_inv] using this, fun w => ?_⟩
  have hinv : applySym π rev (applySym (invPermA b) rev w) = w := by
    have hmap : ∀ u : List Sym, (u.map (invPermA b)).map π = u := by
      intro u; rw [List.map_map]
      have : π ∘ invPermA b = id := funext fun x => by rw [Function.comp, hb, permA_inv]; rfl
      rw [this, List.map_id]
    unfold applySym
    cases rev
    · simp [hmap]
    · simp [List.map_reverse, hmap]
  have h2 := hiff (applySym (invPermA b) rev w)
  rw [hinv] at h2
  exact h2.symm

/-- Every `S₃ × {id, rev}` language equivalence preserves all repetition parameters `(p, r)` (hence exact critical exponent). -/
theorem langEquiv_preserves_rep {M1 M2 : Morph18} (heq : LangEquiv M1 M2)
    {i p r : Nat} (hrep : M1.IsRepM i p r) : ∃ i', M2.IsRepM i' p r := by
  obtain ⟨π, rev, _, hiff⟩ := heq
  let w : List Sym := (List.range (p + r)).map (fun t => M1.seq (i + t))
  have hw_len : w.length = p + r := by simp [w]
  have hw_fac : M1.IsFactorM w := ⟨i, fun t ht => by simp [w]⟩
  obtain ⟨i', hi'⟩ := (hiff w).mp hw_fac
  refine ⟨i', fun t ht => ?_⟩
  have hlen' : (applySym π rev w).length = p + r := by rw [applySym_length, hw_len]
  have e_ip : i' + p + t = i' + (t + p) := by omega
  rw [e_ip, hi' t (by omega), hi' (t + p) (by omega)]
  cases rev with
  | false =>
    simp only [applySym, Bool.false_eq_true, ↓reduceIte, List.getElem_map]
    congr 1
    simp only [w, List.getElem_map, List.getElem_range]
    have e : i + (t + p) = i + p + t := by omega
    rw [e]; exact hrep t ht
  | true =>
    simp only [applySym, ↓reduceIte, List.getElem_reverse, List.length_map, List.getElem_map]
    congr 1
    simp only [w, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    have e1 : i + (p + r - 1 - t) = i + p + (r - 1 - t) := by omega
    have e2 : i + (p + r - 1 - (t + p)) = i + (r - 1 - t) := by omega
    rw [e1, e2]; exact (hrep (r - 1 - t) (by omega)).symm

/-- Universal length-59 witness separating `ACB` (and `BAC`) from `CBA` under ALL 12 `S₃ × {id, rev}` symmetries! -/
def wACB59 : List Sym :=
  [Sym.s1] ++ phiBlock .s1 ++ phiBlock .s3 ++ phiBlock .s2 ++ [Sym.s1, Sym.s2, Sym.s3, Sym.s2]

theorem wACB59_length : wACB59.length = 59 := by decide

theorem wACB59_in_ACB : (morphA .ACB).IsFactorM wACB59 := by
  have hu : (morphA .ACB).OccursAtM [Sym.s1, .s1, .s2, .s3, .s3] 17 :=
    occursAtM_of_small (morphA .ACB) [Sym.s1, .s1, .s2, .s3, .s3] 17 (by decide) (by decide)
  have hphi := occursAtM_phiA_123 .ACB hu
  have hslice :
      ((phiA .ACB [Sym.s1, .s1, .s2, .s3, .s3] ++ [Sym.s1, .s2, .s3]).drop 17).take 59 = wACB59 := by
    decide
  refine ⟨323, fun t ht => ?_⟩
  have ht59 : t < 59 := by rw [wACB59_length] at ht; exact ht
  have hget : wACB59[t] = (phiA .ACB [Sym.s1, .s1, .s2, .s3, .s3] ++ [Sym.s1, .s2, .s3])[17 + t]'(by
      rw [List.length_append, phiA_length]; simp; omega) := by
    have h1 := congrArg (fun l => l[t]?) hslice
    rw [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem (by rw [hslice]; exact ht)] at h1
    have h2 := Option.some.inj h1
    simp only [List.getElem_take, List.getElem_drop] at h2
    exact h2.symm
  have e : 323 + t = 18 * 17 + (17 + t) := by omega
  rw [e]
  exact (hphi (17 + t) (by rw [List.length_append, phiA_length]; simp; omega)).trans hget.symm

theorem wACB59_all12_not_in_CBA (π : Sym → Sym) (rev : Bool)
    (hinj : ∀ x y, π x = π y → x = y) :
    ¬ (morphA .CBA).IsFactorM (applySym π rev wACB59) := by
  obtain ⟨b, hb⟩ := perm_eq_permA π hinj
  have hsym_eq : applySym π rev wACB59 = applySym (permA b) rev wACB59 := by
    unfold applySym
    have hm : wACB59.map π = wACB59.map (permA b) := List.map_congr_left (fun x _ => hb x)
    rw [hm]
  rw [hsym_eq]
  intro ⟨i, hi⟩
  by_cases hspec : (b = .ABC ∧ rev = false) ∨ (b = .CBA ∧ rev = true)
  · rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- Case 1: `applySym (permA .ABC) false wACB59` = `wACB59`
      have hlen1 : (applySym (permA .ABC) false wACB59).length = 59 := by decide
      have hv1 : (applySym (permA .ABC) false wACB59)[1]'(by decide) = .s1 := by decide
      have hv2 : (applySym (permA .ABC) false wACB59)[2]'(by decide) = .s2 := by decide
      have hv3 : (applySym (permA .ABC) false wACB59)[3]'(by decide) = .s3 := by decide
      have h123 : (morphA .CBA).seq (i + 1) = .s1 ∧ (morphA .CBA).seq (i + 2) = .s2 ∧ (morphA .CBA).seq (i + 3) = .s3 :=
        ⟨(hi 1 (by decide)).trans hv1, (hi 2 (by decide)).trans hv2, (hi 3 (by decide)).trans hv3⟩
      have hmod := (assign_123_iff .CBA (i + 1)).mp h123
      let q := i / 18
      have hi_eq : i = 18 * q + 17 := by omega
      have h0 : (morphA .CBA).seq q = .s3 := by
        have h := (hi 0 (by decide)).trans (show (applySym (permA .ABC) false wACB59)[0]'(by decide) = .s1 by decide)
        have e : i + 0 = 18 * q + 17 := by omega
        rw [e, (morphA .CBA).seq_18 q 17 (by omega)] at h
        change col 17 (permA .CBA ((morphA .CBA).seq q)) = .s1 at h
        cases hs : (morphA .CBA).seq q <;> simp [hs, permA, col] at h ⊢
      have h1 : (morphA .CBA).seq (q + 1) = .s3 := by
        have ha := (hi 7 (by decide)).trans (show (applySym (permA .ABC) false wACB59)[7]'(by decide) = .s3 by decide)
        have hb' := (hi 18 (by decide)).trans (show (applySym (permA .ABC) false wACB59)[18]'(by decide) = .s1 by decide)
        have ea : i + 7 = 18 * (q + 1) + 6 := by omega
        have eb : i + 18 = 18 * (q + 1) + 17 := by omega
        rw [ea, (morphA .CBA).seq_18 (q + 1) 6 (by omega)] at ha
        rw [eb, (morphA .CBA).seq_18 (q + 1) 17 (by omega)] at hb'
        change col 6 (permA .CBA ((morphA .CBA).seq (q + 1))) = .s3 at ha
        change col 17 (permA .CBA ((morphA .CBA).seq (q + 1))) = .s1 at hb'
        cases hs : (morphA .CBA).seq (q + 1) <;> simp [hs, permA, col] at ha hb' ⊢
      have h2 : (morphA .CBA).seq (q + 2) = .s1 := by
        have ha := (hi 22 (by decide)).trans (show (applySym (permA .ABC) false wACB59)[22]'(by decide) = .s3 by decide)
        have ea : i + 22 = 18 * (q + 2) + 3 := by omega
        rw [ea, (morphA .CBA).seq_18 (q + 2) 3 (by omega)] at ha
        change col 3 (permA .CBA ((morphA .CBA).seq (q + 2))) = .s3 at ha
        cases hs : (morphA .CBA).seq (q + 2) <;> simp [hs, permA, col] at ha ⊢
      have h3 : (morphA .CBA).seq (q + 3) = .s2 := by
        have ha := (hi 43 (by decide)).trans (show (applySym (permA .ABC) false wACB59)[43]'(by decide) = .s1 by decide)
        have hb' := (hi 54 (by decide)).trans (show (applySym (permA .ABC) false wACB59)[54]'(by decide) = .s2 by decide)
        have ea : i + 43 = 18 * (q + 3) + 6 := by omega
        have eb : i + 54 = 18 * (q + 3) + 17 := by omega
        rw [ea, (morphA .CBA).seq_18 (q + 3) 6 (by omega)] at ha
        rw [eb, (morphA .CBA).seq_18 (q + 3) 17 (by omega)] at hb'
        change col 6 (permA .CBA ((morphA .CBA).seq (q + 3))) = .s1 at ha
        change col 17 (permA .CBA ((morphA .CBA).seq (q + 3))) = .s2 at hb'
        cases hs : (morphA .CBA).seq (q + 3) <;> simp [hs, permA, col] at ha hb' ⊢
      have h4 : (morphA .CBA).seq (q + 4) = .s2 ∨ (morphA .CBA).seq (q + 4) = .s3 := by
        have ha := (hi 58 (by decide)).trans (show (applySym (permA .ABC) false wACB59)[58]'(by decide) = .s2 by decide)
        have ea : i + 58 = 18 * (q + 4) + 3 := by omega
        rw [ea, (morphA .CBA).seq_18 (q + 4) 3 (by omega)] at ha
        change col 3 (permA .CBA ((morphA .CBA).seq (q + 4))) = .s2 at ha
        cases hs : (morphA .CBA).seq (q + 4) <;> simp [hs, permA, col] at ha ⊢
      have hno5 : forAllSym (fun x => forAllSym (fun y => forAllNat 18 (fun r =>
          !(col2 x y r == .s3 && col2 x y (r + 1) == .s3 && col2 x y (r + 2) == .s1 &&
            col2 x y (r + 3) == .s2 && (col2 x y (r + 4) == .s2 || col2 x y (r + 4) == .s3))))) = true := by
        decide
      have hchk := forAllNat_spec (forAllSym_spec (forAllSym_spec hno5
        (permA .CBA ((morphA .CBA).seq (q / 18)))) (permA .CBA ((morphA .CBA).seq (q / 18 + 1))))
        (q % 18) (Nat.mod_lt q (by omega))
      have hc : ∀ t ≤ 4, col2 (permA .CBA ((morphA .CBA).seq (q / 18)))
          (permA .CBA ((morphA .CBA).seq (q / 18 + 1))) (q % 18 + t) = (morphA .CBA).seq (q + t) := by
        intro t ht; have := (morphA .CBA).seq_twoBlock_add q t (by omega); simpa [Morph18.col2, col2, morphA] using this.symm
      have hc0 := hc 0 (by omega); simp only [Nat.add_zero] at hc0
      rcases h4 with h4a | h4b
      · simp [hc0, hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), hc 4 (by omega),
              h0, h1, h2, h3, h4a] at hchk
      · simp [hc0, hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), hc 4 (by omega),
              h0, h1, h2, h3, h4b] at hchk
    · -- Case 2: `applySym (permA .CBA) true wACB59` = `Θ(wACB59)`
      have hv1 : (applySym (permA .CBA) true wACB59)[1]'(by decide) = .s1 := by decide
      have hv2 : (applySym (permA .CBA) true wACB59)[2]'(by decide) = .s2 := by decide
      have hv3 : (applySym (permA .CBA) true wACB59)[3]'(by decide) = .s3 := by decide
      have h123 : (morphA .CBA).seq (i + 1) = .s1 ∧ (morphA .CBA).seq (i + 2) = .s2 ∧ (morphA .CBA).seq (i + 3) = .s3 :=
        ⟨(hi 1 (by decide)).trans hv1, (hi 2 (by decide)).trans hv2, (hi 3 (by decide)).trans hv3⟩
      have hmod := (assign_123_iff .CBA (i + 1)).mp h123
      let q := i / 18
      have hi_eq : i = 18 * q + 17 := by omega
      have h0 : (morphA .CBA).seq q = .s1 ∨ (morphA .CBA).seq q = .s2 := by
        have h := (hi 0 (by decide)).trans (show (applySym (permA .CBA) true wACB59)[0]'(by decide) = .s2 by decide)
        have e : i + 0 = 18 * q + 17 := by omega
        rw [e, (morphA .CBA).seq_18 q 17 (by omega)] at h
        change col 17 (permA .CBA ((morphA .CBA).seq q)) = .s2 at h
        cases hs : (morphA .CBA).seq q <;> simp [hs, permA, col] at h ⊢
      have h1 : (morphA .CBA).seq (q + 1) = .s2 := by
        have ha := (hi 7 (by decide)).trans (show (applySym (permA .CBA) true wACB59)[7]'(by decide) = .s1 by decide)
        have hb' := (hi 18 (by decide)).trans (show (applySym (permA .CBA) true wACB59)[18]'(by decide) = .s2 by decide)
        have ea : i + 7 = 18 * (q + 1) + 6 := by omega
        have eb : i + 18 = 18 * (q + 1) + 17 := by omega
        rw [ea, (morphA .CBA).seq_18 (q + 1) 6 (by omega)] at ha
        rw [eb, (morphA .CBA).seq_18 (q + 1) 17 (by omega)] at hb'
        change col 6 (permA .CBA ((morphA .CBA).seq (q + 1))) = .s1 at ha
        change col 17 (permA .CBA ((morphA .CBA).seq (q + 1))) = .s2 at hb'
        cases hs : (morphA .CBA).seq (q + 1) <;> simp [hs, permA, col] at ha hb' ⊢
      have h2 : (morphA .CBA).seq (q + 2) = .s3 := by
        have ha := (hi 25 (by decide)).trans (show (applySym (permA .CBA) true wACB59)[25]'(by decide) = .s3 by decide)
        have hb' := (hi 36 (by decide)).trans (show (applySym (permA .CBA) true wACB59)[36]'(by decide) = .s1 by decide)
        have ea : i + 25 = 18 * (q + 2) + 6 := by omega
        have eb : i + 36 = 18 * (q + 2) + 17 := by omega
        rw [ea, (morphA .CBA).seq_18 (q + 2) 6 (by omega)] at ha
        rw [eb, (morphA .CBA).seq_18 (q + 2) 17 (by omega)] at hb'
        change col 6 (permA .CBA ((morphA .CBA).seq (q + 2))) = .s3 at ha
        change col 17 (permA .CBA ((morphA .CBA).seq (q + 2))) = .s1 at hb'
        cases hs : (morphA .CBA).seq (q + 2) <;> simp [hs, permA, col] at ha hb' ⊢
      have h3 : (morphA .CBA).seq (q + 3) = .s1 := by
        have ha := (hi 40 (by decide)).trans (show (applySym (permA .CBA) true wACB59)[40]'(by decide) = .s3 by decide)
        have ea : i + 40 = 18 * (q + 3) + 3 := by omega
        rw [ea, (morphA .CBA).seq_18 (q + 3) 3 (by omega)] at ha
        change col 3 (permA .CBA ((morphA .CBA).seq (q + 3))) = .s3 at ha
        cases hs : (morphA .CBA).seq (q + 3) <;> simp [hs, permA, col] at ha ⊢
      have h4 : (morphA .CBA).seq (q + 4) = .s1 := by
        have ha := (hi 58 (by decide)).trans (show (applySym (permA .CBA) true wACB59)[58]'(by decide) = .s3 by decide)
        have ea : i + 58 = 18 * (q + 4) + 3 := by omega
        rw [ea, (morphA .CBA).seq_18 (q + 4) 3 (by omega)] at ha
        change col 3 (permA .CBA ((morphA .CBA).seq (q + 4))) = .s3 at ha
        cases hs : (morphA .CBA).seq (q + 4) <;> simp [hs, permA, col] at ha ⊢
      have hno5 : forAllSym (fun x => forAllSym (fun y => forAllNat 18 (fun r =>
          !((col2 x y r == .s1 || col2 x y r == .s2) && col2 x y (r + 1) == .s2 &&
            col2 x y (r + 2) == .s3 && col2 x y (r + 3) == .s1 && col2 x y (r + 4) == .s1)))) = true := by
        decide
      have hchk := forAllNat_spec (forAllSym_spec (forAllSym_spec hno5
        (permA .CBA ((morphA .CBA).seq (q / 18)))) (permA .CBA ((morphA .CBA).seq (q / 18 + 1))))
        (q % 18) (Nat.mod_lt q (by omega))
      have hc : ∀ t ≤ 4, col2 (permA .CBA ((morphA .CBA).seq (q / 18)))
          (permA .CBA ((morphA .CBA).seq (q / 18 + 1))) (q % 18 + t) = (morphA .CBA).seq (q + t) := by
        intro t ht; have := (morphA .CBA).seq_twoBlock_add q t (by omega); simpa [Morph18.col2, col2, morphA] using this.symm
      have hc0 := hc 0 (by omega); simp only [Nat.add_zero] at hc0
      rcases h0 with h0a | h0b
      · simp [hc0, hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), hc 4 (by omega),
              h0a, h1, h2, h3, h4] at hchk
      · simp [hc0, hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), hc 4 (by omega),
              h0b, h1, h2, h3, h4] at hchk
  · -- Remaining 10 symmetries: NO residue `r < 18` has `[1,2,3]` at every `t` with `(r + t) % 18 = 0`!
    have hv_len : (applySym (permA b) rev wACB59).length = 59 := by
      rw [applySym_length, wACB59_length]
    have hno123 : Assign.all.all (fun b => [false, true].all (fun rev =>
        (b == .ABC && !rev) || (b == .CBA && rev) ||
        forAllNat 18 (fun r =>
          let u := applySym (permA b) rev wACB59
          existsNat 57 (fun t =>
            (r + t) % 18 == 0 &&
            !(u.getD t .s1 == .s1 && u.getD (t + 1) .s1 == .s2 && u.getD (t + 2) .s1 == .s3))))) = true := by
      decide
    have hb_mem : b ∈ Assign.all := by cases b <;> decide
    have hrev_mem : rev ∈ [false, true] := by cases rev <;> decide
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hno123 b hb_mem) rev hrev_mem
    have hnot1 : (b == .ABC && !rev) = false := by
      cases b <;> cases rev <;> first | rfl | exact False.elim (hspec (Or.inl ⟨rfl, rfl⟩))
    have hnot2 : (b == .CBA && rev) = false := by
      cases b <;> cases rev <;> first | rfl | exact False.elim (hspec (Or.inr ⟨rfl, rfl⟩))
    rw [hnot1, hnot2, Bool.false_or, Bool.false_or] at h1
    obtain ⟨t, ht, hbad⟩ := existsNat_spec (forAllNat_spec h1 (i % 18) (Nat.mod_lt i (by omega)))
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hbad
    have hmod0 : (i + t) % 18 = 0 := by omega
    have ⟨s0, s1, s2⟩ := (assign_123_iff .CBA (i + t)).mpr hmod0
    have e0 := (hi t (by omega)).symm.trans s0
    have e1 := (hi (t + 1) (by omega)).symm.trans (by simpa [Nat.add_assoc] using s1)
    have e2 := (hi (t + 2) (by omega)).symm.trans (by simpa [Nat.add_assoc] using s2)
    have g0 : (applySym (permA b) rev wACB59).getD t .s1 = .s1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact e0
    have g1 : (applySym (permA b) rev wACB59).getD (t + 1) .s1 = .s2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact e1
    have g2 : (applySym (permA b) rev wACB59).getD (t + 2) .s1 = .s3 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact e2
    have hbad2 := hbad.2
    rw [g0, g1, g2] at hbad2
    exact absurd hbad2 (by decide)

theorem assign_theta_langEquiv (a : Assign) : LangEquiv (morphA a) (morphA (dualA a)) := by
  refine ⟨Sym.flip, true, fun x y h => by cases x <;> cases y <;> simp [Sym.flip] at h <;> rfl, fun w => ?_⟩
  have hth_eq : applySym Sym.flip true w = theta w := by
    simp [applySym, theta]
  rw [hth_eq]
  constructor
  · exact assign_theta_isFactor a w
  · intro h
    have h2 := assign_theta_isFactor (dualA a) (theta w) h
    have hd : dualA (dualA a) = a := by cases a <;> rfl
    have htt : ∀ u : List Sym, theta (theta u) = u := by
      intro u
      induction u with
      | nil => rfl
      | cons x xs ih =>
        have hc : theta (x :: xs) = theta xs ++ [x.flip] := by simp [theta, List.reverse_cons]
        rw [hc, theta_append, ih]
        simp [theta, Sym.flip_flip]
    rwa [hd, htt w] at h2

/-- **Theorem 8.1(3) (Complete 4-Class Separation up to ALL 12 `S₃ × {id, rev}` Symmetries):**
    Two assignments `a, b` have equivalent factor languages under letter relabeling and/or reversal
    **if and only if** `a = b` or `dualA a = b`. Thus the 6 assignments partition into **exact 4 classes**:
    `{ABC}`, `{CBA}`, `{ACB, BAC}`, and `{BCA, CAB}`! -/
theorem assign_four_distinct_classes (a b : Assign) :
    LangEquiv (morphA a) (morphA b) ↔ (a = b ∨ dualA a = b) := by
  have hABC_ce : ∀ {i p r}, p > 0 → (morphA .ABC).IsRepM i p r → 102 * (p + r) < 239 * p := by
    intro i p r hp hrep
    have hrep0 : IsRep i p r := fun t ht => by
      rw [← morphA_ABC_eq (i + t), ← morphA_ABC_eq (i + p + t)]; exact hrep t ht
    exact critical_exponent_upper hp hrep0
  have hne_ACB_CBA : ¬ LangEquiv (morphA .ACB) (morphA .CBA) := by
    rintro ⟨π, rev, hinj, hiff⟩
    exact wACB59_all12_not_in_CBA π rev hinj ((hiff wACB59).mp wACB59_in_ACB)
  have hne_BAC_CBA : ¬ LangEquiv (morphA .BAC) (morphA .CBA) := by
    intro h
    obtain ⟨π, rev, hinj, hiff⟩ := h
    have hth := assign_theta_isFactor .ACB wACB59 wACB59_in_ACB
    have h2 := (hiff (theta wACB59)).mp hth
    -- `applySym π rev (theta wACB59) = applySym (π ∘ flip) (!rev) wACB59`!
    have hcomp : applySym π rev (theta wACB59) = applySym (fun x => π x.flip) (!rev) wACB59 := by
      unfold applySym theta
      cases rev <;> simp [List.map_reverse, List.map_map, Function.comp]
    rw [hcomp] at h2
    exact wACB59_all12_not_in_CBA (fun x => π x.flip) (!rev)
      (fun x y hxy => by have := hinj _ _ hxy; cases x <;> cases y <;> simp [Sym.flip] at this <;> rfl) h2
  have hne_ABC_other : ∀ {c : Assign}, LangEquiv (morphA .ABC) (morphA c) → c ≠ .ABC → False := by
    intro c heq hc
    have hsym := langEquiv_symm heq
    have hex : ∃ i p r, p > 0 ∧ (morphA c).IsRepM i p r ∧ 239 * p < 102 * (p + r) := by
      cases c with
      | ABC => exact absurd rfl hc
      | CBA => exact ce_CBA_tight 239 102 (by omega) (by decide)
      | ACB => exact ce_ACB_tight 239 102 (by omega) (by decide)
      | BAC => exact ce_BAC_tight 239 102 (by omega) (by decide)
      | BCA => exact ce_BCA_tight 239 102 (by omega) (by decide)
      | CAB => exact ce_CAB_tight 239 102 (by omega) (by decide)
    obtain ⟨i, p, r, hp, hrep, hlt⟩ := hex
    obtain ⟨i', hrep'⟩ := langEquiv_preserves_rep hsym hrep
    have hup := hABC_ce hp hrep'
    omega
  have hne_40_763 : ∀ {c d : Assign}, LangEquiv (morphA c) (morphA d) →
      (c = .BCA ∨ c = .CAB) → (d = .CBA ∨ d = .ACB ∨ d = .BAC) → False := by
    intro c d heq hc hd
    have hex : ∃ i p r, p > 0 ∧ (morphA c).IsRepM i p r ∧ 40 * p < 17 * (p + r) := by
      rcases hc with rfl | rfl
      · exact ce_BCA_tight 40 17 (by omega) (by decide)
      · exact ce_CAB_tight 40 17 (by omega) (by decide)
    obtain ⟨i, p, r, hp, hrep, hlt⟩ := hex
    obtain ⟨i', hrep'⟩ := langEquiv_preserves_rep heq hrep
    have hup : 17 * (p + r) < 40 * p := by
      rcases hd with rfl | rfl | rfl
      · exact ce_CBA_upper hp hrep'
      · exact ce_ACB_upper hp hrep'
      · exact ce_BAC_upper hp hrep'
    omega
  constructor
  · intro heq
    cases a <;> cases b
    all_goals first
      | decide
      | exact False.elim (hne_ABC_other heq (by decide))
      | exact False.elim (hne_ABC_other (langEquiv_symm heq) (by decide))
      | exact False.elim (hne_40_763 heq (by decide) (by decide))
      | exact False.elim (hne_40_763 (langEquiv_symm heq) (by decide) (by decide))
      | exact False.elim (hne_ACB_CBA heq)
      | exact False.elim (hne_ACB_CBA (langEquiv_symm heq))
      | exact False.elim (hne_BAC_CBA heq)
      | exact False.elim (hne_BAC_CBA (langEquiv_symm heq))
  · rintro (rfl | rfl)
    · exact langEquiv_refl _
    · exact assign_theta_langEquiv a

/-- **Theorem 8.1 (Bispecial Non-Collapse at L = 7 for All Five Other Assignments):**
    In contrast to `ABC` (where no length-7 factor has the suffix-colliding pair `{2, 3}` on its
    left or the prefix-colliding pair `{1, 2}` on its right), EVERY other assignment `a ≠ .ABC`
    possesses a length-7 factor with its own block-boundary colliding pair on the left or right! -/
theorem assign_non_collapse_other_5 (a : Assign) (ha : a ≠ .ABC) :
    ∃ w : List Sym, w.length = 7 ∧
      (((morphA a).IsFactorM (invPermA a .s2 :: w) ∧ (morphA a).IsFactorM (invPermA a .s3 :: w)) ∨
       ((morphA a).IsFactorM (w ++ [invPermA a .s1]) ∧ (morphA a).IsFactorM (w ++ [invPermA a .s2]))) := by
  cases a with
  | ABC => exact absurd rfl ha
  | ACB =>
    refine ⟨[.s2, .s1, .s2, .s3, .s2, .s3, .s1], rfl, Or.inr ⟨?_, ?_⟩⟩
    · exact ⟨35, occursAtM_of_small (morphA .ACB) _ 35 (by decide) (by decide)⟩
    · exact ⟨89, occursAtM_of_small (morphA .ACB) _ 89 (by decide) (by decide)⟩
  | BAC =>
    refine ⟨[.s3, .s1, .s2, .s1, .s2, .s3, .s2], rfl, Or.inl ⟨?_, ?_⟩⟩
    · exact ⟨50, occursAtM_of_small (morphA .BAC) _ 50 (by decide) (by decide)⟩
    · exact ⟨14, occursAtM_of_small (morphA .BAC) _ 14 (by decide) (by decide)⟩
  | BCA =>
    refine ⟨[.s1, .s2, .s3, .s3, .s2, .s1, .s2], rfl, Or.inl ⟨?_, ?_⟩⟩
    · exact ⟨53, occursAtM_of_small (morphA .BCA) _ 53 (by decide) (by decide)⟩
    · exact ⟨17, occursAtM_of_small (morphA .BCA) _ 17 (by decide) (by decide)⟩
  | CAB =>
    refine ⟨[.s3, .s1, .s2, .s1, .s2, .s3, .s2], rfl, Or.inl ⟨?_, ?_⟩⟩
    · exact ⟨50, occursAtM_of_small (morphA .CAB) _ 50 (by decide) (by decide)⟩
    · exact ⟨14, occursAtM_of_small (morphA .CAB) _ 14 (by decide) (by decide)⟩
  | CBA =>
    refine ⟨[.s1, .s2, .s3, .s2, .s3, .s1, .s1], rfl, Or.inl ⟨?_, ?_⟩⟩
    · exact ⟨17, occursAtM_of_small (morphA .CBA) _ 17 (by decide) (by decide)⟩
    · exact ⟨71, occursAtM_of_small (morphA .CBA) _ 71 (by decide) (by decide)⟩

/-! ### Section 1.3: All 6 Generator Pairs & Complete Analysis of Sigma–Tau `(rotL, t01)` -/

inductive GenPair where
  | rotL_t01 | rotL_t12 | rotL_t02 | rotR_t01 | rotR_t12 | rotR_t02
  deriving DecidableEq, Repr

def genRot : GenPair → Perm3 → Perm3
  | .rotL_t01 | .rotL_t12 | .rotL_t02 => rotL
  | .rotR_t01 | .rotR_t12 | .rotR_t02 => rotR

def genTr : GenPair → Perm3 → Perm3
  | .rotL_t01 | .rotR_t01 => t01
  | .rotL_t12 | .rotR_t12 => t12
  | .rotL_t02 | .rotR_t02 => t02

def walkCycle (rot tr : Perm3 → Perm3) (moves : List Bool) : List Sym :=
  let rec go (cur : Perm3) : List Bool → List Sym
    | [] => []
    | isS :: rest => [cur.1, cur.2.1, cur.2.2] ++ go (if isS then rot cur else tr cur) rest
  go idPerm3 moves

def genBlock (g : GenPair) : Sym → List Sym
  | .s1 => walkCycle (genRot g) (genTr g) [true, true, false, true, true, false]
  | .s2 => walkCycle (genRot g) (genTr g) [true, false, true, true, false, true]
  | .s3 => walkCycle (genRot g) (genTr g) [false, true, true, false, true, true]

def morphG (g : GenPair) : Morph18 where
  colM r a := (genBlock g a).getD (r % 18) .s1
  colM_mod r a := by simp
  colM_0_s1 := by cases g <;> rfl

section GenKernelSizes
set_option maxRecDepth 8000

/-- Exact 18-kernel sizes for all 6 generator pairs: 24 for `rotL` pairs, 27 for `rotR` pairs. -/
theorem genPair_kernel_sizes :
    maskCount (kernelMaskM (morphG .rotL_t01)) = 24 ∧ kernelClosedMaskM (morphG .rotL_t01) = true ∧
    maskCount (kernelMaskM (morphG .rotL_t12)) = 24 ∧ kernelClosedMaskM (morphG .rotL_t12) = true ∧
    maskCount (kernelMaskM (morphG .rotL_t02)) = 24 ∧ kernelClosedMaskM (morphG .rotL_t02) = true ∧
    maskCount (kernelMaskM (morphG .rotR_t01)) = 27 ∧ kernelClosedMaskM (morphG .rotR_t01) = true ∧
    maskCount (kernelMaskM (morphG .rotR_t12)) = 27 ∧ kernelClosedMaskM (morphG .rotR_t12) = true ∧
    maskCount (kernelMaskM (morphG .rotR_t02)) = 27 ∧ kernelClosedMaskM (morphG .rotR_t02) = true := by
  decide

end GenKernelSizes

/-- **Sigma–Tau Adjacent-Difference Theorem:**
    In both `(rotL, t01)` (sigma–tau) and its Θ-mirror `(rotL, t12)`, NO two adjacent letters
    are EVER equal (`11`, `22`, `33` never occur anywhere in the infinite sequence, so |L₂| = 6)! -/
theorem sigmaTau_no_adjacent_equal (i : Nat) :
    (morphG .rotL_t01).seq i ≠ (morphG .rotL_t01).seq (i + 1) := by
  have hchk : forAllSym (fun a => forAllSym (fun b => forAllNat 18 (fun r =>
      (morphG .rotL_t01).col2 a b r != (morphG .rotL_t01).col2 a b (r + 1)))) = true := by
    decide
  have h := forAllNat_spec (forAllSym_spec (forAllSym_spec hchk
    ((morphG .rotL_t01).seq (i / 18))) ((morphG .rotL_t01).seq (i / 18 + 1)))
    (i % 18) (Nat.mod_lt i (by omega))
  have h0 := (morphG .rotL_t01).seq_twoBlock_add i 0 (by omega)
  have h1 := (morphG .rotL_t01).seq_twoBlock_add i 1 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1]
  exact bne_iff_ne.mp h

theorem rotL_t12_no_adjacent_equal (i : Nat) :
    (morphG .rotL_t12).seq i ≠ (morphG .rotL_t12).seq (i + 1) := by
  have hchk : forAllSym (fun a => forAllSym (fun b => forAllNat 18 (fun r =>
      (morphG .rotL_t12).col2 a b r != (morphG .rotL_t12).col2 a b (r + 1)))) = true := by
    decide
  have h := forAllNat_spec (forAllSym_spec (forAllSym_spec hchk
    ((morphG .rotL_t12).seq (i / 18))) ((morphG .rotL_t12).seq (i / 18 + 1)))
    (i % 18) (Nat.mod_lt i (by omega))
  have h0 := (morphG .rotL_t12).seq_twoBlock_add i 0 (by omega)
  have h1 := (morphG .rotL_t12).seq_twoBlock_add i 1 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1]
  exact bne_iff_ne.mp h

def distinctPairs (a b : Sym) : Bool := a != b

def cfgST : Morph18.CEConfig := ⟨8, 87, 38, 323, symPairFn 3 3 54, symPairFn 133 76 76, 10⟩

private theorem syncBool_rotL_t01 : (morphG .rotL_t01).syncBool distinctPairs 8 = true := by decide

theorem morphG_col_injective (g : GenPair) (x y : Sym)
    (h : ∀ r < 18, (morphG g).colM r x = (morphG g).colM r y) : x = y := by
  have h9 := h 9 (by omega)
  cases g <;> cases x <;> cases y <;> first | rfl | (exfalso; revert h9; decide)

theorem sigmaTau_col_injective (x y : Sym)
    (h : ∀ r < 18, (morphG .rotL_t01).colM r x = (morphG .rotL_t01).colM r y) : x = y :=
  morphG_col_injective .rotL_t01 x y h

/-- Exact mod-18 synchronization length 8 for sigma–tau `(rotL, t01)`. -/
theorem sigmaTau_sync_8 {i j : Nat}
    (heq : ∀ t < 8, (morphG .rotL_t01).seq (i + t) = (morphG .rotL_t01).seq (j + t)) :
    i % 18 = j % 18 :=
  (morphG .rotL_t01).sync_of_bool distinctPairs 8 (by omega) syncBool_rotL_t01
    (fun k => bne_iff_ne.mpr (sigmaTau_no_adjacent_equal k)) heq

/-- **Exact Critical Exponent of Sigma–Tau `(rotL, t01)` = 87/38 (Upper Bound):**
    Every repetition `(i, p, r)` satisfies `38 * (p + r) < 87 * p`. -/
theorem sigmaTau_ce_upper {i p r : Nat} (hp : p > 0) (hrep : (morphG .rotL_t01).IsRepM i p r) :
    38 * (p + r) < 87 * p :=
  (morphG .rotL_t01).ce_upper distinctPairs cfgST (by decide) (by decide)
    syncBool_rotL_t01 (fun k => bne_iff_ne.mpr (sigmaTau_no_adjacent_equal k)) sigmaTau_col_injective
    (by decide) (by decide) (by decide) (by decide) (by decide) hp hrep

/-- **Exact Critical Exponent of Sigma–Tau `(rotL, t01)` = 87/38 (Tightness):**
    For every rational `a/b < 87/38`, there is a repetition with exponent `> a/b`. -/
theorem sigmaTau_ce_tight : ∀ a b, b > 0 → 38 * a < 87 * b →
    ∃ i p r, p > 0 ∧ (morphG .rotL_t01).IsRepM i p r ∧ a * p < b * (p + r) := by
  have hrep : (morphG .rotL_t01).IsRepM 28 2 2 := by
    intro t ht
    have hcases : t = 0 ∨ t = 1 := by omega
    rcases hcases with rfl | rfl <;>
      rw [(morphG .rotL_t01).seq_eq_small _ (by omega), (morphG .rotL_t01).seq_eq_small _ (by omega)] <;>
      decide
  have hL1 : (morphG .rotL_t01).seq 27 = .s2 := by rw [(morphG .rotL_t01).seq_eq_small 27 (by omega)]; decide
  have hL2 : (morphG .rotL_t01).seq 29 = .s3 := by rw [(morphG .rotL_t01).seq_eq_small 29 (by omega)]; decide
  have hR1 : (morphG .rotL_t01).seq 30 = .s1 := by rw [(morphG .rotL_t01).seq_eq_small 30 (by omega)]; decide
  have hR2 : (morphG .rotL_t01).seq 32 = .s2 := by rw [(morphG .rotL_t01).seq_eq_small 32 (by omega)]; decide
  have ht := (morphG .rotL_t01).ce_tight_period2 sigmaTau_col_injective (i0 := 28) (p0 := 2) (r0 := 2)
    (add1 := 10) (add2 := 7) (by omega) (by omega) hrep hL1 hL2 hR1 hR2 (by decide)
  intro a b hb hlt
  exact ht a b hb (by omega)

/-! #### Complete Section 1.3 Proofs for ALL Six Generator Pairs of S₃ -/

theorem morphG_col0 (g : GenPair) (a : Sym) : (morphG g).colM 0 a = .s1 := by
  cases g <;> cases a <;> decide

theorem morphG_col1 (g : GenPair) (a : Sym) : (morphG g).colM 1 a = .s2 := by
  cases g <;> cases a <;> decide

theorem morphG_col2 (g : GenPair) (a : Sym) : (morphG g).colM 2 a = .s3 := by
  cases g <;> cases a <;> decide

/-- `(rotL, t02)` is literally our canonical sequence `Basic.seq`! -/
theorem morphG_rotL_t02_eq_seq (n : Nat) : (morphG .rotL_t02).seq n = seq n := by
  have hcol : ∀ r a, (morphG .rotL_t02).colM r a = col r a := by
    intro r a
    have hchk : forAllNat 18 (fun d => forAllSym (fun a => (morphG .rotL_t02).colM d a == col d a)) = true := by
      decide
    have h1 := beq_iff_eq.mp (forAllSym_spec (forAllNat_spec hchk (r % 18) (Nat.mod_lt r (by omega))) a)
    rw [← (morphG .rotL_t02).colM_mod r a, h1]; simp [col]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [(morphG .rotL_t02).seq_div_mod n, seq_div_mod n, hcol]
    by_cases h0 : n < 18
    · have hd : n / 18 = 0 := Nat.div_eq_of_lt h0
      rw [hd]
      have hs0 : (morphG .rotL_t02).seq 0 = .s1 := by
        rw [(morphG .rotL_t02).seq_eq_small 0 (by omega)]; decide
      rw [hs0, seq_0]
    · rw [ih (n / 18) (Nat.div_lt_self (by omega) (by omega))]

def genKerSize : GenPair → Nat
  | .rotL_t01 | .rotL_t12 | .rotL_t02 => 24
  | _ => 27

/-- Sound & complete 18-kernel characterization for ALL 6 generator pairs (24 for `rotL`, 27 for `rotR`). -/
theorem genPair_kernel_exact (g : GenPair) :
    (kernelListM (morphG g)).Nodup ∧
    (kernelListM (morphG g)).length = genKerSize g ∧
    (∀ g1 g2 : Map3, (∀ q, applyMap g1 ((morphG g).seq q) = applyMap g2 ((morphG g).seq q)) → g1 = g2) ∧
    ∀ m : Map3, m ∈ kernelListM (morphG g) ↔
      ∃ k r, r < 18 ^ k ∧ ∀ q, (morphG g).seq (18 ^ k * q + r) = applyMap m ((morphG g).seq q) := by
  have h1 : ∃ i, (morphG g).seq i = .s1 := ⟨0, by rw [(morphG g).seq_eq_small 0 (by omega)]; cases g <;> decide⟩
  have h2 : ∃ i, (morphG g).seq i = .s2 := ⟨1, by rw [(morphG g).seq_eq_small 1 (by omega)]; cases g <;> decide⟩
  have h3 : ∃ i, (morphG g).seq i = .s3 := ⟨2, by rw [(morphG g).seq_eq_small 2 (by omega)]; cases g <;> decide⟩
  rcases genPair_kernel_sizes with ⟨c0, k0, c1, k1, c2, k2, c3, k3, c4, k4, c5, k5⟩
  have hcl : kernelClosedMaskM (morphG g) = true := by
    cases g with
    | rotL_t01 => exact k0 | rotL_t12 => exact k1 | rotL_t02 => exact k2
    | rotR_t01 => exact k3 | rotR_t12 => exact k4 | rotR_t02 => exact k5
  have hcnt : maskCount (kernelMaskM (morphG g)) = genKerSize g := by
    cases g with
    | rotL_t01 => exact c0 | rotL_t12 => exact c1 | rotL_t02 => exact c2
    | rotR_t01 => exact c3 | rotR_t12 => exact c4 | rotR_t02 => exact c5
  obtain ⟨hnd, hlen, hinj, hiff⟩ := (morphG g).kernel_exact hcl h1 h2 h3
  exact ⟨hnd, hlen.trans hcnt, hinj, hiff⟩

/-- All 6 generator pairs are regular 18-adic Toeplitz sequences! -/
theorem genPair_toeplitz (g : GenPair) (k n q : Nat) (hn : n < 18 ^ k) :
    (morphG g).seq (n + 18 ^ (k + 1) * q) = (morphG g).seq n :=
  (morphG g).toeplitz (morphG_col0 g) k n q hn

/-- No generator-pair sequence ever contains three consecutive identical letters (`111`, `222`, `333`). -/
theorem morphG_no_triple_same (g : GenPair) (i : Nat) :
    ¬ ((morphG g).seq i = (morphG g).seq (i + 1) ∧ (morphG g).seq (i + 1) = (morphG g).seq (i + 2)) := by
  intro ⟨h1, h2⟩
  have hchk : [GenPair.rotL_t01, .rotL_t12, .rotL_t02, .rotR_t01, .rotR_t12, .rotR_t02].all (fun g =>
      forAllSym (fun a => forAllSym (fun b => forAllNat 18 (fun r =>
        !((morphG g).col2 a b r == (morphG g).col2 a b (r + 1) &&
          (morphG g).col2 a b (r + 1) == (morphG g).col2 a b (r + 2)))))) = true := by
    decide
  have hg : g ∈ [GenPair.rotL_t01, .rotL_t12, .rotL_t02, .rotR_t01, .rotR_t12, .rotR_t02] := by
    cases g <;> decide
  have h := forAllNat_spec (forAllSym_spec (forAllSym_spec (List.all_eq_true.mp hchk g hg)
    ((morphG g).seq (i / 18))) ((morphG g).seq (i / 18 + 1))) (i % 18) (Nat.mod_lt i (by omega))
  have e0 := (morphG g).seq_twoBlock_add i 0 (by omega); simp only [Nat.add_zero] at e0
  have e1 := (morphG g).seq_twoBlock_add i 1 (by omega)
  have e2 := (morphG g).seq_twoBlock_add i 2 (by omega)
  rw [e0, e1] at h1; rw [e1, e2] at h2
  simp [h1, h2] at h

/-- Exact 2-factor characterization across all 6 generator pairs:
    `rotL_t01` and `rotL_t12` have exactly the 6 distinct pairs (`|L₂| = 6`);
    the other 4 pairs have all 9 pairs (`|L₂| = 9`). -/
def genPairValid2 : GenPair → Sym → Sym → Bool
  | .rotL_t01 | .rotL_t12 => distinctPairs
  | _ => allPairs

theorem genPair_L2_exact (g : GenPair) (x y : Sym) :
    (morphG g).IsFactorM [x, y] ↔ genPairValid2 g x y = true := by
  constructor
  · rintro ⟨i, hi⟩
    have h0 := hi 0 (by simp); have h1 := hi 1 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
    cases g with
    | rotL_t01 =>
      simp only [genPairValid2, distinctPairs, bne_iff_ne]
      rw [← h0, ← h1]; exact sigmaTau_no_adjacent_equal i
    | rotL_t12 =>
      simp only [genPairValid2, distinctPairs, bne_iff_ne]
      rw [← h0, ← h1]; exact rotL_t12_no_adjacent_equal i
    | rotL_t02 | rotR_t01 | rotR_t12 | rotR_t02 => rfl
  · intro hv
    have hchk : [GenPair.rotL_t01, .rotL_t12, .rotL_t02, .rotR_t01, .rotR_t12, .rotR_t02].all (fun g =>
        forAllSym (fun x => forAllSym (fun y =>
          !genPairValid2 g x y ||
          existsNat 35 (fun i => (morphG g).seqSmall i == x && (morphG g).seqSmall (i + 1) == y)))) = true := by
      decide
    have hg : g ∈ [GenPair.rotL_t01, .rotL_t12, .rotL_t02, .rotR_t01, .rotR_t12, .rotR_t02] := by
      cases g <;> decide
    have h := forAllSym_spec (forAllSym_spec (List.all_eq_true.mp hchk g hg) x) y
    simp only [hv, Bool.not_true, Bool.false_or] at h
    obtain ⟨i, hi, hm⟩ := existsNat_spec h
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    refine ⟨i, fun t ht => ?_⟩
    have ht_cases : t = 0 ∨ t = 1 := by simp at ht; omega
    rcases ht_cases with rfl | rfl
    · rw [Nat.add_zero, (morphG g).seq_eq_small i (by omega)]; exact hm.1
    · rw [(morphG g).seq_eq_small (i + 1) (by omega)]; exact hm.2

/-- Exact Θ-duality pairing among the 6 generator pairs:
    `rotL_t01 ↔ rotL_t12`, `rotR_t01 ↔ rotR_t12`, `rotL_t02 ↔ rotL_t02`, `rotR_t02 ↔ rotR_t02`. -/
def dualG : GenPair → GenPair
  | .rotL_t01 => .rotL_t12 | .rotL_t12 => .rotL_t01 | .rotL_t02 => .rotL_t02
  | .rotR_t01 => .rotR_t12 | .rotR_t12 => .rotR_t01 | .rotR_t02 => .rotR_t02

def phiG (g : GenPair) (u : List Sym) : List Sym := u.flatMap (genBlock g)

theorem genBlock_length (g : GenPair) (a : Sym) : (genBlock g a).length = 18 := by
  cases g <;> cases a <;> decide

theorem phiG_length (g : GenPair) (u : List Sym) : (phiG g u).length = 18 * u.length := by
  induction u with
  | nil => simp [phiG]
  | cons x xs ih =>
    simp only [phiG, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [genBlock_length, ih]; omega

theorem phiG_getElem (g : GenPair) (u : List Sym) (i : Nat) (hi : i < (phiG g u).length) :
    (phiG g u)[i] = (morphG g).colM (i % 18) (u[i / 18]'(by rw [phiG_length] at hi; omega)) := by
  induction u generalizing i with
  | nil => simp [phiG] at hi
  | cons a t ih =>
    have hcons : phiG g (a :: t) = genBlock g a ++ phiG g t := List.flatMap_cons
    simp only [hcons] at hi ⊢
    by_cases h18 : i < 18
    · rw [List.getElem_append_left (by rw [genBlock_length]; exact h18)]
      have hd : i / 18 = 0 := Nat.div_eq_of_lt h18
      have hm : i % 18 = i := Nat.mod_eq_of_lt h18
      simp only [hd, hm, List.getElem_cons_zero, morphG]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [genBlock_length]; exact h18)]
      rfl
    · have hbl : (genBlock g a).length = 18 := genBlock_length g a
      rw [List.getElem_append_right (by omega)]
      have hi' : i - 18 < (phiG g t).length := by rw [List.length_append, hbl] at hi; omega
      have hsub := ih (i - 18) hi'
      have hm : (i - 18) % 18 = i % 18 := by omega
      have hd : i / 18 = (i - 18) / 18 + 1 := by omega
      simp only [hbl, hsub, hm, hd, List.getElem_cons_succ]

theorem occursAtM_phiG_123 (g : GenPair) {u : List Sym} {i : Nat}
    (hu : (morphG g).OccursAtM u i) :
    (morphG g).OccursAtM (phiG g u ++ [Sym.s1, Sym.s2, Sym.s3]) (18 * i) := by
  intro t ht
  rw [List.length_append, phiG_length] at ht; simp at ht
  by_cases hlt : t < 18 * u.length
  · rw [List.getElem_append_left (by rw [phiG_length]; exact hlt)]
    have e : 18 * i + t = 18 * (i + t / 18) + t % 18 := by omega
    rw [e, (morphG g).seq_18 _ _ (Nat.mod_lt t (by omega)), hu (t / 18) (by omega),
        phiG_getElem g u t (by rw [phiG_length]; exact hlt)]
  · rw [List.getElem_append_right (by rw [phiG_length]; omega)]
    have hrem : t - 18 * u.length = 0 ∨ t - 18 * u.length = 1 ∨ t - 18 * u.length = 2 := by omega
    have e0 : 18 * i + t = 18 * (i + u.length) + (t - 18 * u.length) := by omega
    rw [e0, (morphG g).seq_18 _ _ (by omega)]
    have hlen : (phiG g u).length = 18 * u.length := phiG_length g u
    rcases hrem with h0 | h1 | h2
    · simp only [hlen, h0, List.getElem_cons_zero]
      cases g <;> cases (morphG _).seq (i + u.length) <;> decide
    · simp only [hlen, h1, List.getElem_cons_succ, List.getElem_cons_zero]
      cases g <;> cases (morphG _).seq (i + u.length) <;> decide
    · simp only [hlen, h2, List.getElem_cons_succ, List.getElem_cons_zero]
      cases g <;> cases (morphG _).seq (i + u.length) <;> decide

theorem theta_phiG_123 (g : GenPair) (u : List Sym) :
    theta (phiG g u ++ [Sym.s1, Sym.s2, Sym.s3]) =
    phiG (dualG g) (theta u) ++ [Sym.s1, Sym.s2, Sym.s3] := by
  let tailG (g : GenPair) (x : Sym) : List Sym := (genBlock g x).drop 3
  have hblk : ∀ g x, genBlock g x = [Sym.s1, Sym.s2, Sym.s3] ++ tailG g x := by
    intro g x; cases g <;> cases x <;> decide
  have htail : ∀ g x, theta (tailG g x) = tailG (dualG g) x.flip := by
    intro g x; cases g <;> cases x <;> decide
  have h123 : theta [Sym.s1, Sym.s2, Sym.s3] = [Sym.s1, Sym.s2, Sym.s3] := by decide
  induction u with
  | nil => simp [phiG, theta, Sym.flip]
  | cons x xs ih =>
    have hsplit : phiG g (x :: xs) ++ [Sym.s1, Sym.s2, Sym.s3] =
        ([Sym.s1, Sym.s2, Sym.s3] ++ tailG g x) ++ (phiG g xs ++ [Sym.s1, Sym.s2, Sym.s3]) := by
      simp [phiG, hblk, List.append_assoc]
    rw [hsplit, theta_append, ih, theta_append, htail, h123]
    have hcons : theta (x :: xs) = theta xs ++ [x.flip] := by simp [theta, List.reverse_cons]
    rw [hcons]
    simp only [phiG, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hblk, List.append_assoc]

/-- **Section 1.3 Θ-Mirroring Theorem:**
    `Θ(L(morphG g)) = L(morphG (dualG g))` for all 6 generator pairs (mirroring `rotL_t01 ↔ rotL_t12`
    and `rotR_t01 ↔ rotR_t12`, and self-duality of `rotL_t02` and `rotR_t02`)! -/
theorem genPair_theta_isFactor (g : GenPair) (w : List Sym) :
    (morphG g).IsFactorM w → (morphG (dualG g)).IsFactorM (theta w) := by
  induction hn : w.length using Nat.strongRecOn generalizing w with
  | ind n ih =>
    intro hw
    by_cases hle : n ≤ 2
    · -- Base cases n = 0, 1, 2
      cases w with
      | nil => exact ⟨0, fun _ ht => by simp [theta] at ht⟩
      | cons a rest =>
        cases rest with
        | nil =>
          obtain ⟨i, hi⟩ := (genPair_L2_exact (dualG g) a.flip a.flip.inc).mpr (by
            cases g <;> cases a <;> decide)
          refine ⟨i, fun t ht => ?_⟩
          have ht0 : t = 0 := by simp [theta] at ht; omega
          subst ht0; simpa [theta] using hi 0 (by simp)
        | cons b rest' =>
          cases rest' with
          | nil =>
            have hv := (genPair_L2_exact g a b).mp hw
            have hv' : genPairValid2 (dualG g) b.flip a.flip = true := by
              cases g <;> cases a <;> cases b <;> simp_all [genPairValid2, dualG, distinctPairs, allPairs, Sym.flip]
            simpa [theta] using (genPair_L2_exact (dualG g) b.flip a.flip).mpr hv'
          | cons _ _ => simp at hn; omega
    · -- Inductive lifting for n ≥ 3 (k = (s + n)/18 + 1 < n when n ≥ 3? Wait: if s=17, n=3 -> (20)/18+1 = 2 < 3! Works for ALL n ≥ 3!)
      obtain ⟨i, hi⟩ := hw
      let q := i / 18
      let s := i % 18
      let k := (s + n) / 18 + 1
      have hk_lt : k < n := by omega
      let u := (List.range k).map (fun t => (morphG g).seq (q + t))
      have hu_len : u.length = k := by simp [u]
      have hu_occ : (morphG g).OccursAtM u q := fun t ht => by simp [u]
      obtain ⟨q', hq'⟩ := ih k hk_lt u hu_len ⟨q, hu_occ⟩
      have hphi_dual := occursAtM_phiG_123 (dualG g) hq'
      rw [← theta_phiG_123 g u] at hphi_dual
      have hphi_g := occursAtM_phiG_123 g hu_occ
      let V := phiG g u ++ [Sym.s1, Sym.s2, Sym.s3]
      have hV_len : V.length = 18 * k + 3 := by simp [V, phiG_length, hu_len]
      refine ⟨18 * q' + (V.length - (s + n)), fun t ht => ?_⟩
      have ht_n : t < n := by simp [theta] at ht; omega
      have hpos : V.length - (s + n) + t < (theta V).length := by simp [theta]; omega
      have h1 := hphi_dual (V.length - (s + n) + t) hpos
      have e1 : 18 * q' + (V.length - (s + n)) + t = 18 * q' + (V.length - (s + n) + t) := by omega
      rw [e1, h1]
      have hth_get : ∀ (L : List Sym) (j : Nat) (hj : j < L.length),
          (theta L)[j]'(by simp [theta]; exact hj) = (L[L.length - 1 - j]'(by omega)).flip := by
        intro L j hj; simp [theta, List.getElem_reverse]
      rw [hth_get V _ (by omega), hth_get w t (by omega)]
      congr 1
      have hidx : V.length - 1 - (V.length - (s + n) + t) = s + (w.length - 1 - t) := by omega
      have h2 := hphi_g (s + (w.length - 1 - t)) (by change s + (w.length - 1 - t) < V.length; omega)
      have e2 : 18 * q + (s + (w.length - 1 - t)) = i + (w.length - 1 - t) := by omega
      rw [e2, hi (w.length - 1 - t) (by omega)] at h2
      simpa only [hidx] using h2.symm

/-- Exact mod-18 synchronization lengths (upper + non-sync counterexample at L - 1) for ALL 6 generator pairs:
    `rotL_t01`: 8, `rotL_t12`: 8, `rotL_t02`: 7, `rotR_t01`: 7, `rotR_t12`: 7, `rotR_t02`: 9! -/
def genSyncLen : GenPair → Nat
  | .rotL_t01 | .rotL_t12 => 8
  | .rotL_t02 | .rotR_t01 | .rotR_t12 => 7
  | .rotR_t02 => 9

private theorem syncBool_rotL_t12 : (morphG .rotL_t12).syncBool distinctPairs 8 = true := by decide
private theorem syncBool_rotL_t02 : (morphG .rotL_t02).syncBool allPairs 7 = true := by decide
private theorem syncBool_rotR_t01 : (morphG .rotR_t01).syncBool allPairs 7 = true := by decide
private theorem syncBool_rotR_t12 : (morphG .rotR_t12).syncBool allPairs 7 = true := by decide
private theorem syncBool_rotR_t02 : (morphG .rotR_t02).syncBool allPairs 9 = true := by decide

theorem genPair_sync_upper (g : GenPair) {i j : Nat}
    (heq : ∀ t < genSyncLen g, (morphG g).seq (i + t) = (morphG g).seq (j + t)) :
    i % 18 = j % 18 := by
  have hvp : ∀ k, genPairValid2 g ((morphG g).seq k) ((morphG g).seq (k + 1)) = true := by
    intro k
    exact (genPair_L2_exact g _ _).mp ⟨k, fun t ht => by
      have : t = 0 ∨ t = 1 := by simp at ht; omega
      rcases this with rfl | rfl <;> simp⟩
  have hsb : (morphG g).syncBool (genPairValid2 g) (genSyncLen g) = true := by
    cases g
    · exact syncBool_rotL_t01
    · exact syncBool_rotL_t12
    · exact syncBool_rotL_t02
    · exact syncBool_rotR_t01
    · exact syncBool_rotR_t12
    · exact syncBool_rotR_t02
  exact (morphG g).sync_of_bool (genPairValid2 g) (genSyncLen g) (by cases g <;> decide) hsb hvp heq

theorem genPair_sync_tight (g : GenPair) :
    ∃ i j, (∀ t < genSyncLen g - 1, (morphG g).seq (i + t) = (morphG g).seq (j + t)) ∧
      i % 18 ≠ j % 18 := by
  cases g with
  | rotL_t01 =>
    refine ⟨12, 24, fun t ht => ?_, by decide⟩
    simp only [genSyncLen] at ht
    rw [(morphG .rotL_t01).seq_eq_small _ (by omega), (morphG .rotL_t01).seq_eq_small _ (by omega)]
    exact beq_iff_eq.mp (forAllNat_spec (show forAllNat 7 (fun t =>
      (morphG .rotL_t01).seqSmall (12 + t) == (morphG .rotL_t01).seqSmall (24 + t)) = true by decide) t ht)
  | rotL_t12 =>
    refine ⟨11, 23, fun t ht => ?_, by decide⟩
    simp only [genSyncLen] at ht
    rw [(morphG .rotL_t12).seq_eq_small _ (by omega), (morphG .rotL_t12).seq_eq_small _ (by omega)]
    exact beq_iff_eq.mp (forAllNat_spec (show forAllNat 7 (fun t =>
      (morphG .rotL_t12).seqSmall (11 + t) == (morphG .rotL_t12).seqSmall (23 + t)) = true by decide) t ht)
  | rotL_t02 =>
    refine ⟨12, 24, fun t ht => ?_, by decide⟩
    simp only [genSyncLen] at ht
    rw [(morphG .rotL_t02).seq_eq_small _ (by omega), (morphG .rotL_t02).seq_eq_small _ (by omega)]
    exact beq_iff_eq.mp (forAllNat_spec (show forAllNat 6 (fun t =>
      (morphG .rotL_t02).seqSmall (12 + t) == (morphG .rotL_t02).seqSmall (24 + t)) = true by decide) t ht)
  | rotR_t01 =>
    refine ⟨12, 24, fun t ht => ?_, by decide⟩
    simp only [genSyncLen] at ht
    rw [(morphG .rotR_t01).seq_eq_small _ (by omega), (morphG .rotR_t01).seq_eq_small _ (by omega)]
    exact beq_iff_eq.mp (forAllNat_spec (show forAllNat 6 (fun t =>
      (morphG .rotR_t01).seqSmall (12 + t) == (morphG .rotR_t01).seqSmall (24 + t)) = true by decide) t ht)
  | rotR_t12 =>
    refine ⟨12, 24, fun t ht => ?_, by decide⟩
    simp only [genSyncLen] at ht
    rw [(morphG .rotR_t12).seq_eq_small _ (by omega), (morphG .rotR_t12).seq_eq_small _ (by omega)]
    exact beq_iff_eq.mp (forAllNat_spec (show forAllNat 6 (fun t =>
      (morphG .rotR_t12).seqSmall (12 + t) == (morphG .rotR_t12).seqSmall (24 + t)) = true by decide) t ht)
  | rotR_t02 =>
    refine ⟨11, 23, fun t ht => ?_, by decide⟩
    simp only [genSyncLen] at ht
    rw [(morphG .rotR_t02).seq_eq_small _ (by omega), (morphG .rotR_t02).seq_eq_small _ (by omega)]
    exact beq_iff_eq.mp (forAllNat_spec (show forAllNat 8 (fun t =>
      (morphG .rotR_t02).seqSmall (11 + t) == (morphG .rotR_t02).seqSmall (23 + t)) = true by decide) t ht)

/-- All 6 generator pairs are aperiodic! -/
theorem genPair_not_eventually_periodic (g : GenPair) (p : Nat) (hp : p > 0) (N : Nat) :
    ¬ ∀ n ≥ N, (morphG g).seq (n + p) = (morphG g).seq n :=
  (morphG g).not_eventually_periodic (genSyncLen g) (fun _ _ h => genPair_sync_upper g h)
    (morphG_col_injective g) p hp N

/-- Exact critical exponent configurations for the remaining four generator pairs. -/
def cfgLT12 : Morph18.CEConfig := ⟨8, 87, 38, 323, symPairFn 19 19 76, symPairFn 111 60 60, 10⟩
def cfgRT01 : Morph18.CEConfig := ⟨7, 257, 102, 102, symPairFn 0 0 17, symPairFn 36 18 18, 9⟩
def cfgRT12 : Morph18.CEConfig := ⟨7, 257, 102, 102, symPairFn 0 0 18, symPairFn 35 18 18, 9⟩
def cfgRT02 : Morph18.CEConfig := ⟨9, 849, 323, 323, symPairFn 22 22 73, symPairFn 130 79 79, 11⟩

theorem rotL_t12_ce_upper {i p r : Nat} (hp : p > 0) (hrep : (morphG .rotL_t12).IsRepM i p r) :
    38 * (p + r) < 87 * p :=
  (morphG .rotL_t12).ce_upper distinctPairs cfgLT12 (by decide) (by decide)
    syncBool_rotL_t12 (fun k => bne_iff_ne.mpr (rotL_t12_no_adjacent_equal k)) (morphG_col_injective .rotL_t12)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp hrep

theorem rotL_t12_ce_tight : ∀ a b, b > 0 → 38 * a < 87 * b →
    ∃ i p r, p > 0 ∧ (morphG .rotL_t12).IsRepM i p r ∧ a * p < b * (p + r) := by
  have hrep : (morphG .rotL_t12).IsRepM 13 2 2 := by
    intro t ht
    have hc : t = 0 ∨ t = 1 := by omega
    rcases hc with rfl | rfl <;>
      rw [(morphG .rotL_t12).seq_eq_small _ (by omega), (morphG .rotL_t12).seq_eq_small _ (by omega)] <;>
      decide
  have hL1 : (morphG .rotL_t12).seq 12 = .s2 := by rw [(morphG .rotL_t12).seq_eq_small 12 (by omega)]; decide
  have hL2 : (morphG .rotL_t12).seq 14 = .s3 := by rw [(morphG .rotL_t12).seq_eq_small 14 (by omega)]; decide
  have hR1 : (morphG .rotL_t12).seq 15 = .s1 := by rw [(morphG .rotL_t12).seq_eq_small 15 (by omega)]; decide
  have hR2 : (morphG .rotL_t12).seq 17 = .s2 := by rw [(morphG .rotL_t12).seq_eq_small 17 (by omega)]; decide
  have ht := (morphG .rotL_t12).ce_tight_period2 (morphG_col_injective .rotL_t12)
    (i0 := 13) (p0 := 2) (r0 := 2) (add1 := 10) (add2 := 7) (by omega) (by omega) hrep hL1 hL2 hR1 hR2 (by decide)
  intro a b hb hlt
  exact ht a b hb (by omega)

theorem rotR_t01_ce_upper {i p r : Nat} (hp : p > 0) (hrep : (morphG .rotR_t01).IsRepM i p r) :
    102 * (p + r) < 257 * p :=
  (morphG .rotR_t01).ce_upper allPairs cfgRT01 (by decide) (by decide)
    syncBool_rotR_t01 (fun _ => rfl) (morphG_col_injective .rotR_t01)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp hrep

theorem rotR_t01_ce_tight : ∀ a b, b > 0 → 102 * a < 257 * b →
    ∃ i p r, p > 0 ∧ (morphG .rotR_t01).IsRepM i p r ∧ a * p < b * (p + r) := by
  have hrep0 : (morphG .rotR_t01).IsRepM 14 1 1 := by
    intro t ht; have : t = 0 := by omega
    subst this; rw [(morphG .rotR_t01).seq_eq_small 14 (by omega), (morphG .rotR_t01).seq_eq_small 15 (by omega)]; decide
  have hL1 : (morphG .rotR_t01).seq 13 = .s3 := by rw [(morphG .rotR_t01).seq_eq_small 13 (by omega)]; decide
  have hL2 : (morphG .rotR_t01).seq 14 = .s2 := by rw [(morphG .rotR_t01).seq_eq_small 14 (by omega)]; decide
  have hR1 : (morphG .rotR_t01).seq 15 = .s2 := by rw [(morphG .rotR_t01).seq_eq_small 15 (by omega)]; decide
  have hR2 : (morphG .rotR_t01).seq 16 = .s1 := by rw [(morphG .rotR_t01).seq_eq_small 16 (by omega)]; decide
  obtain ⟨hi1, hrep1, h1, h2, h3, h4⟩ :=
    (morphG .rotR_t01).lift_rep (morphG_col_injective .rotR_t01) (by omega) hrep0 (by decide) (by decide) hL1 hL2 hR1 hR2
  let good : Sym × Sym × Sym × Sym → Bool := fun st =>
    st == (.s2, .s1, .s1, .s2) || st == (.s1, .s3, .s2, .s1) || st == (.s3, .s1, .s1, .s2)
  have hr1_eq : 18 * 1 + (morphG .rotR_t01).lcs .s3 .s2 + (morphG .rotR_t01).lcp .s2 .s1 = 27 := by decide
  have hgood1 : good ((morphG .rotR_t01).seq (18 * 14 - (morphG .rotR_t01).lcs .s3 .s2 - 1),
      (morphG .rotR_t01).seq (18 * 14 - (morphG .rotR_t01).lcs .s3 .s2 - 1 + 18 * 1),
      (morphG .rotR_t01).seq (18 * 14 - (morphG .rotR_t01).lcs .s3 .s2 + (18 * 1 + (morphG .rotR_t01).lcs .s3 .s2 + (morphG .rotR_t01).lcp .s2 .s1)),
      (morphG .rotR_t01).seq (18 * 14 - (morphG .rotR_t01).lcs .s3 .s2 + 18 * 1 + (18 * 1 + (morphG .rotR_t01).lcs .s3 .s2 + (morphG .rotR_t01).lcp .s2 .s1))) = true := by
    rw [h1, h2, h3, h4]; decide
  have ht := (morphG .rotR_t01).ce_tight_const_gen (morphG_col_injective .rotR_t01) good 6 (by decide)
    hi1 (by omega) hrep1 hgood1
  rw [hr1_eq] at ht
  intro a b hb hlt
  exact ht a b hb (by omega)

theorem rotR_t12_ce_upper {i p r : Nat} (hp : p > 0) (hrep : (morphG .rotR_t12).IsRepM i p r) :
    102 * (p + r) < 257 * p :=
  (morphG .rotR_t12).ce_upper allPairs cfgRT12 (by decide) (by decide)
    syncBool_rotR_t12 (fun _ => rfl) (morphG_col_injective .rotR_t12)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp hrep

theorem rotR_t12_ce_tight : ∀ a b, b > 0 → 102 * a < 257 * b →
    ∃ i p r, p > 0 ∧ (morphG .rotR_t12).IsRepM i p r ∧ a * p < b * (p + r) := by
  have hrep0 : (morphG .rotR_t12).IsRepM 29 1 1 := by
    intro t ht; have : t = 0 := by omega
    subst this; rw [(morphG .rotR_t12).seq_eq_small 29 (by omega), (morphG .rotR_t12).seq_eq_small 30 (by omega)]; decide
  have hL1 : (morphG .rotR_t12).seq 28 = .s3 := by rw [(morphG .rotR_t12).seq_eq_small 28 (by omega)]; decide
  have hL2 : (morphG .rotR_t12).seq 29 = .s2 := by rw [(morphG .rotR_t12).seq_eq_small 29 (by omega)]; decide
  have hR1 : (morphG .rotR_t12).seq 30 = .s2 := by rw [(morphG .rotR_t12).seq_eq_small 30 (by omega)]; decide
  have hR2 : (morphG .rotR_t12).seq 31 = .s1 := by rw [(morphG .rotR_t12).seq_eq_small 31 (by omega)]; decide
  obtain ⟨hi1, hrep1, h1, h2, h3, h4⟩ :=
    (morphG .rotR_t12).lift_rep (morphG_col_injective .rotR_t12) (by omega) hrep0 (by decide) (by decide) hL1 hL2 hR1 hR2
  let good : Sym × Sym × Sym × Sym → Bool := fun st =>
    st == (.s2, .s3, .s3, .s2) || st == (.s3, .s2, .s1, .s3) || st == (.s2, .s3, .s3, .s1)
  have hr1_eq : 18 * 1 + (morphG .rotR_t12).lcs .s3 .s2 + (morphG .rotR_t12).lcp .s2 .s1 = 27 := by decide
  have hgood1 : good ((morphG .rotR_t12).seq (18 * 29 - (morphG .rotR_t12).lcs .s3 .s2 - 1),
      (morphG .rotR_t12).seq (18 * 29 - (morphG .rotR_t12).lcs .s3 .s2 - 1 + 18 * 1),
      (morphG .rotR_t12).seq (18 * 29 - (morphG .rotR_t12).lcs .s3 .s2 + (18 * 1 + (morphG .rotR_t12).lcs .s3 .s2 + (morphG .rotR_t12).lcp .s2 .s1)),
      (morphG .rotR_t12).seq (18 * 29 - (morphG .rotR_t12).lcs .s3 .s2 + 18 * 1 + (18 * 1 + (morphG .rotR_t12).lcs .s3 .s2 + (morphG .rotR_t12).lcp .s2 .s1))) = true := by
    rw [h1, h2, h3, h4]; decide
  have ht := (morphG .rotR_t12).ce_tight_const_gen (morphG_col_injective .rotR_t12) good 6 (by decide)
    hi1 (by omega) hrep1 hgood1
  rw [hr1_eq] at ht
  intro a b hb hlt
  exact ht a b hb (by omega)

theorem rotR_t02_ce_upper {i p r : Nat} (hp : p > 0) (hrep : (morphG .rotR_t02).IsRepM i p r) :
    323 * (p + r) < 849 * p :=
  (morphG .rotR_t02).ce_upper allPairs cfgRT02 (by decide) (by decide)
    syncBool_rotR_t02 (fun _ => rfl) (morphG_col_injective .rotR_t02)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp hrep

theorem rotR_t02_ce_tight : ∀ a b, b > 0 → 323 * a < 849 * b →
    ∃ i p r, p > 0 ∧ (morphG .rotR_t02).IsRepM i p r ∧ a * p < b * (p + r) := by
  let good : Sym × Sym × Sym × Sym → Bool := fun st =>
    st == (.s3, .s2, .s2, .s1) || st == (.s2, .s3, .s1, .s2)
  have hrep0 : (morphG .rotR_t02).IsRepM 11 1 1 := by
    intro t ht; have : t = 0 := by omega
    subst this; rw [(morphG .rotR_t02).seq_eq_small 11 (by omega), (morphG .rotR_t02).seq_eq_small 12 (by omega)]; decide
  have hgood0 : good ((morphG .rotR_t02).seq 10, (morphG .rotR_t02).seq 11,
      (morphG .rotR_t02).seq 12, (morphG .rotR_t02).seq 13) = true := by
    rw [(morphG .rotR_t02).seq_eq_small 10 (by omega), (morphG .rotR_t02).seq_eq_small 11 (by omega),
        (morphG .rotR_t02).seq_eq_small 12 (by omega), (morphG .rotR_t02).seq_eq_small 13 (by omega)]; decide
  exact (morphG .rotR_t02).ce_tight_period2_set (morphG_col_injective .rotR_t02) good 11 5 (by decide)
    (i0 := 11) (p0 := 1) (r0 := 1) (by omega) (by omega) hrep0 hgood0

/-- Exact maximum palindrome lengths across all 6 generator pairs (`9, 9, 36, 7, 7, 38`). -/
def genMaxPal : GenPair → Nat
  | .rotL_t01 | .rotL_t12 => 9
  | .rotL_t02 => 36
  | .rotR_t01 | .rotR_t12 => 7
  | .rotR_t02 => 38

theorem genPair_no_pal_gt_max (g : GenPair) {w : List Sym}
    (hw : (morphG g).IsFactorM w) (hpal : IsPalindrome w) (hlen : w.length > genMaxPal g) : False := by
  have hnc : ∀ q, isNonConstTriple ((morphG g).seq q) ((morphG g).seq (q + 1)) ((morphG g).seq (q + 2)) = true := by
    intro q
    have h := morphG_no_triple_same g q
    unfold isNonConstTriple
    cases h1 : (morphG g).seq q == (morphG g).seq (q + 1) <;>
      cases h2 : (morphG g).seq (q + 1) == (morphG g).seq (q + 2) <;> simp_all
  cases g with
  | rotL_t01 =>
    simp only [genMaxPal] at hlen
    by_cases hpar : w.length % 2 = 0
    · exact (morphG .rotL_t01).no_pal_of_bool (morphG_col0 .rotL_t01) (morphG_col1 .rotL_t01) (morphG_col2 .rotL_t01) isNonConstTriple hnc 2 (by omega) (by decide) hw hpal (by omega) (by omega)
    · exact (morphG .rotL_t01).no_pal_of_bool (morphG_col0 .rotL_t01) (morphG_col1 .rotL_t01) (morphG_col2 .rotL_t01) isNonConstTriple hnc 11 (by omega) (by decide) hw hpal (by omega) (by omega)
  | rotL_t12 =>
    simp only [genMaxPal] at hlen
    by_cases hpar : w.length % 2 = 0
    · exact (morphG .rotL_t12).no_pal_of_bool (morphG_col0 .rotL_t12) (morphG_col1 .rotL_t12) (morphG_col2 .rotL_t12) isNonConstTriple hnc 2 (by omega) (by decide) hw hpal (by omega) (by omega)
    · exact (morphG .rotL_t12).no_pal_of_bool (morphG_col0 .rotL_t12) (morphG_col1 .rotL_t12) (morphG_col2 .rotL_t12) isNonConstTriple hnc 11 (by omega) (by decide) hw hpal (by omega) (by omega)
  | rotL_t02 =>
    obtain ⟨i, hi⟩ := hw
    have hf : IsFactor w := ⟨i, (occursAt_iff w i).mpr fun t ht => by
      rw [← morphG_rotL_t02_eq_seq (i + t)]; exact hi t ht⟩
    exact no_palindrome_ge_37 hf hpal (by simp [genMaxPal] at hlen; omega)
  | rotR_t01 =>
    simp only [genMaxPal] at hlen
    by_cases hpar : w.length % 2 = 0
    · exact (morphG .rotR_t01).no_pal_of_bool (morphG_col0 .rotR_t01) (morphG_col1 .rotR_t01) (morphG_col2 .rotR_t01) isNonConstTriple hnc 4 (by omega) (by decide) hw hpal (by omega) (by omega)
    · exact (morphG .rotR_t01).no_pal_of_bool (morphG_col0 .rotR_t01) (morphG_col1 .rotR_t01) (morphG_col2 .rotR_t01) isNonConstTriple hnc 9 (by omega) (by decide) hw hpal (by omega) (by omega)
  | rotR_t12 =>
    simp only [genMaxPal] at hlen
    by_cases hpar : w.length % 2 = 0
    · exact (morphG .rotR_t12).no_pal_of_bool (morphG_col0 .rotR_t12) (morphG_col1 .rotR_t12) (morphG_col2 .rotR_t12) isNonConstTriple hnc 4 (by omega) (by decide) hw hpal (by omega) (by omega)
    · exact (morphG .rotR_t12).no_pal_of_bool (morphG_col0 .rotR_t12) (morphG_col1 .rotR_t12) (morphG_col2 .rotR_t12) isNonConstTriple hnc 9 (by omega) (by decide) hw hpal (by omega) (by omega)
  | rotR_t02 =>
    simp only [genMaxPal] at hlen
    by_cases hpar : w.length % 2 = 0
    · exact (morphG .rotR_t02).no_pal_of_bool (morphG_col0 .rotR_t02) (morphG_col1 .rotR_t02) (morphG_col2 .rotR_t02) isNonConstTriple hnc 40 (by omega) (by decide) hw hpal (by omega) (by omega)
    · exact (morphG .rotR_t02).no_pal_of_bool (morphG_col0 .rotR_t02) (morphG_col1 .rotR_t02) (morphG_col2 .rotR_t02) isNonConstTriple hnc 3 (by omega) (by decide) hw hpal (by omega) (by omega)

theorem genPair_max_pal_attained (g : GenPair) :
    ∃ w : List Sym, (morphG g).IsFactorM w ∧ IsPalindrome w ∧ w.length = genMaxPal g := by
  let idx : Nat := match g with
    | .rotL_t01 => 106 | .rotL_t12 => 104 | .rotL_t02 => 150
    | .rotR_t01 => 161 | .rotR_t12 => 195 | .rotR_t02 => 38
  let w : List Sym := (List.range (genMaxPal g)).map (fun t => (morphG g).seqSmall (idx + t))
  refine ⟨w, ⟨idx, fun t ht => ?_⟩, ?_, by simp [w]⟩
  · have hbound : idx + genMaxPal g ≤ 324 := by cases g <;> decide
    simp only [w, List.length_map, List.length_range] at ht
    simp only [w, List.getElem_map, List.getElem_range]
    exact (morphG g).seq_eq_small (idx + t) (by omega)
  · cases g <;> decide

/-! #### Remaining Section 1.3 Invariants: Cayley Bridge, Toeplitz Regularity, Self-Copy Columns, `123`, `|L₁₈|`, 4 Classes -/

/-- **Cayley-Cycle Bridge for Section 1.3:** For ALL 6 generator pairs `g`, the three blocks
    `[genBlock g .s1, genBlock g .s2, genBlock g .s3]` are *literally* the flattened Hamiltonian
    cycles enumerated by `hamCyclesGen [genRot g, genTr g]` (which by `hamCyclesGen_spec` is a
    duplicate-free exact enumeration of `IsHamCycleS3 [genRot g, genTr g]`). -/
theorem genBlock_eq_hamCycles (g : GenPair) :
    (hamCyclesGen [genRot g, genTr g]).map (fun ps => ps.flatMap (fun p => [p.1, p.2.1, p.2.2])) =
      [genBlock g .s1, genBlock g .s2, genBlock g .s3] := by
  cases g <;> decide

/-- **Section 1.3 Toeplitz Regularity:** All 6 generator pairs are regular 18-adic Toeplitz
    sequences (unfixed-residue density mod `18^k` tends to `0`). -/
theorem genPair_toeplitz_regular (g : GenPair) (a b : Nat) (ha : a > 0) :
    ∃ k : Nat, b * (morphG g).unfixedCount k < a * 18 ^ k :=
  (morphG g).toeplitz_regular (morphG_col0 g) a b ha

/-- Exact self-copy columns across all 6 generator pairs:
    `[7, 9]` for `(rotL, t01)`, `[11, 13]` for `(rotL, t12)`, `[10]` for `(rotL, t02)`, none for `rotR`. -/
def genSelfCopyCols : GenPair → List Nat
  | .rotL_t01 => [7, 9]
  | .rotL_t12 => [11, 13]
  | .rotL_t02 => [10]
  | .rotR_t01 | .rotR_t12 | .rotR_t02 => []

theorem genPair_self_copy_cols (g : GenPair) (r : Nat) (hr : r < 18) :
    (∀ q, (morphG g).seq (18 * q + r) = (morphG g).seq q) ↔ r ∈ genSelfCopyCols g := by
  have hchk : [GenPair.rotL_t01, .rotL_t12, .rotL_t02, .rotR_t01, .rotR_t12, .rotR_t02].all (fun g =>
      forAllNat 18 (fun r =>
        forAllSym (fun x => (morphG g).colM r x == x) == (genSelfCopyCols g).contains r)) = true := by
    decide
  have hg : g ∈ [GenPair.rotL_t01, .rotL_t12, .rotL_t02, .rotR_t01, .rotR_t12, .rotR_t02] := by
    cases g <;> decide
  have hr_eq := beq_iff_eq.mp (forAllNat_spec (List.all_eq_true.mp hchk g hg) r hr)
  constructor
  · intro hall
    have hcol : ∀ x : Sym, (morphG g).colM r x = x := by
      intro x
      let qx : Nat := x.toNat
      have hsq : (morphG g).seq qx = x := by
        rw [(morphG g).seq_eq_small qx (by cases x <;> decide)]
        cases g <;> cases x <;> decide
      have h := hall qx
      rw [(morphG g).seq_18 qx r hr, hsq] at h
      exact h
    have ht : forAllSym (fun x => (morphG g).colM r x == x) = true := by
      simp [forAllSym, hcol]
    rw [ht] at hr_eq
    exact List.contains_iff_mem.mp hr_eq.symm
  · intro hmem q
    rw [(morphG g).seq_18 q r hr]
    have ht : forAllSym (fun x => (morphG g).colM r x == x) = true :=
      hr_eq.trans (List.contains_iff_mem.mpr hmem)
    exact beq_iff_eq.mp (forAllSym_spec ht ((morphG g).seq q))

/-- **Section 1.3 `123`-Uniqueness Characterization:**
    The factor `123` occurs exclusively at multiples of `18` iff the transposition is `t02 = rev`
    (`g = .rotL_t02 ∨ g = .rotR_t02`). -/
theorem genPair_123_only_at_0 (g : GenPair) :
    (∀ i, ((morphG g).seq i = .s1 ∧ (morphG g).seq (i + 1) = .s2 ∧ (morphG g).seq (i + 2) = .s3) ↔ i % 18 = 0) ↔
    (g = .rotL_t02 ∨ g = .rotR_t02) := by
  constructor
  · intro h
    cases g with
    | rotL_t02 => exact Or.inl rfl
    | rotR_t02 => exact Or.inr rfl
    | rotL_t01 =>
      have h123 : (morphG .rotL_t01).seq 47 = .s1 ∧ (morphG .rotL_t01).seq 48 = .s2 ∧ (morphG .rotL_t01).seq 49 = .s3 := by
        rw [(morphG .rotL_t01).seq_eq_small 47 (by omega), (morphG .rotL_t01).seq_eq_small 48 (by omega),
            (morphG .rotL_t01).seq_eq_small 49 (by omega)]; decide
      have h0 := (h 47).mp h123; omega
    | rotL_t12 =>
      have h123 : (morphG .rotL_t12).seq 7 = .s1 ∧ (morphG .rotL_t12).seq 8 = .s2 ∧ (morphG .rotL_t12).seq 9 = .s3 := by
        rw [(morphG .rotL_t12).seq_eq_small 7 (by omega), (morphG .rotL_t12).seq_eq_small 8 (by omega),
            (morphG .rotL_t12).seq_eq_small 9 (by omega)]; decide
      have h0 := (h 7).mp h123; omega
    | rotR_t01 =>
      have h123 : (morphG .rotR_t01).seq 32 = .s1 ∧ (morphG .rotR_t01).seq 33 = .s2 ∧ (morphG .rotR_t01).seq 34 = .s3 := by
        rw [(morphG .rotR_t01).seq_eq_small 32 (by omega), (morphG .rotR_t01).seq_eq_small 33 (by omega),
            (morphG .rotR_t01).seq_eq_small 34 (by omega)]; decide
      have h0 := (h 32).mp h123; omega
    | rotR_t12 =>
      have h123 : (morphG .rotR_t12).seq 22 = .s1 ∧ (morphG .rotR_t12).seq 23 = .s2 ∧ (morphG .rotR_t12).seq 24 = .s3 := by
        rw [(morphG .rotR_t12).seq_eq_small 22 (by omega), (morphG .rotR_t12).seq_eq_small 23 (by omega),
            (morphG .rotR_t12).seq_eq_small 24 (by omega)]; decide
      have h0 := (h 22).mp h123; omega
  · rintro (rfl | rfl) i
    · constructor
      · intro ⟨h0, h1, h2⟩
        have hchk : forAllSym (fun a => forAllSym (fun b => forAllNat 18 (fun r =>
            r == 0 || !((morphG .rotL_t02).col2 a b r == .s1 &&
                        (morphG .rotL_t02).col2 a b (r + 1) == .s2 &&
                        (morphG .rotL_t02).col2 a b (r + 2) == .s3)))) = true := by decide
        have h := forAllNat_spec (forAllSym_spec (forAllSym_spec hchk
          ((morphG .rotL_t02).seq (i / 18))) ((morphG .rotL_t02).seq (i / 18 + 1))) (i % 18) (Nat.mod_lt i (by omega))
        have e0 := (morphG .rotL_t02).seq_twoBlock_add i 0 (by omega); simp only [Nat.add_zero] at e0
        have e1 := (morphG .rotL_t02).seq_twoBlock_add i 1 (by omega)
        have e2 := (morphG .rotL_t02).seq_twoBlock_add i 2 (by omega)
        rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
        simp [h0, h1, h2] at h; exact h
      · intro hmod
        have ei : i = 18 * (i / 18) + 0 := by omega
        have ei1 : i + 1 = 18 * (i / 18) + 1 := by omega
        have ei2 : i + 2 = 18 * (i / 18) + 2 := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [ei, (morphG .rotL_t02).seq_18 _ 0 (by omega)]; exact morphG_col0 .rotL_t02 _
        · rw [ei1, (morphG .rotL_t02).seq_18 _ 1 (by omega)]; exact morphG_col1 .rotL_t02 _
        · rw [ei2, (morphG .rotL_t02).seq_18 _ 2 (by omega)]; exact morphG_col2 .rotL_t02 _
    · constructor
      · intro ⟨h0, h1, h2⟩
        have hchk : forAllSym (fun a => forAllSym (fun b => forAllNat 18 (fun r =>
            r == 0 || !((morphG .rotR_t02).col2 a b r == .s1 &&
                        (morphG .rotR_t02).col2 a b (r + 1) == .s2 &&
                        (morphG .rotR_t02).col2 a b (r + 2) == .s3)))) = true := by decide
        have h := forAllNat_spec (forAllSym_spec (forAllSym_spec hchk
          ((morphG .rotR_t02).seq (i / 18))) ((morphG .rotR_t02).seq (i / 18 + 1))) (i % 18) (Nat.mod_lt i (by omega))
        have e0 := (morphG .rotR_t02).seq_twoBlock_add i 0 (by omega); simp only [Nat.add_zero] at e0
        have e1 := (morphG .rotR_t02).seq_twoBlock_add i 1 (by omega)
        have e2 := (morphG .rotR_t02).seq_twoBlock_add i 2 (by omega)
        rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
        simp [h0, h1, h2] at h; exact h
      · intro hmod
        have ei : i = 18 * (i / 18) + 0 := by omega
        have ei1 : i + 1 = 18 * (i / 18) + 1 := by omega
        have ei2 : i + 2 = 18 * (i / 18) + 2 := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [ei, (morphG .rotR_t02).seq_18 _ 0 (by omega)]; exact morphG_col0 .rotR_t02 _
        · rw [ei1, (morphG .rotR_t02).seq_18 _ 1 (by omega)]; exact morphG_col1 .rotR_t02 _
        · rw [ei2, (morphG .rotR_t02).seq_18 _ 2 (by omega)]; exact morphG_col2 .rotR_t02 _

/-- Exact length-18 factor list and exact cardinalities `|L₁₈|` across all 6 generator pairs:
    `87, 87, 120, 120, 120, 108`. -/
def genL18Count : GenPair → Nat
  | .rotL_t01 | .rotL_t12 => 87
  | .rotL_t02 | .rotR_t01 | .rotR_t12 => 120
  | .rotR_t02 => 108

def genL18Raw (g : GenPair) : List (List Sym) :=
  Sym.all.flatMap fun a =>
    Sym.all.flatMap fun b =>
      if genPairValid2 g a b then
        (List.range 18).map fun r => (List.range 18).map fun t => (morphG g).col2 a b (r + t)
      else []

def genL18List (g : GenPair) : List (List Sym) := (genL18Raw g).eraseDups

private theorem nodup_eraseDups_generic {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup := by
  unfold List.eraseDups List.eraseDupsBy
  have hrev : ∀ xs : List α, xs.Nodup → xs.reverse.Nodup := by
    intro xs
    induction xs with
    | nil => intro _; exact List.nodup_nil
    | cons a t ih =>
      intro h
      rw [List.nodup_cons] at h
      rw [List.reverse_cons, List.nodup_append]
      refine ⟨ih h.2, by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      intro hxa; subst hxa
      exact h.1 (List.mem_reverse.mp hx)
  have hloop : ∀ (n : Nat) (xs acc : List α), xs.length ≤ n → acc.Nodup →
      (List.eraseDupsBy.loop (· == ·) xs acc).Nodup := by
    intro n
    induction n with
    | zero =>
      intro xs acc hlen hnd
      cases xs with
      | nil => exact hrev acc hnd
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro xs acc hlen hnd
      cases xs with
      | nil => exact hrev acc hnd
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

section GenL18
set_option maxRecDepth 8000

private theorem genL18List_length (g : GenPair) : (genL18List g).length = genL18Count g := by
  cases g <;> decide

end GenL18

theorem genPair_L18_exact (g : GenPair) :
    (genL18List g).Nodup ∧
    (genL18List g).length = genL18Count g ∧
    ∀ w : List Sym, w.length = 18 → ((morphG g).IsFactorM w ↔ w ∈ genL18List g) := by
  have hnd : (genL18List g).Nodup := nodup_eraseDups_generic (genL18Raw g)
  have hlen : (genL18List g).length = genL18Count g := genL18List_length g
  refine ⟨hnd, hlen, fun w hwlen => ?_⟩
  rw [genL18List, List.mem_eraseDups]
  constructor
  · rintro ⟨i, hi⟩
    let a := (morphG g).seq (i / 18)
    let b := (morphG g).seq (i / 18 + 1)
    let r := i % 18
    have hr : r < 18 := Nat.mod_lt i (by omega)
    have hvalid : genPairValid2 g a b = true :=
      (genPair_L2_exact g a b).mp ⟨i / 18, fun t ht => by
        have hc : t = 0 ∨ t = 1 := by simp at ht; omega
        rcases hc with rfl | rfl <;> simp [a, b]⟩
    have hw_eq : w = (List.range 18).map (fun t => (morphG g).col2 a b (r + t)) := by
      apply List.ext_getElem (by simp [hwlen])
      intro t ht1 _
      have ht18 : t < 18 := by omega
      simp only [List.getElem_map, List.getElem_range]
      rw [← hi t ht1]
      exact (morphG g).seq_twoBlock_add i t (by omega)
    rw [hw_eq]
    simp only [genL18Raw, List.mem_flatMap]
    exact ⟨a, Sym.mem_all a, b, Sym.mem_all b, by simp only [hvalid, ↓reduceIte, List.mem_map, List.mem_range]; exact ⟨r, hr, rfl⟩⟩
  · intro hmem
    simp only [genL18Raw, List.mem_flatMap] at hmem
    obtain ⟨a, _, b, _, hmem2⟩ := hmem
    by_cases hv : genPairValid2 g a b = true
    · simp only [hv, ↓reduceIte, List.mem_map, List.mem_range] at hmem2
      obtain ⟨r, hr, rfl⟩ := hmem2
      obtain ⟨q, hq⟩ := (genPair_L2_exact g a b).mpr hv
      have hqa : (morphG g).seq q = a := by simpa using hq 0 (by simp)
      have hqb : (morphG g).seq (q + 1) = b := by simpa using hq 1 (by simp)
      refine ⟨18 * q + r, fun t ht => ?_⟩
      simp only [List.length_map, List.length_range] at ht
      simp only [List.getElem_map, List.getElem_range]
      have e : 18 * q + r + t = 18 * q + (r + t) := by omega
      rw [e, (morphG g).seq_twoBlock q (r + t) (by omega), hqa, hqb]
    · simp [hv] at hmem2

theorem genPair_theta_langEquiv (g : GenPair) :
    LangEquiv (morphG g) (morphG (dualG g)) := by
  refine ⟨Sym.flip, true, fun x y h => by cases x <;> cases y <;> simp [Sym.flip] at h <;> rfl, fun w => ?_⟩
  have hth : applySym Sym.flip true w = theta w := by
    simp [applySym, theta]
  rw [hth]
  constructor
  · exact genPair_theta_isFactor g w
  · intro h
    have h2 := genPair_theta_isFactor (dualG g) (theta w) h
    have hdd : dualG (dualG g) = g := by cases g <;> rfl
    rw [hdd, theta_theta] at h2
    exact h2

/-- **Section 1.3 Four-Class Separation Theorem:**
    Under all 12 symmetries in `S₃ × {id, rev}`, two generator-pair sequences `morphG g1` and
    `morphG g2` have equivalent factor languages iff `g1 = g2` or `g2 = dualG g1` — yielding
    precisely 4 genuinely distinct classes (separated cleanly by their exact critical exponents
    `87/38 < 239/102 < 257/102 < 849/323`). -/
theorem genPair_four_distinct_classes (g1 g2 : GenPair) :
    LangEquiv (morphG g1) (morphG g2) ↔ g1 = g2 ∨ g2 = dualG g1 := by
  have hce_upper : ∀ g {i p r}, p > 0 → (morphG g).IsRepM i p r →
      match g with
      | .rotL_t01 | .rotL_t12 => 38 * (p + r) < 87 * p
      | .rotL_t02 => 102 * (p + r) < 239 * p
      | .rotR_t01 | .rotR_t12 => 102 * (p + r) < 257 * p
      | .rotR_t02 => 323 * (p + r) < 849 * p := by
    intro g i p r hp hrep
    cases g with
    | rotL_t01 => exact sigmaTau_ce_upper hp hrep
    | rotL_t12 => exact rotL_t12_ce_upper hp hrep
    | rotL_t02 =>
      have hrep_seq : IsRep i p r := fun t ht => by
        rw [← morphG_rotL_t02_eq_seq (i + t), ← morphG_rotL_t02_eq_seq (i + p + t)]
        exact hrep t ht
      exact critical_exponent_upper hp hrep_seq
    | rotR_t01 => exact rotR_t01_ce_upper hp hrep
    | rotR_t12 => exact rotR_t12_ce_upper hp hrep
    | rotR_t02 => exact rotR_t02_ce_upper hp hrep
  have hwit_lt02 : ∃ i p r, p > 0 ∧ (morphG .rotL_t02).IsRepM i p r ∧ 23 * p < 10 * (p + r) := by
    obtain ⟨i, p, r, hp, _, hrep, hlt⟩ := critical_exponent_tight 23 10 (by omega) (by omega)
    exact ⟨i, p, r, hp, fun t ht => by
      rw [morphG_rotL_t02_eq_seq (i + t), morphG_rotL_t02_eq_seq (i + p + t)]; exact hrep t ht, hlt⟩
  have hwit_rt01 : ∃ i p r, p > 0 ∧ (morphG .rotR_t01).IsRepM i p r ∧ 24 * p < 10 * (p + r) :=
    rotR_t01_ce_tight 24 10 (by omega) (by omega)
  have hwit_rt12 : ∃ i p r, p > 0 ∧ (morphG .rotR_t12).IsRepM i p r ∧ 24 * p < 10 * (p + r) :=
    rotR_t12_ce_tight 24 10 (by omega) (by omega)
  have hwit_rt02 : ∃ i p r, p > 0 ∧ (morphG .rotR_t02).IsRepM i p r ∧ 26 * p < 10 * (p + r) :=
    rotR_t02_ce_tight 26 10 (by omega) (by omega)
  have hsep : ∀ {M1 M2 : Morph18} {num den a b : Nat},
      den > 0 → b > 0 →
      LangEquiv M1 M2 →
      (∀ {i p r}, p > 0 → M1.IsRepM i p r → den * (p + r) < num * p) →
      (∃ i p r, p > 0 ∧ M2.IsRepM i p r ∧ a * p < b * (p + r)) →
      num * b ≤ den * a → False := by
    intro M1 M2 num den a b hden hb heq hup ⟨i, p, r, hp, hrep2, hlt⟩ hcmp
    obtain ⟨i', hrep1⟩ := langEquiv_preserves_rep (langEquiv_symm heq) hrep2
    have hu := hup hp hrep1
    have h1 : den * a * p < den * b * (p + r) := by
      have : den * (a * p) < den * (b * (p + r)) := Nat.mul_lt_mul_of_pos_left hlt hden
      simpa [Nat.mul_assoc] using this
    have h2 : b * den * (p + r) < b * num * p := by
      have : b * (den * (p + r)) < b * (num * p) := Nat.mul_lt_mul_of_pos_left hu hb
      simpa [Nat.mul_assoc] using this
    have h3 : den * b * (p + r) < num * b * p := by
      rw [Nat.mul_comm den b, Nat.mul_comm num b]; exact h2
    have h4 : num * b * p ≤ den * a * p := Nat.mul_le_mul_right p hcmp
    omega
  constructor
  · intro heq
    cases g1 <;> cases g2
    all_goals first
      | decide
      | exact False.elim (hsep (by omega) (by omega) heq (fun hp hr => hce_upper _ hp hr) hwit_lt02 (by decide))
      | exact False.elim (hsep (by omega) (by omega) (langEquiv_symm heq) (fun hp hr => hce_upper _ hp hr) hwit_lt02 (by decide))
      | exact False.elim (hsep (by omega) (by omega) heq (fun hp hr => hce_upper _ hp hr) hwit_rt01 (by decide))
      | exact False.elim (hsep (by omega) (by omega) (langEquiv_symm heq) (fun hp hr => hce_upper _ hp hr) hwit_rt01 (by decide))
      | exact False.elim (hsep (by omega) (by omega) heq (fun hp hr => hce_upper _ hp hr) hwit_rt12 (by decide))
      | exact False.elim (hsep (by omega) (by omega) (langEquiv_symm heq) (fun hp hr => hce_upper _ hp hr) hwit_rt12 (by decide))
      | exact False.elim (hsep (by omega) (by omega) heq (fun hp hr => hce_upper _ hp hr) hwit_rt02 (by decide))
      | exact False.elim (hsep (by omega) (by omega) (langEquiv_symm heq) (fun hp hr => hce_upper _ hp hr) hwit_rt02 (by decide))
  · rintro (rfl | rfl)
    · exact langEquiv_refl _
    · exact genPair_theta_langEquiv g1

end DihedralSeq
