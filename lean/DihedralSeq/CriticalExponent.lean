/-
  DihedralSeq/CriticalExponent.lean
  Complete formal proof of Theorem 4.1: the exact critical exponent of x is 239/102
  (supremum unattained; x is cube-free), including tightness via all four optimal
  base-square families: asymmetric `1221` (`ABBA`) and `2112` (`BAAB`), and symmetric
  `2332` (`BCCB`) and `3223` (`CBBC`).
-/
import DihedralSeq.SyncAndSymmetry

namespace DihedralSeq

/-! ### Boundary bonus functions and exact LCP / LCS / internal-match bounds -/

def isPair23 (a b : Sym) : Bool :=
  (a == .s2 && b == .s3) || (a == .s3 && b == .s2)

def isPair12 (a b : Sym) : Bool :=
  (a == .s1 && b == .s2) || (a == .s2 && b == .s1)

def pairLBonus (a b : Sym) : Nat :=
  if isPair23 a b then 3 else 0

def pairRBonus (a b : Sym) : Nat :=
  if isPair12 a b then 3 else 0

def lBonus (i p : Nat) : Nat :=
  if i = 0 then 0 else pairLBonus (seq (i - 1)) (seq (i + p - 1))

def rBonus (i p r : Nat) : Nat :=
  pairRBonus (seq (i + r)) (seq (i + p + r))

theorem pairLBonus_le (a b : Sym) : pairLBonus a b ≤ 3 := by
  unfold pairLBonus; split <;> omega

theorem pairRBonus_le (a b : Sym) : pairRBonus a b ≤ 3 := by
  unfold pairRBonus; split <;> omega

theorem lBonus_le (i p : Nat) : lBonus i p ≤ 3 := by
  unfold lBonus; split
  · omega
  · exact pairLBonus_le _ _

theorem rBonus_le (i p r : Nat) : rBonus i p r ≤ 3 := by
  exact pairRBonus_le _ _

/-- Exact LCP mismatch points and next-pair stabilization:
    for distinct a ≠ b, φ(a) and φ(b) agree on < 3 + pairRBonus a b letters,
    and the first mismatching pair is NEVER {1, 2}. -/
theorem col_lcp_exact (a b : Sym) (hab : a ≠ b) :
    (∀ d < 3 + pairRBonus a b, col d a = col d b) ∧
    col (3 + pairRBonus a b) a ≠ col (3 + pairRBonus a b) b ∧
    isPair12 (col (3 + pairRBonus a b) a) (col (3 + pairRBonus a b) b) = false := by
  have hchk : forAllSym (fun a => forAllSym (fun b =>
      (a == b) ||
      (forAllNat (3 + pairRBonus a b) (fun d => col d a == col d b) &&
       (col (3 + pairRBonus a b) a != col (3 + pairRBonus a b) b) &&
       !isPair12 (col (3 + pairRBonus a b) a) (col (3 + pairRBonus a b) b)))) = true := by
    decide
  have h := forAllSym_spec (forAllSym_spec hchk a) b
  have hne : (a == b) = false := beq_false_of_ne hab
  simp only [hne, Bool.false_or, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
  exact ⟨fun d hd => beq_iff_eq.mp (forAllNat_spec h.1.1 d hd), h.1.2, h.2⟩

/-- Exact LCS mismatch points and prev-pair stabilization:
    for distinct a ≠ b, φ(a) and φ(b) agree on the last `pairLBonus a b` letters,
    differ at `17 - pairLBonus a b`, and that mismatching pair is NEVER {2, 3}. -/
theorem col_lcs_exact (a b : Sym) (hab : a ≠ b) :
    (∀ d < pairLBonus a b, col (17 - d) a = col (17 - d) b) ∧
    col (17 - pairLBonus a b) a ≠ col (17 - pairLBonus a b) b ∧
    isPair23 (col (17 - pairLBonus a b) a) (col (17 - pairLBonus a b) b) = false := by
  have hchk : forAllSym (fun a => forAllSym (fun b =>
      (a == b) ||
      (forAllNat (pairLBonus a b) (fun d => col (17 - d) a == col (17 - d) b) &&
       (col (17 - pairLBonus a b) a != col (17 - pairLBonus a b) b) &&
       !isPair23 (col (17 - pairLBonus a b) a) (col (17 - pairLBonus a b) b)))) = true := by
    decide
  have h := forAllSym_spec (forAllSym_spec hchk a) b
  have hne : (a == b) = false := beq_false_of_ne hab
  simp only [hne, Bool.false_or, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
  exact ⟨fun d hd => beq_iff_eq.mp (forAllNat_spec h.1.1 d hd), h.1.2, h.2⟩

/-- Two distinct 18-blocks φ(a), φ(b) never agree on 7 consecutive aligned positions. -/
theorem col_internal_match_le_6 (a b : Sym) (hab : a ≠ b) (s : Nat) (hs : s + 7 ≤ 18) :
    ¬ ∀ t < 7, col (s + t) a = col (s + t) b := by
  have hchk : forAllSym (fun a => forAllSym (fun b =>
      (a == b) ||
      forAllNat 12 (fun s => !forAllNat 7 (fun t => col (s + t) a == col (s + t) b)))) = true := by
    decide
  have h := forAllNat_spec
    (by
      have h1 := forAllSym_spec (forAllSym_spec hchk a) b
      have hne : (a == b) = false := beq_false_of_ne hab
      simpa [hne] using h1)
    s (by omega)
  intro hmatch
  have hall : forAllNat 7 (fun t => col (s + t) a == col (s + t) b) = true := by
    suffices ∀ m ≤ 7, forAllNat m (fun t => col (s + t) a == col (s + t) b) = true from
      this 7 (Nat.le_refl 7)
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [forAllNat, Bool.and_eq_true, beq_iff_eq]
      exact ⟨ih (by omega), hmatch m (by omega)⟩
  simp [hall] at h

/-! ### Maximal repetitions and constructive extension -/

def IsRep (i p r : Nat) : Prop :=
  ∀ t < r, seq (i + t) = seq (i + p + t)

def IsMaximalRep (i p r : Nat) : Prop :=
  IsRep i p r ∧
  (i = 0 ∨ seq (i - 1) ≠ seq (i + p - 1)) ∧
  seq (i + r) ≠ seq (i + p + r)

/-- Find the smallest offset `t ≤ bound` where `seq (i + t) ≠ seq (i + p + t)`. -/
def firstMismatchAux (i p : Nat) : Nat → Nat → Nat
  | 0, t => t
  | fuel + 1, t =>
    if seq (i + t) = seq (i + p + t) then firstMismatchAux i p fuel (t + 1) else t

theorem firstMismatchAux_spec (i p fuel t : Nat)
    (hex : ∃ u ≤ fuel, seq (i + (t + u)) ≠ seq (i + p + (t + u))) :
    let r := firstMismatchAux i p fuel t
    t ≤ r ∧ (∀ s, t ≤ s → s < r → seq (i + s) = seq (i + p + s)) ∧
    seq (i + r) ≠ seq (i + p + r) := by
  induction fuel generalizing t with
  | zero =>
    obtain ⟨u, hu, hne⟩ := hex
    have hu0 : u = 0 := by omega
    subst hu0
    simp only [firstMismatchAux, Nat.add_zero] at hne ⊢
    exact ⟨Nat.le_refl t, fun s hs1 hs2 => by omega, hne⟩
  | succ fuel ih =>
    unfold firstMismatchAux
    by_cases heq : seq (i + t) = seq (i + p + t)
    · simp only [heq, ↓reduceIte]
      have hex' : ∃ u ≤ fuel, seq (i + (t + 1 + u)) ≠ seq (i + p + (t + 1 + u)) := by
        obtain ⟨u, hu, hne⟩ := hex
        cases u with
        | zero => simp only [Nat.add_zero] at hne; exact absurd heq hne
        | succ u' =>
          refine ⟨u', by omega, ?_⟩
          have e1 : t + 1 + u' = t + (u' + 1) := by omega
          rw [e1]; exact hne
      obtain ⟨hge, hmatch, hne⟩ := ih (t + 1) hex'
      refine ⟨by omega, fun s hs1 hs2 => ?_, hne⟩
      by_cases hst : s = t
      · subst hst; exact heq
      · exact hmatch s (by omega) hs2
    · simp only [heq, ↓reduceIte]
      exact ⟨Nat.le_refl t, fun s hs1 hs2 => by omega, heq⟩

/-- Every repetition can be extended to a maximal repetition of the same period with r' ≥ r. -/
theorem extend_to_maximal {i p r : Nat} (hp : p > 0) (hrep : IsRep i p r) :
    ∃ i' r', i' ≤ i ∧ r ≤ r' ∧ i' + r' ≥ i + r ∧ IsMaximalRep i' p r' := by
  -- Step 1: extend right using aperiodicity
  have hnotper := not_eventually_periodic p hp i
  -- By Classical.byContradiction (only used to extract a witness from ¬∀)
  have hex_r : ∃ n ≥ i, seq (n + p) ≠ seq n :=
    Classical.byContradiction fun h => hnotper fun n hn =>
      Classical.byContradiction fun hne => h ⟨n, hn, hne⟩
  obtain ⟨n, hni, hne⟩ := hex_r
  have hex_u : ∃ u ≤ n - i, seq (i + (0 + u)) ≠ seq (i + p + (0 + u)) := by
    refine ⟨n - i, Nat.le_refl _, ?_⟩
    have e1 : i + (0 + (n - i)) = n := by omega
    have e2 : i + p + (0 + (n - i)) = n + p := by omega
    rw [e1, e2]; exact Ne.symm hne
  obtain ⟨_, hrmatch, hrne⟩ := firstMismatchAux_spec i p (n - i) 0 hex_u
  let r1 := firstMismatchAux i p (n - i) 0
  have hr_le : r ≤ r1 := by
    by_cases hlt : r1 < r
    · exact absurd (hrep r1 hlt) hrne
    · omega
  have hrep1 : IsRep i p r1 := fun t ht => hrmatch t (Nat.zero_le t) ht
  -- Step 2: extend left by induction on i
  suffices ∀ i0 r0, IsRep i0 p r0 → seq (i0 + r0) ≠ seq (i0 + p + r0) →
      ∃ i' r', i' ≤ i0 ∧ r0 ≤ r' ∧ i' + r' = i0 + r0 ∧ IsMaximalRep i' p r' by
    obtain ⟨i', r', hi', hr', hsum, hmax⟩ := this i r1 hrep1 hrne
    exact ⟨i', r', hi', by omega, by omega, hmax⟩
  intro i0
  induction i0 with
  | zero =>
    intro r0 h0 hne0
    exact ⟨0, r0, Nat.le_refl 0, Nat.le_refl r0, rfl, ⟨h0, Or.inl rfl, hne0⟩⟩
  | succ m ih =>
    intro r0 h0 hne0
    by_cases hprev : seq m = seq (m + p)
    · have h0' : IsRep m p (r0 + 1) := by
        intro t ht
        cases t with
        | zero => simpa using hprev
        | succ t' =>
          have e1 : m + (t' + 1) = m + 1 + t' := by omega
          have e2 : m + p + (t' + 1) = m + 1 + p + t' := by omega
          rw [e1, e2]; exact h0 t' (by omega)
      have hne' : seq (m + (r0 + 1)) ≠ seq (m + p + (r0 + 1)) := by
        have e1 : m + (r0 + 1) = m + 1 + r0 := by omega
        have e2 : m + p + (r0 + 1) = m + 1 + p + r0 := by omega
        rw [e1, e2]; exact hne0
      obtain ⟨i', r', hi', hr', hsum, hmax⟩ := ih (r0 + 1) h0' hne'
      exact ⟨i', r', by omega, by omega, by omega, hmax⟩
    · refine ⟨m + 1, r0, Nat.le_refl _, Nat.le_refl _, rfl, ⟨h0, Or.inr ?_, hne0⟩⟩
      simpa [Nat.add_sub_cancel] using hprev

/-! ### Base case verification for p ∈ {1, 2, 3, 4} -/

/-- Check potential bound `306 * r + 17 * (bL + bR) + 54 ≤ 411 * p` inside `col2 a b`
    for all maximal repetitions starting at offset `s + 1` (with `i > 0`), `p ∈ {1..4}`, `r ≤ 6`. -/
def baseSmallPOk : Bool :=
  forAllNat 4 fun pm1 =>
    let p := pm1 + 1
    forAllSym fun a => forAllSym fun b =>
      forAllNat 18 fun s =>
        forAllNat 7 fun r =>
          let isMax :=
            (col2 a b s != col2 a b (s + p)) &&
            (col2 a b (s + 1 + r) != col2 a b (s + 1 + p + r)) &&
            forAllNat r (fun t => col2 a b (s + 1 + t) == col2 a b (s + 1 + p + t))
          let bL := pairLBonus (col2 a b s) (col2 a b (s + p))
          let bR := pairRBonus (col2 a b (s + 1 + r)) (col2 a b (s + 1 + p + r))
          !isMax || decide (306 * r + 17 * (bL + bR) + 54 ≤ 411 * p)

theorem baseSmallPOk_true : baseSmallPOk = true := by decide

/-- Same check for prefix maximal repetitions starting at `i = 0`, `p ∈ {1..4}`, `r ≤ 6`. -/
def basePrefixPOk : Bool :=
  forAllNat 4 fun pm1 =>
    let p := pm1 + 1
    forAllNat 7 fun r =>
      let isMax :=
        (seqSmall r != seqSmall (p + r)) &&
        forAllNat r (fun t => seqSmall t == seqSmall (p + t))
      let bR := pairRBonus (seqSmall r) (seqSmall (p + r))
      !isMax || decide (306 * r + 17 * bR + 54 ≤ 411 * p)

theorem basePrefixPOk_true : basePrefixPOk = true := by decide

theorem potential_small_p {i p r : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) (hr : r ≤ 6)
    (hmax : IsMaximalRep i p r) :
    306 * r + 17 * (lBonus i p + rBonus i p r) + 54 ≤ 411 * p := by
  rcases hmax with ⟨hrep, hleft, hright⟩
  by_cases hi0 : i = 0
  · subst hi0
    have hchk := forAllNat_spec (forAllNat_spec basePrefixPOk_true (p - 1) (by omega)) r (by omega)
    have hp_eq : p - 1 + 1 = p := by omega
    simp only [hp_eq] at hchk
    have hneq : seqSmall r ≠ seqSmall (p + r) := by
      rw [← seq_eq_seqSmall r (by omega), ← seq_eq_seqSmall (p + r) (by omega)]
      simpa using hright
    have hall : forAllNat r (fun t => seqSmall t == seqSmall (p + t)) = true := by
      suffices ∀ m ≤ r, forAllNat m (fun t => seqSmall t == seqSmall (p + t)) = true from
        this r (Nat.le_refl r)
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [forAllNat, Bool.and_eq_true, beq_iff_eq]
        refine ⟨ih (by omega), ?_⟩
        rw [← seq_eq_seqSmall m (by omega), ← seq_eq_seqSmall (p + m) (by omega)]
        simpa using hrep m (by omega)
    have hbR : rBonus 0 p r = pairRBonus (seqSmall r) (seqSmall (p + r)) := by
      unfold rBonus
      rw [← seq_eq_seqSmall r (by omega), ← seq_eq_seqSmall (p + r) (by omega)]
      simp
    simp only [lBonus, ↓reduceIte, Nat.zero_add, hbR]
    have hne_b : (seqSmall r != seqSmall (p + r)) = true := bne_iff_ne.mpr hneq
    simp only [hne_b, hall, Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hchk
    exact hchk
  · let j := i - 1
    have hj_succ : i = j + 1 := by omega
    have hneL : seq j ≠ seq (j + p) := by
      rcases hleft with h0 | hne
      · exact absurd h0 hi0
      · have e : i + p - 1 = j + p := by omega
        rw [← e]; exact hne
    let a := seq (j / 18)
    let b := seq (j / 18 + 1)
    let s := j % 18
    have hchk := forAllNat_spec
      (forAllNat_spec
        (forAllSym_spec (forAllSym_spec
          (forAllNat_spec baseSmallPOk_true (p - 1) (by omega)) a) b)
        s (Nat.mod_lt j (by omega)))
      r (by omega)
    have hp_eq : p - 1 + 1 = p := by omega
    simp only [hp_eq] at hchk
    have hseq_j : ∀ d ≤ 18, seq (j + d) = col2 a b (s + d) :=
      fun d hd => seq_twoBlock_add j d hd
    have hL_c : col2 a b s ≠ col2 a b (s + p) := by
      have h0 := hseq_j 0 (by omega); simp only [Nat.add_zero] at h0
      rw [← h0, ← hseq_j p (by omega)]; exact hneL
    have hR_c : col2 a b (s + 1 + r) ≠ col2 a b (s + 1 + p + r) := by
      have e1 : s + 1 + r = s + (1 + r) := by omega
      have e2 : s + 1 + p + r = s + (1 + p + r) := by omega
      rw [e1, e2, ← hseq_j (1 + r) (by omega), ← hseq_j (1 + p + r) (by omega)]
      have j1 : j + (1 + r) = i + r := by omega
      have j2 : j + (1 + p + r) = i + p + r := by omega
      rw [j1, j2]; exact hright
    have hall : forAllNat r (fun t => col2 a b (s + 1 + t) == col2 a b (s + 1 + p + t)) = true := by
      suffices ∀ m ≤ r, forAllNat m (fun t => col2 a b (s + 1 + t) == col2 a b (s + 1 + p + t)) = true from
        this r (Nat.le_refl r)
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [forAllNat, Bool.and_eq_true, beq_iff_eq]
        refine ⟨ih (by omega), ?_⟩
        have e1 : s + 1 + m = s + (1 + m) := by omega
        have e2 : s + 1 + p + m = s + (1 + p + m) := by omega
        rw [e1, e2, ← hseq_j (1 + m) (by omega), ← hseq_j (1 + p + m) (by omega)]
        have j1 : j + (1 + m) = i + m := by omega
        have j2 : j + (1 + p + m) = i + p + m := by omega
        rw [j1, j2]; exact hrep m (by omega)
    have hbL : lBonus i p = pairLBonus (col2 a b s) (col2 a b (s + p)) := by
      unfold lBonus
      simp only [hi0, ↓reduceIte]
      have h0 := hseq_j 0 (by omega); simp only [Nat.add_zero] at h0
      have e : i + p - 1 = j + p := by omega
      rw [e, h0, hseq_j p (by omega)]
    have hbR : rBonus i p r = pairRBonus (col2 a b (s + 1 + r)) (col2 a b (s + 1 + p + r)) := by
      unfold rBonus
      have e1 : s + 1 + r = s + (1 + r) := by omega
      have e2 : s + 1 + p + r = s + (1 + p + r) := by omega
      have j1 : i + r = j + (1 + r) := by omega
      have j2 : i + p + r = j + (1 + p + r) := by omega
      rw [e1, e2, j1, j2, hseq_j (1 + r) (by omega), hseq_j (1 + p + r) (by omega)]
    rw [hbL, hbR]
    have hb1 : (col2 a b s != col2 a b (s + p)) = true := bne_iff_ne.mpr hL_c
    have hb2 : (col2 a b (s + 1 + r) != col2 a b (s + 1 + p + r)) = true := bne_iff_ne.mpr hR_c
    simp only [hb1, hb2, hall, Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hchk
    exact hchk

/-! ### Main Potential Invariant Theorem (strong induction on p) -/

/-- Exact boundary-aware potential bound for EVERY maximal repetition in x:
    `306 * r + 17 * (lBonus + rBonus) + 54 ≤ 411 * p`. -/
theorem maximal_rep_potential (p : Nat) (hp : p > 0) :
    ∀ i r, IsMaximalRep i p r →
      306 * r + 17 * (lBonus i p + rBonus i p r) + 54 ≤ 411 * p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro i r hmax
    rcases hmax with ⟨hrep, hleft, hright⟩
    have hbL_le := lBonus_le i p
    have hbR_le := rBonus_le i p r
    -- Case 1: 18 does not divide p (so r ≤ 6 by sync_length_7)
    by_cases hdvd : p % 18 ≠ 0
    · have hr6 : r ≤ 6 := by
        by_cases hlt7 : r < 7
        · omega
        · have hsync := sync_length_7 (i := i) (j := i + p) (fun t ht => hrep t (by omega))
          omega
      by_cases hp4 : p ≤ 4
      · exact potential_small_p (by omega) hp4 hr6 ⟨hrep, hleft, hright⟩
      · omega
    -- Case 2: 18 ∣ p, write p = 18 * p'
    · have hp_mod : p % 18 = 0 := by omega
      let p' := p / 18
      have hp_eq : p = 18 * p' := by omega
      have hp'_pos : p' > 0 := by omega
      have hp'_lt : p' < p := Nat.div_lt_self hp (by omega)
      -- Let q1 = ceil(i / 18) and q2 = (i + r) / 18
      let q1 := (i + 17) / 18
      let q2 := (i + r) / 18
      have hq1_ge : i ≤ 18 * q1 := by omega
      have hq1_lt : 18 * q1 < i + 18 := by omega
      have hq2_le : 18 * q2 ≤ i + r := by omega
      -- Subcase 2a: No complete aligned 18-block lies inside [i, i + r) (i.e., q2 ≤ q1)
      by_cases hfull : q2 ≤ q1
      · -- Prove r ≤ 9!
        have hr9 : r ≤ 9 := by
          by_cases hcross : 18 * q1 < i + r
          · -- [i, i + r) crosses the single block boundary 18 * q1
            -- On the right of 18 * q1: seq q1 ≠ seq (q1 + p'), else [18*q1, 18*(q1+1)) matches
            have hneR : seq q1 ≠ seq (q1 + p') := by
              intro heq
              have hlt_blk : i + r < 18 * (q1 + 1) := by omega
              have hrem : (i + r) - 18 * q1 < 18 := by omega
              have h1 := seq_18 q1 ((i + r) - 18 * q1) hrem
              have h2 := seq_18 (q1 + p') ((i + r) - 18 * q1) hrem
              have e1 : 18 * q1 + ((i + r) - 18 * q1) = i + r := by omega
              have e2 : 18 * (q1 + p') + ((i + r) - 18 * q1) = i + p + r := by omega
              rw [e1] at h1; rw [e2] at h2
              rw [h1, h2, heq] at hright
              exact hright rfl
            -- Hence match right of 18*q1 is at most 3 + pairRBonus ≤ 6
            have hright_len : i + r - 18 * q1 ≤ 6 := by
              obtain ⟨_, hmis, _⟩ := col_lcp_exact (seq q1) (seq (q1 + p')) hneR
              have hpb := pairRBonus_le (seq q1) (seq (q1 + p'))
              by_cases hgt : 3 + pairRBonus (seq q1) (seq (q1 + p')) < i + r - 18 * q1
              · have hm := hrep (18 * q1 - i + (3 + pairRBonus (seq q1) (seq (q1 + p')))) (by omega)
                have e1 : i + (18 * q1 - i + (3 + pairRBonus (seq q1) (seq (q1 + p')))) =
                    18 * q1 + (3 + pairRBonus (seq q1) (seq (q1 + p'))) := by omega
                have e2 : i + p + (18 * q1 - i + (3 + pairRBonus (seq q1) (seq (q1 + p')))) =
                    18 * (q1 + p') + (3 + pairRBonus (seq q1) (seq (q1 + p'))) := by omega
                rw [e1, e2, seq_18 _ _ (by omega), seq_18 _ _ (by omega)] at hm
                exact absurd hm hmis
              · omega
            -- On the left of 18 * q1: either i = 18 * q1 (length 0), or q1 ≥ 1 and seq (q1-1) ≠ seq (q1-1+p')
            have hleft_len : 18 * q1 - i ≤ 3 := by
              by_cases hi_eq : i = 18 * q1
              · omega
              · have hq1_pos : q1 ≥ 1 := by omega
                have hi_pos : i ≥ 1 := by omega
                have hneL : seq (q1 - 1) ≠ seq (q1 - 1 + p') := by
                  intro heq
                  have hrem : (i - 1) - 18 * (q1 - 1) < 18 := by omega
                  have h1 := seq_18 (q1 - 1) ((i - 1) - 18 * (q1 - 1)) hrem
                  have h2 := seq_18 (q1 - 1 + p') ((i - 1) - 18 * (q1 - 1)) hrem
                  have e1 : 18 * (q1 - 1) + ((i - 1) - 18 * (q1 - 1)) = i - 1 := by omega
                  have e2 : 18 * (q1 - 1 + p') + ((i - 1) - 18 * (q1 - 1)) = i + p - 1 := by omega
                  rw [e1] at h1; rw [e2] at h2
                  rcases hleft with h0 | hne
                  · omega
                  · rw [h1, h2, heq] at hne; exact hne rfl
                obtain ⟨_, hmis, _⟩ := col_lcs_exact (seq (q1 - 1)) (seq (q1 - 1 + p')) hneL
                have hpb := pairLBonus_le (seq (q1 - 1)) (seq (q1 - 1 + p'))
                by_cases hgt : pairLBonus (seq (q1 - 1)) (seq (q1 - 1 + p')) < 18 * q1 - i
                · let d := 17 - pairLBonus (seq (q1 - 1)) (seq (q1 - 1 + p'))
                  have hm := hrep (18 * (q1 - 1) + d - i) (by omega)
                  have e1 : i + (18 * (q1 - 1) + d - i) = 18 * (q1 - 1) + d := by omega
                  have e2 : i + p + (18 * (q1 - 1) + d - i) = 18 * (q1 - 1 + p') + d := by omega
                  rw [e1, e2, seq_18 _ _ (by omega), seq_18 _ _ (by omega)] at hm
                  exact absurd hm hmis
                · omega
            omega
          · -- [i, i + r) lies strictly inside a single 18-block [18 * q, 18 * (q + 1))
            by_cases hr0 : r = 0
            · omega
            · let q := i / 18
              have hinside : i % 18 + r ≤ 18 := by omega
              have hneQ : seq q ≠ seq (q + p') := by
                intro heq
                by_cases hend : i + r < 18 * (q + 1)
                · have h1 := seq_18 q (i + r - 18 * q) (by omega)
                  have h2 := seq_18 (q + p') (i + r - 18 * q) (by omega)
                  have e1 : 18 * q + (i + r - 18 * q) = i + r := by omega
                  have e2 : 18 * (q + p') + (i + r - 18 * q) = i + p + r := by omega
                  rw [e1] at h1; rw [e2] at h2
                  rw [h1, h2, heq] at hright; exact hright rfl
                · -- i + r = 18 * (q + 1), which contradicts hright since next block starts with 1!
                  have he1 : i + r = 18 * (q + 1) := by omega
                  have he2 : i + p + r = 18 * (q + 1 + p') := by omega
                  rw [he1, he2, seq_col0, seq_col0] at hright
                  exact hright rfl
              by_cases hlt7 : r < 7
              · omega
              · exfalso
                apply col_internal_match_le_6 (seq q) (seq (q + p')) hneQ (i % 18) (by omega)
                intro t ht
                have hm := hrep t (by omega)
                have e1 : i + t = 18 * q + (i % 18 + t) := by omega
                have e2 : i + p + t = 18 * (q + p') + (i % 18 + t) := by omega
                rw [e1, e2, seq_18 _ _ (by omega), seq_18 _ _ (by omega)] at hm
                exact hm
        omega
      -- Subcase 2b: At least one complete aligned 18-block lies inside [i, i + r) (q1 < q2)!
      · have hq1_lt_q2 : q1 < q2 := by omega
        let r' := q2 - q1
        -- 1. Descend to maximal repetition (q1, p', r')!
        have hrep' : IsRep q1 p' r' := by
          intro t ht
          apply col_injective
          intro d hd
          have hm := hrep (18 * q1 - i + 18 * t + d) (by omega)
          have e1 : i + (18 * q1 - i + 18 * t + d) = 18 * (q1 + t) + d := by omega
          have e2 : i + p + (18 * q1 - i + 18 * t + d) = 18 * (q1 + p' + t) + d := by omega
          rw [e1, e2, seq_18 _ _ hd, seq_18 _ _ hd] at hm
          exact hm
        -- Right maximality of (q1, p', r'): seq q2 ≠ seq (q2 + p')
        have hneR' : seq (q1 + r') ≠ seq (q1 + p' + r') := by
          intro heq
          have hq2_eq : q1 + r' = q2 := by omega
          have hq2p_eq : q1 + p' + r' = q2 + p' := by omega
          rw [hq2_eq, hq2p_eq] at heq
          have hrem : (i + r) - 18 * q2 < 18 := by omega
          have h1 := seq_18 q2 ((i + r) - 18 * q2) hrem
          have h2 := seq_18 (q2 + p') ((i + r) - 18 * q2) hrem
          have e1 : 18 * q2 + ((i + r) - 18 * q2) = i + r := by omega
          have e2 : 18 * (q2 + p') + ((i + r) - 18 * q2) = i + p + r := by omega
          rw [e1] at h1; rw [e2] at h2
          rw [h1, h2, heq] at hright
          exact hright rfl
        -- Left maximality of (q1, p', r'): q1 = 0 ∨ seq (q1 - 1) ≠ seq (q1 + p' - 1)
        have hleft' : q1 = 0 ∨ seq (q1 - 1) ≠ seq (q1 + p' - 1) := by
          by_cases hq0 : q1 = 0
          · exact Or.inl hq0
          · refine Or.inr fun heq => ?_
            have hi_pos : i ≥ 1 := by omega
            rcases hleft with hi0 | hne
            · omega
            · have hrem : (i - 1) - 18 * (q1 - 1) < 18 := by omega
              have h1 := seq_18 (q1 - 1) ((i - 1) - 18 * (q1 - 1)) hrem
              have h2 := seq_18 (q1 + p' - 1) ((i - 1) - 18 * (q1 - 1)) hrem
              have e1 : 18 * (q1 - 1) + ((i - 1) - 18 * (q1 - 1)) = i - 1 := by omega
              have e2 : 18 * (q1 + p' - 1) + ((i - 1) - 18 * (q1 - 1)) = i + p - 1 := by omega
              rw [e1] at h1; rw [e2] at h2
              rw [h1, h2, heq] at hne
              exact hne rfl
        -- 2. Apply IH to maximal repetition (q1, p', r')!
        have hih := ih p' hp'_lt hp'_pos q1 r' ⟨hrep', hleft', hneR'⟩
        -- 3. Compute exact right extension and rBonus i p r = 0!
        have hq2_eq : q1 + r' = q2 := by omega
        have hq2p_eq : q1 + p' + r' = q2 + p' := by omega
        have hneR_q2 : seq q2 ≠ seq (q2 + p') := by rw [← hq2p_eq, ← hq2_eq]; exact hneR'
        obtain ⟨hlcp_eq, hlcp_ne, hlcp_not12⟩ := col_lcp_exact (seq q2) (seq (q2 + p')) hneR_q2
        have hR_exact : i + r - 18 * q2 = 3 + pairRBonus (seq q2) (seq (q2 + p')) := by
          have hpb := pairRBonus_le (seq q2) (seq (q2 + p'))
          -- Can't be strictly greater (else matches at mismatch position)
          have hle : i + r - 18 * q2 ≤ 3 + pairRBonus (seq q2) (seq (q2 + p')) := by
            by_cases hgt : 3 + pairRBonus (seq q2) (seq (q2 + p')) < i + r - 18 * q2
            · have hm := hrep (18 * q2 - i + (3 + pairRBonus (seq q2) (seq (q2 + p')))) (by omega)
              have e1 : i + (18 * q2 - i + (3 + pairRBonus (seq q2) (seq (q2 + p')))) =
                  18 * q2 + (3 + pairRBonus (seq q2) (seq (q2 + p'))) := by omega
              have e2 : i + p + (18 * q2 - i + (3 + pairRBonus (seq q2) (seq (q2 + p')))) =
                  18 * (q2 + p') + (3 + pairRBonus (seq q2) (seq (q2 + p'))) := by omega
              rw [e1, e2, seq_18 _ _ (by omega), seq_18 _ _ (by omega)] at hm
              exact absurd hm hlcp_ne
            · omega
          -- Can't be strictly less (else matches at i + r, contradicting hright!)
          have hge : 3 + pairRBonus (seq q2) (seq (q2 + p')) ≤ i + r - 18 * q2 := by
            by_cases hlt : i + r - 18 * q2 < 3 + pairRBonus (seq q2) (seq (q2 + p'))
            · have hm := hlcp_eq (i + r - 18 * q2) hlt
              have h1 := seq_18 q2 (i + r - 18 * q2) (by omega)
              have h2 := seq_18 (q2 + p') (i + r - 18 * q2) (by omega)
              have e1 : 18 * q2 + (i + r - 18 * q2) = i + r := by omega
              have e2 : 18 * (q2 + p') + (i + r - 18 * q2) = i + p + r := by omega
              rw [e1] at h1; rw [e2] at h2
              rw [h1, h2] at hright
              exact absurd hm hright
            · omega
          omega
        have hrBonus_zero : rBonus i p r = 0 := by
          unfold rBonus pairRBonus
          have hpb := pairRBonus_le (seq q2) (seq (q2 + p'))
          have e1 : i + r = 18 * q2 + (3 + pairRBonus (seq q2) (seq (q2 + p'))) := by omega
          have e2 : i + p + r = 18 * (q2 + p') + (3 + pairRBonus (seq q2) (seq (q2 + p'))) := by omega
          rw [e1, e2, seq_18 _ _ (by omega), seq_18 _ _ (by omega), hlcp_not12]
          rfl
        have hrBonus'_eq : rBonus q1 p' r' = pairRBonus (seq q2) (seq (q2 + p')) := by
          unfold rBonus; rw [hq2_eq, hq2p_eq]
        -- 4. Compute exact left extension and lBonus i p = 0!
        have hL_and_bL : 18 * q1 - i ≤ lBonus q1 p' ∧ lBonus i p = 0 := by
          by_cases hq0 : q1 = 0
          · have hi0 : i = 0 := by omega
            subst hi0
            simp [lBonus, hq0]
          · have hi_pos : i > 0 := by omega
            have hneL_q1 : seq (q1 - 1) ≠ seq (q1 + p' - 1) := by
              rcases hleft' with h0 | hne
              · exact absurd h0 hq0
              · exact hne
            obtain ⟨hlcs_eq, hlcs_ne, hlcs_not23⟩ := col_lcs_exact (seq (q1 - 1)) (seq (q1 + p' - 1)) hneL_q1
            have hpb := pairLBonus_le (seq (q1 - 1)) (seq (q1 + p' - 1))
            have hle : 18 * q1 - i ≤ pairLBonus (seq (q1 - 1)) (seq (q1 + p' - 1)) := by
              by_cases hgt : pairLBonus (seq (q1 - 1)) (seq (q1 + p' - 1)) < 18 * q1 - i
              · let d := 17 - pairLBonus (seq (q1 - 1)) (seq (q1 + p' - 1))
                have hm := hrep (18 * (q1 - 1) + d - i) (by omega)
                have e1 : i + (18 * (q1 - 1) + d - i) = 18 * (q1 - 1) + d := by omega
                have e2 : i + p + (18 * (q1 - 1) + d - i) = 18 * (q1 + p' - 1) + d := by omega
                rw [e1, e2, seq_18 _ _ (by omega), seq_18 _ _ (by omega)] at hm
                exact absurd hm hlcs_ne
              · omega
            have hge : pairLBonus (seq (q1 - 1)) (seq (q1 + p' - 1)) ≤ 18 * q1 - i := by
              by_cases hlt : 18 * q1 - i < pairLBonus (seq (q1 - 1)) (seq (q1 + p' - 1))
              · have hm := hlcs_eq (18 * q1 - i) hlt
                have h1 := seq_18 (q1 - 1) (17 - (18 * q1 - i)) (by omega)
                have h2 := seq_18 (q1 + p' - 1) (17 - (18 * q1 - i)) (by omega)
                have e1 : 18 * (q1 - 1) + (17 - (18 * q1 - i)) = i - 1 := by omega
                have e2 : 18 * (q1 + p' - 1) + (17 - (18 * q1 - i)) = i + p - 1 := by omega
                rw [e1] at h1; rw [e2] at h2
                rcases hleft with hi0 | hne
                · omega
                · rw [h1, h2] at hne; exact absurd hm hne
              · omega
            have hL_exact : 18 * q1 - i = pairLBonus (seq (q1 - 1)) (seq (q1 + p' - 1)) := by omega
            have hlBonus'_eq : lBonus q1 p' = pairLBonus (seq (q1 - 1)) (seq (q1 + p' - 1)) := by
              unfold lBonus; simp [hq0]
            have hlBonus_zero : lBonus i p = 0 := by
              unfold lBonus pairLBonus
              have hi_ne0 : i ≠ 0 := by omega
              simp only [hi_ne0, ↓reduceIte]
              have e1 : i - 1 = 18 * (q1 - 1) + (17 - pairLBonus (seq (q1 - 1)) (seq (q1 + p' - 1))) := by omega
              have e2 : i + p - 1 = 18 * (q1 + p' - 1) + (17 - pairLBonus (seq (q1 - 1)) (seq (q1 + p' - 1))) := by omega
              rw [e1, e2, seq_18 _ _ (by omega), seq_18 _ _ (by omega), hlcs_not23]
              rfl
            exact ⟨by omega, hlBonus_zero⟩
        -- 5. Combine via the exact potential scaling identity!
        have hr_bound : r ≤ 18 * r' + lBonus q1 p' + rBonus q1 p' r' + 3 := by omega
        rw [hrBonus_zero, hL_and_bL.2]
        omega

/-- **Theorem 4.1 (Upper Bound):** Every repetition in x has exponent strictly less than 239/102. -/
theorem critical_exponent_upper {i p r : Nat} (hp : p > 0) (hrep : IsRep i p r) :
    102 * (p + r) < 239 * p := by
  obtain ⟨i', r', _, hr_le, _, hmax⟩ := extend_to_maximal hp hrep
  have hpot := maximal_rep_potential p hp i' r' hmax
  omega

/-- **Corollary (Cube-Freeness):** x contains no cubes (in fact no 239/102-powers). -/
theorem cube_free {i p : Nat} (hp : p > 0) : ¬ IsRep i p (2 * p) := by
  intro hrep
  have h := critical_exponent_upper hp hrep
  omega

/-! ### Theorem 4.1 (Tightness): Exact sequences of repetitions approaching 239/102 -/

/-- Exact run length at period 18^k for the four optimal families (k ≥ 1). -/
def liftRun : Nat → Nat
  | 0 => 1
  | 1 => 24
  | k + 2 => 18 * liftRun (k + 1) + 3

/-- Exact closed form: (18^k + liftRun k) / 18^k = 239/102 - 3 / (17 * 18^k). -/
theorem liftRun_formula (k : Nat) (hk : k ≥ 1) :
    102 * (18 ^ k + liftRun k) + 18 = 239 * 18 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m' =>
      have hm := ih (by omega)
      simp only [liftRun]
      rw [Nat.pow_succ 18 (m' + 1)]
      omega

/-- Lifting step: any period-p run of length r lifts under φ to a period-18p run of length 18r + 3. -/
theorem lift_rep_plus3 {i p r : Nat} (hrep : IsRep i p r) :
    IsRep (18 * i) (18 * p) (18 * r + 3) := by
  intro t ht
  by_cases hlt : t < 18 * r
  · have e1 : 18 * i + t = 18 * (i + t / 18) + t % 18 := by omega
    have e2 : 18 * i + 18 * p + t = 18 * (i + p + t / 18) + t % 18 := by omega
    rw [e1, e2, seq_18 _ _ (Nat.mod_lt t (by omega)), seq_18 _ _ (Nat.mod_lt t (by omega))]
    rw [hrep (t / 18) (by omega)]
  · have hrem : t - 18 * r = 0 ∨ t - 18 * r = 1 ∨ t - 18 * r = 2 := by omega
    rcases hrem with h0 | h1 | h2
    · have e1 : 18 * i + t = 18 * (i + r) := by omega
      have e2 : 18 * i + 18 * p + t = 18 * (i + p + r) := by omega
      rw [e1, e2, seq_col0, seq_col0]
    · have e1 : 18 * i + t = 18 * (i + r) + 1 := by omega
      have e2 : 18 * i + 18 * p + t = 18 * (i + p + r) + 1 := by omega
      rw [e1, e2, seq_col1, seq_col1]
    · have e1 : 18 * i + t = 18 * (i + r) + 2 := by omega
      have e2 : 18 * i + 18 * p + t = 18 * (i + p + r) + 2 := by omega
      rw [e1, e2, seq_col2, seq_col2]

/-- Base period-18 run of length 24 from `1221` (`ABBA`) starting at index 144 = 8 * 18. -/
theorem base_ABBA_144 : IsRep 144 18 24 := by
  intro t ht
  have hchk : forAllNat 24 (fun t => seqSmall (144 + t) == seqSmall (162 + t)) = true := by decide
  have hm := beq_iff_eq.mp (forAllNat_spec hchk t ht)
  rw [seq_eq_seqSmall (144 + t) (by omega)]
  have e : 144 + 18 + t = 162 + t := by omega
  rw [e, seq_eq_seqSmall (162 + t) (by omega)]
  exact hm

/-- Asymmetric optimal family (`1221` → `ABBA`): at every level k ≥ 1,
    period 18^k achieves run `liftRun k` starting at `8 * 18^k`. -/
theorem family_ABBA (k : Nat) (hk : k ≥ 1) :
    IsRep (8 * 18 ^ k) (18 ^ k) (liftRun k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa [liftRun] using base_ABBA_144
    | succ m' =>
      have hm := ih (by omega)
      have hl := lift_rep_plus3 hm
      have e1 : 18 * (8 * 18 ^ (m' + 1)) = 8 * 18 ^ (m' + 2) := by
        rw [Nat.pow_succ 18 (m' + 1)]; omega
      have e2 : 18 * 18 ^ (m' + 1) = 18 ^ (m' + 2) := by
        rw [Nat.pow_succ 18 (m' + 1), Nat.mul_comm]
      rw [e1, e2] at hl
      exact hl

/-- Symmetric twin base run: `2332` (`BCCB`) gives a period-18 run of length 24
    starting at index 681 = 18 * 38 - 3 (extending 3 left via `312` and 3 right via `123`). -/
theorem base_BCCB_681 : IsRep 681 18 24 := by
  intro t ht
  -- Indices 681..722 lie in blocks 37, 38, 39, 40 = col4 (seq 37) (seq 38) (seq 39) (seq 40)
  have hs37 : seq 37 = .s2 := by rw [seq_eq_seqSmall 37 (by omega)]; decide
  have hs38 : seq 38 = .s3 := by rw [seq_eq_seqSmall 38 (by omega)]; decide
  have hs39 : seq 39 = .s3 := by rw [seq_eq_seqSmall 39 (by omega)]; decide
  have hs40 : seq 40 = .s2 := by rw [seq_eq_seqSmall 40 (by omega)]; decide
  have e1 : 681 + t = 18 * 37 + (15 + t) := by omega
  have e2 : 681 + 18 + t = 18 * 37 + (33 + t) := by omega
  rw [e1, e2, seq_fourBlock 37 (15 + t) (by omega), seq_fourBlock 37 (33 + t) (by omega),
    hs37, hs38, hs39, hs40]
  have hchk : forAllNat 24 (fun t =>
      col4 .s2 .s3 .s3 .s2 (15 + t) == col4 .s2 .s3 .s3 .s2 (33 + t)) = true := by decide
  exact beq_iff_eq.mp (forAllNat_spec hchk t ht)

/-- Symmetric optimal family (`2332` → `BCCB`): also achieves `liftRun k` at every level k ≥ 1. -/
theorem family_BCCB (k : Nat) (hk : k ≥ 1) :
    IsRep (681 * 18 ^ (k - 1)) (18 ^ k) (liftRun k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa [liftRun] using base_BCCB_681
    | succ m' =>
      have hm := ih (by omega)
      have hl := lift_rep_plus3 hm
      have e1 : 18 * (681 * 18 ^ (m' + 1 - 1)) = 681 * 18 ^ (m' + 2 - 1) := by
        have hs1 : m' + 1 - 1 = m' := by omega
        have hs2 : m' + 2 - 1 = m' + 1 := by omega
        rw [hs1, hs2, Nat.pow_succ 18 m']; omega
      have e2 : 18 * 18 ^ (m' + 1) = 18 ^ (m' + 2) := by
        rw [Nat.pow_succ 18 (m' + 1), Nat.mul_comm]
      rw [e1, e2] at hl
      exact hl

/-- Asymmetric twin base run: `2112` (`BAAB`) gives a period-18 run of length 24 at index 306 = 17 * 18. -/
theorem base_BAAB_306 : IsRep 306 18 24 := by
  intro t ht
  have hs16 : seq 16 = .s2 := by rw [seq_eq_seqSmall 16 (by omega)]; decide
  have hs17 : seq 17 = .s1 := by rw [seq_eq_seqSmall 17 (by omega)]; decide
  have hs18 : seq 18 = .s1 := by rw [seq_eq_seqSmall 18 (by omega)]; decide
  have hs19 : seq 19 = .s2 := by rw [seq_eq_seqSmall 19 (by omega)]; decide
  have e1 : 306 + t = 18 * 16 + (18 + t) := by omega
  have e2 : 306 + 18 + t = 18 * 16 + (36 + t) := by omega
  rw [e1, e2, seq_fourBlock 16 (18 + t) (by omega), seq_fourBlock 16 (36 + t) (by omega),
    hs16, hs17, hs18, hs19]
  have hchk : forAllNat 24 (fun t =>
      col4 .s2 .s1 .s1 .s2 (18 + t) == col4 .s2 .s1 .s1 .s2 (36 + t)) = true := by decide
  exact beq_iff_eq.mp (forAllNat_spec hchk t ht)

/-- Asymmetric optimal twin (`2112` → `BAAB`): achieves `liftRun k` at every level k ≥ 1. -/
theorem family_BAAB (k : Nat) (hk : k ≥ 1) :
    IsRep (17 * 18 ^ k) (18 ^ k) (liftRun k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa [liftRun] using base_BAAB_306
    | succ m' =>
      have hl := lift_rep_plus3 (ih (by omega))
      have e1 : 18 * (17 * 18 ^ (m' + 1)) = 17 * 18 ^ (m' + 2) := by
        rw [Nat.pow_succ 18 (m' + 1)]; omega
      have e2 : 18 * 18 ^ (m' + 1) = 18 ^ (m' + 2) := by
        rw [Nat.pow_succ 18 (m' + 1), Nat.mul_comm]
      rw [e1, e2] at hl
      exact hl

/-- Symmetric twin base run: `3223` (`CBBC`) gives a period-18 run of length 24 at index 843 = 18 * 47 - 3. -/
theorem base_CBBC_843 : IsRep 843 18 24 := by
  intro t ht
  have hs46 : seq 46 = .s3 := by rw [seq_eq_seqSmall 46 (by omega)]; decide
  have hs47 : seq 47 = .s2 := by rw [seq_eq_seqSmall 47 (by omega)]; decide
  have hs48 : seq 48 = .s2 := by rw [seq_eq_seqSmall 48 (by omega)]; decide
  have hs49 : seq 49 = .s3 := by rw [seq_eq_seqSmall 49 (by omega)]; decide
  have e1 : 843 + t = 18 * 46 + (15 + t) := by omega
  have e2 : 843 + 18 + t = 18 * 46 + (33 + t) := by omega
  rw [e1, e2, seq_fourBlock 46 (15 + t) (by omega), seq_fourBlock 46 (33 + t) (by omega),
    hs46, hs47, hs48, hs49]
  have hchk : forAllNat 24 (fun t =>
      col4 .s3 .s2 .s2 .s3 (15 + t) == col4 .s3 .s2 .s2 .s3 (33 + t)) = true := by decide
  exact beq_iff_eq.mp (forAllNat_spec hchk t ht)

/-- Symmetric optimal twin (`3223` → `CBBC`): achieves `liftRun k` at every level k ≥ 1. -/
theorem family_CBBC (k : Nat) (hk : k ≥ 1) :
    IsRep (843 * 18 ^ (k - 1)) (18 ^ k) (liftRun k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa [liftRun] using base_CBBC_843
    | succ m' =>
      have hl := lift_rep_plus3 (ih (by omega))
      have e1 : 18 * (843 * 18 ^ (m' + 1 - 1)) = 843 * 18 ^ (m' + 2 - 1) := by
        have hs1 : m' + 1 - 1 = m' := by omega
        have hs2 : m' + 2 - 1 = m' + 1 := by omega
        rw [hs1, hs2, Nat.pow_succ 18 m']; omega
      have e2 : 18 * 18 ^ (m' + 1) = 18 ^ (m' + 2) := by
        rw [Nat.pow_succ 18 (m' + 1), Nat.mul_comm]
      rw [e1, e2] at hl
      exact hl

/-- **Theorem 4.1 (Supremum Tightness):** For every rational `a / b < 239 / 102`,
    there exists a non-empty repetition `(i, p, r)` (`p > 0, r > 0`) in x with exponent strictly exceeding `a / b`. -/
theorem critical_exponent_tight (a b : Nat) (hb : b > 0) (hlt : 102 * a < 239 * b) :
    ∃ i p r, p > 0 ∧ r > 0 ∧ IsRep i p r ∧ a * p < b * (p + r) := by
  let k := 18 * b + 1
  have hk1 : k ≥ 1 := by omega
  have hpow : 18 * b < 18 ^ k := by
    have hle := nat_le_pow18 k
    omega
  have hrpos : liftRun k > 0 := by
    have hk_eq : k = (18 * b) + 1 := rfl
    rw [hk_eq]
    cases h : 18 * b with
    | zero => simp [liftRun]
    | succ m => simp [liftRun]
  refine ⟨8 * 18 ^ k, 18 ^ k, liftRun k, Nat.pow_pos (by omega), hrpos, family_ABBA k hk1, ?_⟩
  have hf := liftRun_formula k hk1
  have hmul : 102 * (a * 18 ^ k) < 102 * (b * (18 ^ k + liftRun k)) := by
    have h1 : 102 * (b * (18 ^ k + liftRun k)) + 18 * b = 239 * b * 18 ^ k := by
      have := congrArg (b * ·) hf
      rw [Nat.mul_add] at this
      have l1 : b * (102 * (18 ^ k + liftRun k)) = 102 * (b * (18 ^ k + liftRun k)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm b 102, Nat.mul_assoc]
      have l2 : b * 18 = 18 * b := Nat.mul_comm b 18
      have l3 : b * (239 * 18 ^ k) = 239 * b * 18 ^ k := by
        rw [← Nat.mul_assoc, Nat.mul_comm b 239]
      rw [l1, l2, l3] at this
      exact this
    have h2 : 102 * (a * 18 ^ k) = (102 * a) * 18 ^ k := (Nat.mul_assoc 102 a (18 ^ k)).symm
    have h3 : (102 * a + 1) * 18 ^ k ≤ (239 * b) * 18 ^ k :=
      Nat.mul_le_mul_right (18 ^ k) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega
  omega

end DihedralSeq
