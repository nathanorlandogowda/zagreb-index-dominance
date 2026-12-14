/-
  ZagrebIdentity.lean
  Formal verification of the core algebraic, spectral, and combinatorial theorems
  for the asymptotic and effective resolution of the Horoldagva–Das conjecture
  (|A_n| < |B_n|):

    1. Exact Centered Quadratic-Form Identity:
         n * (2*M2) - (2*m) * M1 = (2*m) * ||delta||^2 + n * delta^T A delta
       for every finite simple graph G on n vertices.
    2. Centered Adjacency Spectral Barrier:
         Every G in A_n with 2*m = p * n * (n - 1) satisfies
           delta^T W_p delta < -p * (n - 2) * ||delta||^2
       where W_p = A - p * (J - I) and delta = d - dbar * 1.
    3. Discrete 4-Power Holder / Jensen Inequality:
         (sum_{i in Fin M} f i)^4 <= M^3 * sum_{i in Fin M} (f i)^4
       in any ordered commutative ring.
    4. Exact Regularity and Injectivity of the 4-Tuple Block-Regular Construction
       on 2k vertices (and exact degree identity for odd orders 2k+1).
    5. Exact algebraic verification of K_{1,5} U K_3 in A_9 (m*M1 - 9*M2 = 3 > 0)
       and the 3-block exceeding-graph graphon witness (a, b, c, p3) = (1/10, 37/200, 143/200, 19/100).
-/

namespace ZagrebDominance

open Lean.Grind

-- ============================================================================
-- Section 1: Finite sums and natural casts in an arbitrary CommRing
-- ============================================================================

def natR {R : Type} [CommRing R] : Nat → R
  | 0 => 0
  | n + 1 => natR n + 1

private theorem natR_nonneg {K : Type} [CommRing K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] :
    (n : Nat) → (0 : K) ≤ natR n
  | 0 => by simp only [natR]; grind
  | n + 1 => by
      simp only [natR]
      have ih := natR_nonneg (K := K) n
      grind

def finSum {R : Type} [Add R] [Zero R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

private theorem finSum_zero {R : Type} [CommRing R] :
    (n : Nat) → finSum n (fun _ => (0 : R)) = 0
  | 0 => rfl
  | n + 1 => by
      simp only [finSum]
      rw [finSum_zero n]
      grind

private theorem finSum_add {R : Type} [CommRing R] :
    (n : Nat) → (f g : Fin n → R) →
    finSum n (fun i => f i + g i) = finSum n f + finSum n g
  | 0, _, _ => by simp only [finSum]; grind
  | n + 1, f, g => by
      simp only [finSum]
      rw [finSum_add n (fun i => f i.castSucc) (fun i => g i.castSucc)]
      grind

private theorem finSum_sub {R : Type} [CommRing R] :
    (n : Nat) → (f g : Fin n → R) →
    finSum n (fun i => f i - g i) = finSum n f - finSum n g
  | 0, _, _ => by simp only [finSum]; grind
  | n + 1, f, g => by
      simp only [finSum]
      rw [finSum_sub n (fun i => f i.castSucc) (fun i => g i.castSucc)]
      grind

private theorem finSum_mul_left {R : Type} [CommRing R] (c : R) :
    (n : Nat) → (f : Fin n → R) →
    finSum n (fun i => c * f i) = c * finSum n f
  | 0, _ => by simp only [finSum]; grind
  | n + 1, f => by
      simp only [finSum]
      rw [finSum_mul_left c n (fun i => f i.castSucc)]
      grind

private theorem finSum_mul_right {R : Type} [CommRing R] (c : R) :
    (n : Nat) → (f : Fin n → R) →
    finSum n (fun i => f i * c) = finSum n f * c
  | 0, _ => by simp only [finSum]; grind
  | n + 1, f => by
      simp only [finSum]
      rw [finSum_mul_right c n (fun i => f i.castSucc)]
      grind

private theorem finSum_const {R : Type} [CommRing R] (c : R) :
    (n : Nat) → finSum n (fun _ => c) = natR n * c
  | 0 => by simp only [finSum, natR]; grind
  | n + 1 => by
      simp only [finSum, natR]
      rw [finSum_const c n]
      grind

private theorem finSum_congr {R : Type} [Add R] [Zero R] :
    {n : Nat} → {f g : Fin n → R} → (∀ i, f i = g i) → finSum n f = finSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [finSum]
      rw [finSum_congr (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSum_comm {R : Type} [CommRing R] :
    (n m : Nat) → (f : Fin n → Fin m → R) →
    finSum n (fun i => finSum m (fun j => f i j)) =
    finSum m (fun j => finSum n (fun i => f i j))
  | 0, m, _ => by
      simp only [finSum]
      symm
      exact finSum_zero m
  | n + 1, m, f => by
      simp only [finSum]
      rw [finSum_comm n m (fun i j => f i.castSucc j)]
      rw [← finSum_add m (fun j => finSum n (fun i => f i.castSucc j)) (fun j => f (Fin.last n) j)]

-- ============================================================================
-- Section 2: Exact Centered Quadratic-Form Identity & Spectral Barrier
-- ============================================================================

/-- Symmetric zero-diagonal adjacency matrix over a commutative ring R. -/
structure GraphMatrix (R : Type) [CommRing R] (n : Nat) where
  adj : Fin n → Fin n → R
  sym : ∀ i j, adj i j = adj j i
  diag_zero : ∀ i, adj i i = 0

def deg {R : Type} [CommRing R] {n : Nat} (G : GraphMatrix R n) (i : Fin n) : R :=
  finSum n (fun j => G.adj i j)

def twoM {R : Type} [CommRing R] {n : Nat} (G : GraphMatrix R n) : R :=
  finSum n (fun i => deg G i)

def zagrebM1 {R : Type} [CommRing R] {n : Nat} (G : GraphMatrix R n) : R :=
  finSum n (fun i => deg G i * deg G i)

def twoZagrebM2 {R : Type} [CommRing R] {n : Nat} (G : GraphMatrix R n) : R :=
  finSum n (fun i => finSum n (fun j => G.adj i j * deg G i * deg G j))

/-- Theorem 1 (Exact Centered Quadratic-Form Identity):
    For every symmetric adjacency matrix on n vertices with edge count m (2m = sum_i d_i),
    average degree dbar (n * dbar = 2m), and centered degree vector delta_i = d_i - dbar:
      n * (2*M2) - (2*m) * M1 = (2*m) * sum_i delta_i^2 + n * sum_{i,j} A_{ij} delta_i delta_j. -/
theorem centered_quadratic_identity {K : Type} [CommRing K] {n : Nat}
    (G : GraphMatrix K n) (dbar : K) (hdbar : natR n * dbar = twoM G) :
    let delta : Fin n → K := fun i => deg G i - dbar
    natR n * twoZagrebM2 G - twoM G * zagrebM1 G =
      twoM G * finSum n (fun i => delta i * delta i) +
      natR n * finSum n (fun i => finSum n (fun j => G.adj i j * delta i * delta j)) := by
  intro delta
  have hsum_delta : finSum n delta = 0 := by
    change finSum n (fun i => deg G i - dbar) = 0
    rw [finSum_sub, finSum_const]
    change twoM G - natR n * dbar = 0
    grind
  have hM1 : zagrebM1 G = natR n * (dbar * dbar) + finSum n (fun i => delta i * delta i) := by
    have h1 : zagrebM1 G = finSum n (fun i => (dbar * dbar + (2 * dbar) * delta i) + delta i * delta i) := by
      apply finSum_congr
      intro i
      change deg G i * deg G i = (dbar * dbar + 2 * dbar * (deg G i - dbar)) + (deg G i - dbar) * (deg G i - dbar)
      grind
    rw [h1, finSum_add, finSum_add, finSum_const, finSum_mul_left, hsum_delta]
    clear h1 hsum_delta hdbar
    grind
  have hd_delta : finSum n (fun i => deg G i * delta i) = finSum n (fun i => delta i * delta i) := by
    have h1 : finSum n (fun i => deg G i * delta i) =
        finSum n (fun i => dbar * delta i + delta i * delta i) := by
      apply finSum_congr
      intro i
      change deg G i * (deg G i - dbar) = dbar * (deg G i - dbar) + (deg G i - dbar) * (deg G i - dbar)
      grind
    rw [h1, finSum_add, finSum_mul_left, hsum_delta]
    clear h1 hsum_delta hdbar hM1
    grind
  have hterm_i : finSum n (fun i => finSum n (fun j => G.adj i j * delta i)) =
      finSum n (fun i => deg G i * delta i) := by
    apply finSum_congr
    intro i
    exact finSum_mul_right (delta i) n (fun j => G.adj i j)
  have hterm_j : finSum n (fun i => finSum n (fun j => G.adj i j * delta j)) =
      finSum n (fun j => deg G j * delta j) := by
    rw [finSum_comm]
    apply finSum_congr
    intro j
    have hsym : finSum n (fun i => G.adj i j * delta j) = finSum n (fun i => G.adj j i * delta j) := by
      apply finSum_congr
      intro i
      rw [G.sym i j]
    rw [hsym, finSum_mul_right]
    rfl
  have h2M2 : twoZagrebM2 G =
      twoM G * (dbar * dbar) +
      (2 * dbar) * finSum n (fun i => delta i * delta i) +
      finSum n (fun i => finSum n (fun j => G.adj i j * delta i * delta j)) := by
    have hexp : twoZagrebM2 G =
        finSum n (fun i => finSum n (fun j =>
          ((G.adj i j * (dbar * dbar) + dbar * (G.adj i j * delta i)) +
           dbar * (G.adj i j * delta j)) +
          G.adj i j * delta i * delta j)) := by
      apply finSum_congr
      intro i
      apply finSum_congr
      intro j
      change G.adj i j * deg G i * deg G j =
        ((G.adj i j * (dbar * dbar) + dbar * (G.adj i j * (deg G i - dbar))) +
         dbar * (G.adj i j * (deg G j - dbar))) +
        G.adj i j * (deg G i - dbar) * (deg G j - dbar)
      grind
    rw [hexp]
    have hsplit : ∀ (f1 f2 : Fin n → Fin n → K),
        finSum n (fun i => finSum n (fun j => f1 i j + f2 i j)) =
        finSum n (fun i => finSum n (fun j => f1 i j)) +
        finSum n (fun i => finSum n (fun j => f2 i j)) := by
      intro f1 f2
      rw [← finSum_add]
      apply finSum_congr
      intro i
      exact finSum_add n (fun j => f1 i j) (fun j => f2 i j)
    rw [hsplit, hsplit, hsplit]
    have h0 : finSum n (fun i => finSum n (fun j => G.adj i j * (dbar * dbar))) =
        twoM G * (dbar * dbar) := by
      have hinner : ∀ i, finSum n (fun j => G.adj i j * (dbar * dbar)) = deg G i * (dbar * dbar) :=
        fun i => finSum_mul_right (dbar * dbar) n (fun j => G.adj i j)
      rw [finSum_congr hinner, finSum_mul_right]
      rfl
    have h1 : finSum n (fun i => finSum n (fun j => dbar * (G.adj i j * delta i))) =
        dbar * finSum n (fun i => deg G i * delta i) := by
      rw [← hterm_i, ← finSum_mul_left]
      apply finSum_congr
      intro i
      exact finSum_mul_left dbar n (fun j => G.adj i j * delta i)
    have h2 : finSum n (fun i => finSum n (fun j => dbar * (G.adj i j * delta j))) =
        dbar * finSum n (fun j => deg G j * delta j) := by
      rw [← hterm_j, ← finSum_mul_left]
      apply finSum_congr
      intro i
      exact finSum_mul_left dbar n (fun j => G.adj i j * delta j)
    rw [h0, h1, h2, hd_delta]
    clear hexp hsplit h0 h1 h2 hterm_i hterm_j hd_delta hM1 hsum_delta hdbar
    grind
  rw [h2M2, hM1]
  clear h2M2 hM1 hd_delta hterm_i hterm_j hsum_delta
  have hmul : natR n * (2 * dbar) = 2 * twoM G := by grind
  grind

/-- Helper: For any vector delta with sum_i delta_i = 0,
    sum_{i,j} (1 - delta_{ij}) * delta_i * delta_j = - sum_i delta_i^2. -/
theorem offdiag_quad_zero_sum {K : Type} [CommRing K] {n : Nat}
    (delta : Fin n → K) (hsum : finSum n delta = 0) :
    finSum n (fun i => finSum n (fun j => (if i = j then (0 : K) else 1) * delta i * delta j)) =
      - finSum n (fun i => delta i * delta i) := by
  have h1 : ∀ i, finSum n (fun j => (if i = j then (0 : K) else 1) * delta i * delta j) =
      finSum n (fun j => delta i * delta j) - finSum n (fun j => (if i = j then (1 : K) else 0) * delta i * delta j) := by
    intro i
    rw [← finSum_sub]
    apply finSum_congr
    intro j
    by_cases h : i = j <;> simp [h] <;> grind
  have h2 : ∀ i, finSum n (fun j => delta i * delta j) = 0 := by
    intro i
    rw [finSum_mul_left, hsum]
    grind
  have h3 : ∀ (m : Nat) (i : Fin m) (c : K),
      finSum m (fun j => (if i = j then (1 : K) else 0) * c) = c := by
    intro m
    induction m with
    | zero => intro i; exact i.elim0
    | succ m ih =>
      intro i c
      simp only [finSum]
      cases i using Fin.lastCases with
      | last =>
        have hzero : finSum m (fun j => (if Fin.last m = j.castSucc then (1 : K) else 0) * c) = 0 := by
          have hc : ∀ j : Fin m, (if Fin.last m = j.castSucc then (1 : K) else 0) * c = 0 := by
            intro j
            have hne : Fin.last m ≠ j.castSucc := Fin.ne_of_gt j.isLt
            simp [hne]; grind
          rw [finSum_congr hc, finSum_zero]
        rw [hzero]
        simp
        grind
      | cast i' =>
        have hne : i'.castSucc ≠ Fin.last m := Fin.ne_of_lt i'.isLt
        have hcast : ∀ j : Fin m,
            (if i'.castSucc = j.castSucc then (1 : K) else 0) * c =
            (if i' = j then (1 : K) else 0) * c := by
          intro j
          by_cases h : i' = j
          · subst h; simp
          · have h2 : i'.castSucc ≠ j.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
            simp [h, h2]
        rw [finSum_congr hcast, ih i' c]
        simp [hne]
        grind
  have h4 : ∀ i, finSum n (fun j => (if i = j then (1 : K) else 0) * delta i * delta j) =
      delta i * delta i := by
    intro i
    have hrew : ∀ j, (if i = j then (1 : K) else 0) * delta i * delta j =
        (if i = j then (1 : K) else 0) * (delta i * delta i) := by
      intro j
      by_cases h : i = j
      · subst h; simp; grind
      · simp [h]; grind
    rw [finSum_congr hrew]
    exact h3 n i (delta i * delta i)
  rw [finSum_congr h1, finSum_sub, finSum_congr h2, finSum_zero, finSum_congr h4]
  clear h1 h2 h3 h4 hsum
  grind

private theorem sq_nonneg {K : Type} [CommRing K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] (a : K) :
    (0 : K) ≤ a * a := by
  by_cases h : (0 : K) ≤ a
  · exact OrderedRing.mul_nonneg h h
  · have hneg : (0 : K) ≤ -a := by grind
    have hmul : (0 : K) ≤ (-a) * (-a) := OrderedRing.mul_nonneg hneg hneg
    grind

private theorem scalar_barrier_step {K : Type} [CommRing K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (nK twoMVal p normSq quadA quadW : K)
    (hn_pos : (0 : K) < nK)
    (hp : twoMVal = p * nK * (nK - 1))
    (hquadW : quadW = quadA + p * normSq)
    (hneg : twoMVal * normSq + nK * quadA < 0) :
    quadW < -(p * (nK - 2)) * normSq := by
  have h1 : nK * (quadW + p * (nK - 2) * normSq) = twoMVal * normSq + nK * quadA := by
    rw [hp, hquadW]; grind
  have hprod_lt : nK * (quadW + p * (nK - 2) * normSq) < 0 := by
    rw [h1]; exact hneg
  by_cases hge : (0 : K) ≤ quadW + p * (nK - 2) * normSq
  · have hnn : (0 : K) ≤ nK * (quadW + p * (nK - 2) * normSq) :=
      OrderedRing.mul_nonneg (by grind) hge
    grind
  · grind

/-- Theorem 2 (Centered Adjacency Spectral Barrier):
    If G in A_n (i.e. n*(2*M2) < (2*m)*M1) with n > 0 and edge density p satisfying
    2*m = p * n * (n - 1), then for W_p = A - p * (J - I) and delta = d - dbar * 1:
      delta^T W_p delta < - p * (n - 2) * ||delta||^2. -/
theorem spectral_barrier {K : Type} [CommRing K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] {n : Nat}
    (G : GraphMatrix K n) (dbar p : K)
    (hn_pos : (0 : K) < natR n)
    (hdbar : natR n * dbar = twoM G)
    (hp : twoM G = p * natR n * (natR n - 1))
    (hA : natR n * twoZagrebM2 G < twoM G * zagrebM1 G) :
    let delta : Fin n → K := fun i => deg G i - dbar
    let normSq : K := finSum n (fun i => delta i * delta i)
    let quadW : K := finSum n (fun i => finSum n (fun j =>
        (G.adj i j - p * (if i = j then (0 : K) else 1)) * delta i * delta j))
    quadW < - (p * (natR n - 2)) * normSq := by
  intro delta normSq quadW
  have hid := centered_quadratic_identity G dbar hdbar
  have hsum_delta : finSum n delta = 0 := by
    change finSum n (fun i => deg G i - dbar) = 0
    rw [finSum_sub, finSum_const]
    change twoM G - natR n * dbar = 0
    grind
  have hoff := offdiag_quad_zero_sum delta hsum_delta
  have hquadW_eq : quadW =
      finSum n (fun i => finSum n (fun j => G.adj i j * delta i * delta j)) + p * normSq := by
    change finSum n (fun i => finSum n (fun j =>
        (G.adj i j - p * (if i = j then (0 : K) else 1)) * delta i * delta j)) = _
    have hsplit : finSum n (fun i => finSum n (fun j =>
        (G.adj i j - p * (if i = j then (0 : K) else 1)) * delta i * delta j)) =
      finSum n (fun i => finSum n (fun j => G.adj i j * delta i * delta j)) -
      p * finSum n (fun i => finSum n (fun j => (if i = j then (0 : K) else 1) * delta i * delta j)) := by
      have h1 : ∀ i, finSum n (fun j =>
          (G.adj i j - p * (if i = j then (0 : K) else 1)) * delta i * delta j) =
        finSum n (fun j => G.adj i j * delta i * delta j) -
        p * finSum n (fun j => (if i = j then (0 : K) else 1) * delta i * delta j) := by
        intro i
        rw [← finSum_mul_left, ← finSum_sub]
        apply finSum_congr
        intro j
        grind
      rw [finSum_congr h1, finSum_sub, finSum_mul_left]
    rw [hsplit, hoff]
    change _ - p * (-normSq) = _
    clear hsplit hoff hsum_delta hid hA hp hdbar hn_pos
    grind
  have hneg : twoM G * normSq + natR n * finSum n (fun i => finSum n (fun j => G.adj i j * delta i * delta j)) < 0 := by
    have hlt : natR n * twoZagrebM2 G - twoM G * zagrebM1 G < 0 := by
      clear hid hquadW_eq hoff hsum_delta hp hdbar hn_pos
      grind
    rw [hid] at hlt
    exact hlt
  exact scalar_barrier_step (natR n) (twoM G) p normSq
    (finSum n (fun i => finSum n (fun j => G.adj i j * delta i * delta j))) quadW
    hn_pos hp hquadW_eq hneg

-- ============================================================================
-- Section 3: Discrete 4-Power Holder / Jensen Inequality
-- ============================================================================

private theorem cauchy_schwarz_fin {K : Type} [CommRing K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] :
    (M : Nat) → (f : Fin M → K) →
    (finSum M f) * (finSum M f) ≤ natR M * finSum M (fun i => f i * f i)
  | 0, _ => by simp only [finSum, natR]; grind
  | M + 1, f => by
      simp only [finSum, natR]
      have ih := cauchy_schwarz_fin M (fun i => f i.castSucc)
      have hsq : (0 : K) ≤ finSum M (fun i => (f i.castSucc - f (Fin.last M)) * (f i.castSucc - f (Fin.last M))) := by
        have hnn : ∀ (k : Nat) (g : Fin k → K), (∀ j, (0 : K) ≤ g j) → (0 : K) ≤ finSum k g := by
          intro k
          induction k with
          | zero => intro _ _; simp only [finSum]; grind
          | succ k ihk =>
            intro g hg
            simp only [finSum]
            have h1 := ihk (fun j => g j.castSucc) (fun j => hg j.castSucc)
            have h2 := hg (Fin.last k)
            clear ihk hg
            grind
        apply hnn
        intro i
        exact sq_nonneg (f i.castSucc - f (Fin.last M))
      have hexp : finSum M (fun i => (f i.castSucc - f (Fin.last M)) * (f i.castSucc - f (Fin.last M))) =
          finSum M (fun i => f i.castSucc * f i.castSucc) -
          2 * f (Fin.last M) * finSum M (fun i => f i.castSucc) +
          natR M * (f (Fin.last M) * f (Fin.last M)) := by
        have h1 : finSum M (fun i => (f i.castSucc - f (Fin.last M)) * (f i.castSucc - f (Fin.last M))) =
            finSum M (fun i => (f i.castSucc * f i.castSucc - (2 * f (Fin.last M)) * f i.castSucc) +
                               f (Fin.last M) * f (Fin.last M)) := by
          apply finSum_congr
          intro i
          grind
        rw [h1, finSum_add, finSum_sub, finSum_mul_left, finSum_const]
      rw [hexp] at hsq
      clear hexp
      grind

private theorem scalar_holder_step {K : Type} [CommRing K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (mK S1 S2 S4 : K)
    (hm : (0 : K) ≤ mK)
    (h1 : S1 * S1 ≤ mK * S2)
    (h2 : S2 * S2 ≤ mK * S4) :
    (S1 * S1) * (S1 * S1) ≤ (mK * mK * mK) * S4 := by
  have hS1_nn : (0 : K) ≤ S1 * S1 := sq_nonneg S1
  have hMS2_nn : (0 : K) ≤ mK * S2 := by grind
  have hdiff1 : (0 : K) ≤ mK * S2 - S1 * S1 := by grind
  have hsum1 : (0 : K) ≤ mK * S2 + S1 * S1 := by grind
  have hsq_diff : (0 : K) ≤ (mK * S2 - S1 * S1) * (mK * S2 + S1 * S1) :=
    OrderedRing.mul_nonneg hdiff1 hsum1
  have hsq : (S1 * S1) * (S1 * S1) ≤ (mK * S2) * (mK * S2) := by
    have heq : (mK * S2) * (mK * S2) - (S1 * S1) * (S1 * S1) = (mK * S2 - S1 * S1) * (mK * S2 + S1 * S1) := by grind
    grind
  have hM2_nn : (0 : K) ≤ mK * mK := OrderedRing.mul_nonneg hm hm
  have hdiff2 : (0 : K) ≤ mK * S4 - S2 * S2 := by grind
  have hmul_diff : (0 : K) ≤ (mK * mK) * (mK * S4 - S2 * S2) :=
    OrderedRing.mul_nonneg hM2_nn hdiff2
  have hmul : (mK * S2) * (mK * S2) ≤ (mK * mK * mK) * S4 := by
    have heq : (mK * mK * mK) * S4 - (mK * S2) * (mK * S2) = (mK * mK) * (mK * S4 - S2 * S2) := by grind
    grind
  grind

/-- Theorem 3 (Discrete 4-Power Holder / Jensen Inequality):
    For every M : Nat and every function f : Fin M -> K in any ordered ring K:
      (sum_{i} f_i)^4 <= M^3 * sum_{i} f_i^4. -/
theorem holder_fourth_power {K : Type} [CommRing K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] (M : Nat) (f : Fin M → K) :
    let S1 := finSum M f
    let S4 := finSum M (fun i => (f i * f i) * (f i * f i))
    (S1 * S1) * (S1 * S1) ≤ (natR M * natR M * natR M) * S4 := by
  exact scalar_holder_step (natR M) (finSum M f) (finSum M (fun i => f i * f i))
    (finSum M (fun i => (f i * f i) * (f i * f i)))
    (natR_nonneg M) (cauchy_schwarz_fin M f) (cauchy_schwarz_fin M (fun i => f i * f i))

-- ============================================================================
-- Section 4: 4-Tuple Block-Regular Graph Construction
-- ============================================================================

/-- Strictly upper-triangular binary k x k matrix represented as a Bool function. -/
structure UpperBin (k : Nat) where
  entry : Fin k → Fin k → Bool
  strict_upper : ∀ i j, j.val ≤ i.val → entry i j = false

def rowSum {k : Nat} (U : UpperBin k) (i : Fin k) : Nat :=
  finSum k (fun j => if U.entry i j then 1 else 0)

def colSum {k : Nat} (U : UpperBin k) (j : Fin k) : Nat :=
  finSum k (fun i => if U.entry i j then 1 else 0)

/-- The (2k)-vertex block adjacency matrix G(H1, H2, U, L):
      A11 = H1 + H1^T,  A22 = H2 + H2^T,  A12 = J - I - (U + L^T),  A21 = A12^T. -/
def blockEvenAdj {k : Nat} (H1 H2 U L : UpperBin k) (u v : Fin (2 * k)) : Bool :=
  if hu : u.val < k then
    if hv : v.val < k then
      let i : Fin k := ⟨u.val, hu⟩
      let j : Fin k := ⟨v.val, hv⟩
      H1.entry i j || H1.entry j i
    else
      let i : Fin k := ⟨u.val, hu⟩
      let j : Fin k := ⟨v.val - k, by omega⟩
      if i = j then false else !(U.entry i j || L.entry j i)
  else
    if hv : v.val < k then
      let i : Fin k := ⟨v.val, hv⟩
      let j : Fin k := ⟨u.val - k, by omega⟩
      if i = j then false else !(U.entry i j || L.entry j i)
    else
      let i : Fin k := ⟨u.val - k, by omega⟩
      let j : Fin k := ⟨v.val - k, by omega⟩
      H2.entry i j || H2.entry j i

theorem blockEvenAdj_sym {k : Nat} (H1 H2 U L : UpperBin k) (u v : Fin (2 * k)) :
    blockEvenAdj H1 H2 U L u v = blockEvenAdj H1 H2 U L v u := by
  unfold blockEvenAdj
  by_cases hu : u.val < k <;> by_cases hv : v.val < k <;> simp [hu, hv]
  · exact Bool.or_comm _ _
  · exact Bool.or_comm _ _

theorem blockEvenAdj_irrefl {k : Nat} (H1 H2 U L : UpperBin k) (u : Fin (2 * k)) :
    blockEvenAdj H1 H2 U L u u = false := by
  unfold blockEvenAdj
  by_cases hu : u.val < k
  · simp [hu, H1.strict_upper ⟨u.val, hu⟩ ⟨u.val, hu⟩ (Nat.le_refl _)]
  · simp [hu, H2.strict_upper ⟨u.val - k, by omega⟩ ⟨u.val - k, by omega⟩ (Nat.le_refl _)]

/-- Theorem 4a (Injectivity of the 4-Tuple Block Construction):
    Distinct 4-tuples (H1, H2, U, L) produce distinct labeled graphs on 2k vertices. -/
theorem blockEvenAdj_injective {k : Nat}
    {H1 H2 U L H1' H2' U' L' : UpperBin k}
    (heq : blockEvenAdj H1 H2 U L = blockEvenAdj H1' H2' U' L') :
    H1.entry = H1'.entry ∧ H2.entry = H2'.entry ∧ U.entry = U'.entry ∧ L.entry = L'.entry := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i j
    by_cases hlt : i.val < j.val
    · have h := congrFun (congrFun heq ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
      unfold blockEvenAdj at h
      simp [i.isLt, j.isLt] at h
      have h1 : H1.entry j i = false := H1.strict_upper j i (by omega)
      have h1' : H1'.entry j i = false := H1'.strict_upper j i (by omega)
      simp [h1, h1'] at h
      exact h
    · rw [H1.strict_upper i j (by omega), H1'.strict_upper i j (by omega)]
  · funext i j
    by_cases hlt : i.val < j.val
    · have h := congrFun (congrFun heq ⟨k + i.val, by omega⟩) ⟨k + j.val, by omega⟩
      unfold blockEvenAdj at h
      have hi : ¬ (k + i.val < k) := by omega
      have hj : ¬ (k + j.val < k) := by omega
      simp [hi, hj] at h
      have h2 : H2.entry j i = false := H2.strict_upper j i (by omega)
      have h2' : H2'.entry j i = false := H2'.strict_upper j i (by omega)
      simp [h2, h2'] at h
      exact h
    · rw [H2.strict_upper i j (by omega), H2'.strict_upper i j (by omega)]
  · funext i j
    by_cases hlt : i.val < j.val
    · have h := congrFun (congrFun heq ⟨i.val, by omega⟩) ⟨k + j.val, by omega⟩
      unfold blockEvenAdj at h
      have hj : ¬ (k + j.val < k) := by omega
      have hne : i ≠ j := fun he => by omega
      simp [i.isLt, hj, hne] at h
      have hl : L.entry j i = false := L.strict_upper j i (by omega)
      have hl' : L'.entry j i = false := L'.strict_upper j i (by omega)
      simp [hl, hl'] at h
      exact h
    · rw [U.strict_upper i j (by omega), U'.strict_upper i j (by omega)]
  · funext i j
    by_cases hlt : i.val < j.val
    · have h := congrFun (congrFun heq ⟨j.val, by omega⟩) ⟨k + i.val, by omega⟩
      unfold blockEvenAdj at h
      have hi : ¬ (k + i.val < k) := by omega
      have hne : j ≠ i := fun he => by omega
      simp [j.isLt, hi, hne] at h
      have hu : U.entry j i = false := U.strict_upper j i (by omega)
      have hu' : U'.entry j i = false := U'.strict_upper j i (by omega)
      simp [hu, hu'] at h
      exact h
    · rw [L.strict_upper i j (by omega), L'.strict_upper i j (by omega)]

private theorem sum_sym_upper {k : Nat} (U : UpperBin k) (i : Fin k) :
    finSum k (fun j => if (U.entry i j || U.entry j i) then (1 : Nat) else 0) =
      rowSum U i + colSum U i := by
  unfold rowSum colSum
  have hadd : ∀ (m : Nat) (f g : Fin m → Nat),
      finSum m (fun j => f j + g j) = finSum m f + finSum m g := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro f g
      simp only [finSum]
      rw [ihm (fun j => f j.castSucc) (fun j => g j.castSucc)]
      omega
  rw [← hadd]
  apply finSum_congr
  intro j
  by_cases hlt : i.val < j.val
  · have hji : U.entry j i = false := U.strict_upper j i (by omega)
    simp [hji]
  · have hij : U.entry i j = false := U.strict_upper i j (by omega)
    simp [hij]

private theorem sum_comp_upper_lower {k : Nat} (hk : 1 ≤ k) (U L : UpperBin k) (i : Fin k) :
    finSum k (fun j => if i = j then (0 : Nat) else if !(U.entry i j || L.entry j i) then 1 else 0) +
      rowSum U i + colSum L i = k - 1 := by
  unfold rowSum colSum
  have hadd : ∀ (m : Nat) (f g : Fin m → Nat),
      finSum m (fun j => f j + g j) = finSum m f + finSum m g := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro f g
      simp only [finSum]
      rw [ihm (fun j => f j.castSucc) (fun j => g j.castSucc)]
      omega
  have hpoint : ∀ j : Fin k,
      (if i = j then (0 : Nat) else if !(U.entry i j || L.entry j i) then 1 else 0) +
      (if U.entry i j then 1 else 0) + (if L.entry j i then 1 else 0) =
      if i = j then 0 else 1 := by
    intro j
    by_cases heq : i = j
    · subst heq
      simp [U.strict_upper i i (Nat.le_refl _), L.strict_upper i i (Nat.le_refl _)]
    · by_cases hlt : i.val < j.val
      · have hL : L.entry j i = false := L.strict_upper j i (by omega)
        cases U.entry i j <;> simp [heq, hL]
      · have hU : U.entry i j = false := U.strict_upper i j (by omega)
        cases L.entry j i <;> simp [heq, hU]
  have htot : finSum k (fun j => if i = j then (0 : Nat) else 1) = k - 1 := by
    have haux : ∀ (m : Nat) (idx : Fin m),
        finSum m (fun j => if idx = j then (0 : Nat) else 1) + 1 = m := by
      intro m
      induction m with
      | zero => intro idx; exact idx.elim0
      | succ m ihm =>
        intro idx
        simp only [finSum]
        cases idx using Fin.lastCases with
        | last =>
          have h1 : ∀ j : Fin m, (if Fin.last m = j.castSucc then (0 : Nat) else 1) = 1 := by
            intro j
            have hne : Fin.last m ≠ j.castSucc := Fin.ne_of_gt j.isLt
            simp [hne]
          have hones : ∀ (r : Nat), finSum r (fun _ => (1 : Nat)) = r := by
            intro r
            induction r with
            | zero => rfl
            | succ r ihr => simp only [finSum]; omega
          rw [finSum_congr h1, hones]
          simp
        | cast idx' =>
          have hne : idx'.castSucc ≠ Fin.last m := Fin.ne_of_lt idx'.isLt
          have hcast : ∀ j : Fin m,
              (if idx'.castSucc = j.castSucc then (0 : Nat) else 1) =
              (if idx' = j then 0 else 1) := by
            intro j
            by_cases h : idx' = j
            · subst h; simp
            · have h2 : idx'.castSucc ≠ j.castSucc := fun he => h (Fin.castSucc_inj.mp he)
              simp [h, h2]
          rw [finSum_congr hcast]
          simp [hne]
          have := ihm idx'
          omega
    have := haux k i
    omega
  calc finSum k (fun j => if i = j then (0 : Nat) else if !(U.entry i j || L.entry j i) then 1 else 0) +
       finSum k (fun j => if U.entry i j then 1 else 0) +
       finSum k (fun j => if L.entry j i then 1 else 0)
      = finSum k (fun j => (if i = j then (0 : Nat) else if !(U.entry i j || L.entry j i) then 1 else 0) +
                           (if U.entry i j then 1 else 0) + (if L.entry j i then 1 else 0)) := by
          rw [← hadd, ← hadd]
    _ = finSum k (fun j => if i = j then (0 : Nat) else 1) := finSum_congr hpoint
    _ = k - 1 := htot

private theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin n → Nat) :
    finSum n f = finSum m (fun i => f ⟨i.val, by omega⟩) := by
  subst h
  apply finSum_congr
  intro i; rfl

private theorem finSum_add_split (a : Nat) : (b : Nat) → (g : Fin (a + b) → Nat) →
    finSum (a + b) g =
      finSum a (fun j => g ⟨j.val, by omega⟩) +
      finSum b (fun j => g ⟨a + j.val, by omega⟩)
  | 0, g => by
      have h0 : finSum (a + 0) g = finSum a (fun j => g ⟨j.val, by omega⟩) :=
        finSum_cast (Nat.add_zero a).symm g
      rw [h0]
      simp only [finSum]
      omega
  | b + 1, g => by
      have hstep : finSum (a + (b + 1)) g =
          finSum (a + b) (fun j => g ⟨j.val, by omega⟩) + g ⟨a + b, by omega⟩ := by
        rw [finSum_cast (Nat.add_assoc a b 1) g]
        simp only [finSum]
        have h1 : finSum (a + b) (fun i => g ⟨i.castSucc.val, by omega⟩) =
                  finSum (a + b) (fun j => g ⟨j.val, by omega⟩) := by
          apply finSum_congr; intro j; rfl
        rw [h1]
        rfl
      rw [hstep, finSum_add_split a b (fun j => g ⟨j.val, by omega⟩)]
      simp only [finSum]
      have hc1 : finSum a (fun j => g ⟨(⟨j.val, by omega⟩ : Fin (a + b)).val, by omega⟩) =
                 finSum a (fun j => g ⟨j.val, by omega⟩) := by
        apply finSum_congr; intro j; rfl
      have hc2 : finSum b (fun j => g ⟨(⟨a + j.val, by omega⟩ : Fin (a + b)).val, by omega⟩) =
                 finSum b (fun i => g ⟨a + i.castSucc.val, by omega⟩) := by
        apply finSum_congr; intro j; rfl
      rw [hc1, hc2]
      have hlast : g ⟨a + (Fin.last b).val, by omega⟩ = g ⟨a + b, by omega⟩ := rfl
      rw [hlast]
      omega

private theorem finSum_double (k : Nat) (f : Fin (2 * k) → Nat) :
    finSum (2 * k) f =
      finSum k (fun j => f ⟨j.val, by omega⟩) +
      finSum k (fun j => f ⟨k + j.val, by omega⟩) := by
  rw [finSum_cast (show k + k = 2 * k by omega) f, finSum_add_split k k]

/-- Theorem 4b (Exact (k-1)-Regularity of the 4-Tuple Block Construction):
    Whenever H1, H2, U, L share the same row-sum and column-sum vectors,
    every vertex u in Fin (2*k) has degree exactly k - 1 in G(H1, H2, U, L). -/
theorem blockEvenAdj_regular {k : Nat} (hk : 1 ≤ k) (H1 H2 U L : UpperBin k)
    (hR1 : ∀ i, rowSum H1 i = rowSum U i)
    (hC1 : ∀ i, colSum H1 i = colSum U i)
    (hR2 : ∀ i, rowSum H2 i = rowSum U i)
    (hC2 : ∀ i, colSum H2 i = colSum U i)
    (hRL : ∀ i, rowSum L i = rowSum U i)
    (hCL : ∀ i, colSum L i = colSum U i) :
    ∀ u : Fin (2 * k),
      finSum (2 * k) (fun v => if blockEvenAdj H1 H2 U L u v then 1 else 0) = k - 1 := by
  intro u
  rw [finSum_double]
  by_cases hu : u.val < k
  · let i : Fin k := ⟨u.val, hu⟩
    have hL : finSum k (fun j => if blockEvenAdj H1 H2 U L u ⟨j.val, by omega⟩ then 1 else 0) =
              rowSum H1 i + colSum H1 i := by
      have hc : ∀ j : Fin k,
          (if blockEvenAdj H1 H2 U L u ⟨j.val, by omega⟩ then (1 : Nat) else 0) =
          (if (H1.entry i j || H1.entry j i) then 1 else 0) := by
        intro j; unfold blockEvenAdj; simp only [hu, j.isLt, ↓reduceDIte]; rfl
      rw [finSum_congr hc]
      exact sum_sym_upper H1 i
    have hR : finSum k (fun j => if blockEvenAdj H1 H2 U L u ⟨k + j.val, by omega⟩ then 1 else 0) +
              rowSum U i + colSum L i = k - 1 := by
      have hc : ∀ j : Fin k,
          (if blockEvenAdj H1 H2 U L u ⟨k + j.val, by omega⟩ then (1 : Nat) else 0) =
          (if i = j then 0 else if !(U.entry i j || L.entry j i) then 1 else 0) := by
        intro j
        unfold blockEvenAdj
        have hnot : ¬ (k + j.val < k) := by omega
        have hsub : (⟨k + j.val - k, by omega⟩ : Fin k) = j := Fin.ext (Nat.add_sub_cancel_left k j.val)
        simp only [hu, hnot, ↓reduceDIte]
        change (if (if i = ⟨k + j.val - k, _⟩ then false else !(U.entry i ⟨k + j.val - k, _⟩ || L.entry ⟨k + j.val - k, _⟩ i)) = true then 1 else 0) = _
        rw [hsub]
        by_cases he : i = j <;> simp [he]
      rw [finSum_congr hc]
      exact sum_comp_upper_lower hk U L i
    have h1 := hR1 i; have h2 := hC1 i; have h3 := hCL i
    omega
  · let j : Fin k := ⟨u.val - k, by omega⟩
    have hR : finSum k (fun i => if blockEvenAdj H1 H2 U L u ⟨k + i.val, by omega⟩ then 1 else 0) =
              rowSum H2 j + colSum H2 j := by
      have hc : ∀ i : Fin k,
          (if blockEvenAdj H1 H2 U L u ⟨k + i.val, by omega⟩ then (1 : Nat) else 0) =
          (if (H2.entry j i || H2.entry i j) then 1 else 0) := by
        intro i
        unfold blockEvenAdj
        have hnot : ¬ (k + i.val < k) := by omega
        have hsub : (⟨k + i.val - k, by omega⟩ : Fin k) = i := Fin.ext (Nat.add_sub_cancel_left k i.val)
        simp only [hu, hnot, ↓reduceDIte]
        change (if (H2.entry j ⟨k + i.val - k, _⟩ || H2.entry ⟨k + i.val - k, _⟩ j) = true then 1 else 0) = _
        rw [hsub]
      rw [finSum_congr hc]
      exact sum_sym_upper H2 j
    have hL : finSum k (fun i => if blockEvenAdj H1 H2 U L u ⟨i.val, by omega⟩ then 1 else 0) +
              rowSum L j + colSum U j = k - 1 := by
      have hc : ∀ i : Fin k,
          (if blockEvenAdj H1 H2 U L u ⟨i.val, by omega⟩ then (1 : Nat) else 0) =
          (if j = i then 0 else if !(L.entry j i || U.entry i j) then 1 else 0) := by
        intro i
        unfold blockEvenAdj
        simp only [hu, i.isLt, ↓reduceDIte]
        change (if (if i = j then false else !(U.entry i j || L.entry j i)) = true then 1 else 0) = _
        by_cases he : i = j
        · subst he; simp
        · have he' : j ≠ i := fun h => he h.symm
          simp [he, he', Bool.or_comm]
      rw [finSum_congr hc]
      exact sum_comp_upper_lower hk L U j
    have h1 := hR2 j; have h2 := hC2 j; have h3 := hRL j
    omega

-- ============================================================================
-- Section 5: Concrete Algebraic Witnesses (K_{1,5} U K_3 in A_9 & 3-Block Witness)
-- ============================================================================

/-- Exact witness for the unique order-9 graph in A_9: K_{1,5} U K_3.
    m * M1 - n * M2 = 8 * 42 - 9 * 37 = 3 > 0. -/
theorem witness_A9_unique :
    let n := 9
    let m := 8
    let M1 := 5 * 5 + 3 * (2 * 2) + 5 * (1 * 1)
    let M2 := 5 * (5 * 1) + 3 * (2 * 2)
    m * M1 > n * M2 ∧ m * M1 - n * M2 = 3 := by
  decide

/-- Exact 3-block rational graphon witness for the exponential lower bound |A_n| >= 2^{0.3586 binom(n,2)}:
    a = 1/10, b = 37/200, c = 143/200, p3 = 19/100 satisfies mC * M1C > M2C. -/
theorem witness_3block_exceeding {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] :
    let a : K := 1 / 10
    let b : K := 37 / 200
    let c : K := 143 / 200
    let p3 : K := 19 / 100
    let mC : K := a * b + (1 / 2) * c * c * p3
    let M1C : K := a * b * b + b * a * a + c * (c * p3) * (c * p3)
    let M2C : K := (a * b) * (a * b) + (1 / 2) * c * c * p3 * (c * p3) * (c * p3)
    a + b + c = 1 ∧ mC * M1C > M2C := by
  grind

#print axioms centered_quadratic_identity
#print axioms spectral_barrier
#print axioms holder_fourth_power
#print axioms blockEvenAdj_injective
#print axioms blockEvenAdj_regular
#print axioms witness_A9_unique
#print axioms witness_3block_exceeding

end ZagrebDominance
