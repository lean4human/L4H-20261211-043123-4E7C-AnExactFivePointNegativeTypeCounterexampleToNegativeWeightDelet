import Mathlib

open Classical

/-- Diversity energy $E(p)=p^TZp$ (note.tex, Section 1). -/
noncomputable def energy {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : ℝ :=
  dotProduct p (Z.mulVec p)

/-- The probability simplex $\Delta_X$ (note.tex, Section 1). -/
def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Solve $Z_A w_A = \mathbf 1_A$ and extend by zero (note.tex, Section 1). -/
noncomputable def solveOn {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (A : Finset (Fin n)) :
    Fin n → ℝ :=
  fun i =>
    if h : i ∈ A then
      ((Z.submatrix (fun k : A => (k : Fin n)) (fun k : A => (k : Fin n)))⁻¹.mulVec
        (fun _ => (1 : ℝ))) ⟨i, h⟩
    else 0

/-- Generic deletion (peeling) run with a given solver: returns the list of active
sets at which a solve was made and the normalized output `w / ∑ w` at the first
nonnegative solve; otherwise replace `A` by `{i | w i > 0}` (note.tex, Section 1).
`fuel` bounds the number of solves. -/
noncomputable def peel {n : ℕ} (solve : Finset (Fin n) → Fin n → ℝ) :
    ℕ → Finset (Fin n) → List (Finset (Fin n)) × (Fin n → ℝ)
  | 0, A => ([A], fun i => solve A i / ∑ j, solve A j)
  | k + 1, A =>
    if ∀ i, 0 ≤ solve A i then ([A], fun i => solve A i / ∑ j, solve A j)
    else
      let r := peel solve k (Finset.univ.filter fun i => 0 < solve A i)
      (A :: r.1, r.2)

/-- The deletion procedure for the similarity matrix `Z` (starting from `A = X`).
`n+1` solves always suffice, since each nonterminal step strictly shrinks `A`. -/
noncomputable def deletion {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    List (Finset (Fin n)) × (Fin n → ℝ) :=
  peel (solveOn Z) (n + 1) Finset.univ

/-- Hamming distance matrix `H` of the five binary points, eq. (eq:H). -/
def hamH : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 3, 2, 3, 3;
     3, 0, 3, 2, 4;
     2, 3, 0, 3, 1;
     3, 2, 3, 0, 2;
     3, 4, 1, 2, 0]

/-- The metric `d(i,j) = c H_{ij}` with `c = log(20/19)`. -/
noncomputable def dfive : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => Real.log (20 / 19) * hamH i j

/-- `Z_{ij} = e^{-d(i,j)}` (so `Z_{ij} = (19/20)^{H_{ij}}`). -/
noncomputable def Zfive : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => Real.exp (-dfive i j)

/-- Theorem `thm:counterexample`. -/
def wishpool_target_prop : Prop :=
  -- negative type (Bouafia's definition): an embedding with ‖φ i - φ j‖ = √d(i,j)
  (∃ m : ℕ, ∃ φ : Fin 5 → EuclideanSpace ℝ (Fin m),
      ∀ i j, dist (φ i) (φ j) = Real.sqrt (dfive i j)) ∧
  -- all nonempty principal submatrices of Z are positive definite
  (∀ A : Finset (Fin 5), A.Nonempty →
      (Zfive.submatrix (fun k : A => (k : Fin 5)) (fun k : A => (k : Fin 5))).PosDef) ∧
  -- deletion stops after two solves (active sets X, then {0,1,4}) with the displayed p
  deletion Zfive =
    ([Finset.univ, {0, 1, 4}],
      ![15961 / 61601, 22820 / 61601, 0, 0, 22820 / 61601]) ∧
  -- the competitor p' and the exact energy gap
  (let p : Fin 5 → ℝ := ![15961 / 61601, 22820 / 61601, 0, 0, 22820 / 61601]
   let p' : Fin 5 → ℝ :=
     ![15945039 / 61601000, 22797180 / 61601000, 0, 61601 / 61601000, 22797180 / 61601000]
   p ∈ simplex 5 ∧ p' ∈ simplex 5 ∧
   p' = (999 / 1000 : ℝ) • p + (1 / 1000 : ℝ) • Pi.single 3 1 ∧
   energy Zfive p - energy Zfive p' = 1707687919 / 246404000000000 ∧
   0 < energy Zfive p - energy Zfive p')
