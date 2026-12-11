import Target

open scoped Matrix

private noncomputable def scale : ℝ := Real.log (20 / 19)

private theorem scale_pos : 0 < scale := Real.log_pos (by norm_num)

private noncomputable def bits : Fin 5 → Fin 5 → ℝ :=
  ![![0, 0, 0, 0, 0], ![1, 1, 0, 0, 1], ![0, 0, 1, 0, 1],
    ![0, 1, 0, 1, 1], ![0, 0, 1, 1, 1]]

private noncomputable def embedding (i : Fin 5) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 (Real.sqrt scale • bits i)

private theorem embedding_dist (i j : Fin 5) :
    dist (embedding i) (embedding j) = Real.sqrt (dfive i j) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  change (∑ k : Fin 5, dist (Real.sqrt scale * bits i k) (Real.sqrt scale * bits j k) ^ 2) =
    scale * hamH i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bits, hamH, Fin.sum_univ_succ, Real.dist_eq, sq_abs, Real.sq_sqrt scale_pos.le] <;>
    ring_nf

private def powers : Matrix (Fin 5) (Fin 5) ℕ :=
  !![0, 3, 2, 3, 3; 3, 0, 3, 2, 4; 2, 3, 0, 3, 1; 3, 2, 3, 0, 2; 3, 4, 1, 2, 0]

private noncomputable def kernel : Matrix (Fin 5) (Fin 5) ℝ := fun i j => (19 / 20 : ℝ) ^ powers i j

private theorem Zfive_eq : Zfive = kernel := by
  have hcast (i j : Fin 5) : hamH i j = (powers i j : ℝ) := by
    fin_cases i <;> fin_cases j <;> norm_num [hamH, powers]
  have hExp : Real.exp (-scale) = (19 / 20 : ℝ) := by
    rw [scale, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  ext i j
  change Real.exp (-(scale * hamH i j)) = (19 / 20 : ℝ) ^ powers i j
  rw [hcast, ← neg_mul, mul_comm (-scale), Real.exp_nat_mul, hExp]

private noncomputable def lower : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0;
    6859/8000, 1, 0, 0, 0;
    361/400, 137180/434721, 1, 0, 0;
    6859/8000, 274721/434721, 68590/354721, 1, 0;
    6859/8000, 130321/434721, 19/20, 128054281/222896800, 1]

private noncomputable def pivots : Fin 5 → ℝ :=
  ![1, 16954119/64000000, 4611373/28981400, 10866219/70944200, 1674313857801/35663488000000]

private theorem kernel_posDef : kernel.PosDef := by
  have hfactor : kernel = lower * Matrix.diagonal pivots * lowerᴴ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
    fin_cases i <;> fin_cases j <;> norm_num [kernel, powers, lower, pivots, Fin.sum_univ_succ]
  have htri : lower.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    fin_cases i <;> fin_cases j
    all_goals norm_num at hij
    all_goals norm_num [lower]
  have hunit : IsUnit lower := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular lower htri]
    norm_num [lower, Fin.prod_univ_succ]
  have hdiag : (Matrix.diagonal pivots).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> norm_num [pivots]
  rw [hfactor]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hunit).mpr hdiag

private def kept : Finset (Fin 5) := {0, 1, 4}

private noncomputable def firstWeights : Fin 5 → ℝ :=
  ![188194292000 / 558104619267, 254397360000 / 558104619267,
    -101751788000 / 558104619267, -21051416000 / 558104619267, 305206400000 / 558104619267]

private noncomputable def lastWeights : Fin 5 → ℝ :=
  ![3192200 / 11018319, 4564000 / 11018319, 0, 0, 4564000 / 11018319]

private theorem solveOn_eq (A : Finset (Fin 5)) (w : Fin 5 → ℝ)
    (hoff : ∀ i, i ∉ A → w i = 0)
    (hsolve : ∀ i ∈ A, ∑ j ∈ A, kernel i j * w j = 1) :
    solveOn kernel A = w := by
  classical
  let sub := kernel.submatrix (fun j : A => (j : Fin 5)) fun j : A => (j : Fin 5)
  have hdet : IsUnit sub.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (kernel_posDef.submatrix Subtype.val_injective).isUnit
  have hmatrix : sub.mulVec (fun j : A => w j) = fun _ => 1 := by
    funext ⟨i, hi⟩
    change (∑ j : A, kernel i j * w j) = 1
    rw [Finset.sum_coe_sort A (fun j => kernel i j * w j)]
    exact hsolve i hi
  have hinv : sub⁻¹.mulVec (fun _ => 1) = fun j : A => w j := by
    rw [← hmatrix, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  funext i
  unfold solveOn
  split
  · rename_i hi
    exact congrFun hinv ⟨i, hi⟩
  · rename_i hi
    exact (hoff i hi).symm

private theorem first_solve : solveOn kernel Finset.univ = firstWeights := by
  refine solveOn_eq _ _ (by simp) ?_
  intro i _
  fin_cases i <;> norm_num [kernel, powers, firstWeights, Fin.sum_univ_succ]

private theorem last_solve : solveOn kernel kept = lastWeights := by
  refine solveOn_eq _ _ ?_ ?_
  · intro i hi
    fin_cases i <;> simp_all [kept, lastWeights]
  · intro i hi
    simp only [kept, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> norm_num [kept, kernel, powers, lastWeights]

private noncomputable def p : Fin 5 → ℝ := ![15961 / 61601, 22820 / 61601, 0, 0, 22820 / 61601]

private noncomputable def competitor : Fin 5 → ℝ :=
  ![15945039 / 61601000, 22797180 / 61601000, 0, 61601 / 61601000, 22797180 / 61601000]

private theorem deletion_eq : deletion kernel = ([Finset.univ, kept], p) := by
  classical
  have hfirst : ¬ ∀ i, 0 ≤ firstWeights i := by
    intro h
    have := h 2
    norm_num [firstWeights] at this
  have hkept : Finset.univ.filter (fun i => 0 < firstWeights i) = kept := by
    ext i
    fin_cases i <;> norm_num [firstWeights, kept]
  have hlast : ∀ i, 0 ≤ lastWeights i := by
    intro i
    fin_cases i <;> norm_num [lastWeights]
  change peel (solveOn kernel) (5 + 1) Finset.univ = _
  rw [peel, first_solve, ite_eq_right hfirst, hkept, peel, last_solve, ite_eq_left hlast]
  apply congrArg (Prod.mk [Finset.univ, kept])
  funext i
  fin_cases i <;> norm_num [p, lastWeights, Fin.sum_univ_succ]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨⟨5, embedding, embedding_dist⟩, ?_, ?_, ?_⟩
  · intro A _
    rw [Zfive_eq]
    exact kernel_posDef.submatrix Subtype.val_injective
  · simpa only [Zfive_eq, p, kept] using deletion_eq
  · change p ∈ simplex 5 ∧ competitor ∈ simplex 5 ∧
      competitor = (999 / 1000 : ℝ) • p + (1 / 1000 : ℝ) • Pi.single 3 1 ∧ _
    have hgap : energy Zfive p - energy Zfive competitor =
        1707687919 / 246404000000000 := by
      rw [Zfive_eq]
      norm_num [energy, kernel, powers, p, competitor, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have hpositive : 0 < energy Zfive p - energy Zfive competitor := by
      rw [hgap]
      norm_num
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, hgap, hpositive⟩
    · intro i
      fin_cases i <;> norm_num [p]
    · norm_num [p, Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> norm_num [competitor]
    · norm_num [competitor, Fin.sum_univ_succ]
    · funext i
      fin_cases i <;> norm_num [competitor, p, Pi.single_apply]
