import Target

private noncomputable def pauliMat (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TeleportationChannelClassification.pauli i

private noncomputable def rotOfUnitary (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (Matrix.trace (U.conjTranspose * pauliMat i * U * pauliMat j)).re / 2

private noncomputable def quatMat (w x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(w : ℂ) - Complex.I * (z : ℂ), -(y : ℂ) - Complex.I * (x : ℂ);
     (y : ℂ) - Complex.I * (x : ℂ),  (w : ℂ) + Complex.I * (z : ℂ)]

private noncomputable def quatRot (w x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2, 2 * x * y - 2 * w * z, 2 * x * z + 2 * w * y;
     2 * x * y + 2 * w * z, w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2, 2 * y * z - 2 * w * x;
     2 * x * z - 2 * w * y, 2 * y * z + 2 * w * x, w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2]

private lemma quatMat_mem_unitary (w x y z : ℝ) (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    quatMat w x y z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, Matrix.mul_apply, Fin.sum_univ_two]
  · apply Complex.ext <;> simp <;> nlinarith
  · apply Complex.ext <;> simp <;> ring
  · apply Complex.ext <;> simp <;> ring
  · apply Complex.ext <;> simp <;> nlinarith

private lemma rotOfUnitary_quatMat (w x y z : ℝ) :
    rotOfUnitary (quatMat w x y z) = quatRot w x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotOfUnitary, quatMat, quatRot, pauliMat, TeleportationChannelClassification.pauli,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    ring

private lemma quatRot_transpose_mul (w x y z : ℝ) (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (quatRot w x y z).transpose * quatRot w x y z = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatRot, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [sq_nonneg w, sq_nonneg x, sq_nonneg y, sq_nonneg z]

private lemma quatRot_det (w x y z : ℝ) (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (quatRot w x y z).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [quatRot]
  have hcube : (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ^ 3 = 1 := by rw [h]; norm_num
  linear_combination hcube

private lemma exists_quat_of_unitary (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (w x y z : ℝ), w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 ∧
      rotOfUnitary U = quatRot w x y z := by
  have hUU : U.conjTranspose * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hdet_norm : ‖U.det‖ = 1 := by
    have h1 : (U.conjTranspose * U).det = 1 := by rw [hUU, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_conjTranspose] at h1
    have h2 : Complex.normSq U.det = 1 := by
      have h3 : star U.det * U.det = ((Complex.normSq U.det : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      rw [h3] at h1
      exact_mod_cast h1
    rw [Complex.norm_def, h2, Real.sqrt_one]
  let θ : ℝ := Complex.arg U.det / 2
  let c : ℂ := Complex.exp (Complex.I * (-θ : ℂ))
  have hc_norm : star c * c = 1 := by
    simp only [c, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_add]
    have : -Complex.I * -(θ : ℂ) + Complex.I * -(θ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hc_norm' : c * star c = 1 := by rw [mul_comm]; exact hc_norm
  have hc_sq : c ^ 2 * U.det = 1 := by
    have hpol : U.det = Complex.exp ((Complex.arg U.det : ℂ) * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I U.det
      rw [hdet_norm, Complex.ofReal_one, one_mul] at this
      exact this.symm
    rw [hpol]
    simp only [c, sq, ← Complex.exp_add]
    have harg : Complex.I * -(θ : ℂ) + Complex.I * -(θ : ℂ) + (Complex.arg U.det : ℂ) * Complex.I = 0 := by
      simp only [θ, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    rw [harg, Complex.exp_zero]
  let V : Matrix (Fin 2) (Fin 2) ℂ := c • U
  have hVV : V.conjTranspose * V = 1 := by
    simp only [V, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hc_norm', one_smul, hUU]
  have hVdet : V.det = 1 := by
    simp only [V, Matrix.det_smul, Fintype.card_fin, hc_sq]
  have hV_rot : rotOfUnitary U = rotOfUnitary V := by
    ext i j
    simp only [rotOfUnitary, V, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hc_norm', one_smul]
  have h00 : star (V 0 0) * V 0 0 + star (V 1 0) * V 1 0 = 1 := by
    have := congr_fun (congr_fun hVV 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using this
  have h01 : star (V 0 0) * V 0 1 + star (V 1 0) * V 1 1 = 0 := by
    have := congr_fun (congr_fun hVV 0) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using this
  have hdetV : V 0 0 * V 1 1 - V 0 1 * V 1 0 = 1 := by
    rw [Matrix.det_fin_two] at hVdet
    exact hVdet
  have hV11 : V 1 1 = star (V 0 0) := by
    have h1 : V 1 1 * (star (V 0 0) * V 0 0 + star (V 1 0) * V 1 0) = V 1 1 := by rw [h00, mul_one]
    have h2 : star (V 0 0) * (V 0 0 * V 1 1 - V 0 1 * V 1 0) = star (V 0 0) := by rw [hdetV, mul_one]
    have h3 : V 1 0 * (star (V 0 0) * V 0 1 + star (V 1 0) * V 1 1) = 0 := by rw [h01, mul_zero]
    linear_combination -h1 + h2 + h3
  have hV01 : V 0 1 = -star (V 1 0) := by
    have h1 : V 0 1 * (star (V 0 0) * V 0 0 + star (V 1 0) * V 1 0) = V 0 1 := by rw [h00, mul_one]
    have h2 : star (V 1 0) * (V 0 0 * V 1 1 - V 0 1 * V 1 0) = star (V 1 0) := by rw [hdetV, mul_one]
    have h3 : V 0 0 * (star (V 0 0) * V 0 1 + star (V 1 0) * V 1 1) = 0 := by rw [h01, mul_zero]
    linear_combination -h1 - h2 + h3
  let w : ℝ := (V 0 0).re
  let z : ℝ := -(V 0 0).im
  let y : ℝ := (V 1 0).re
  let x : ℝ := -(V 1 0).im
  have hVeq : V = quatMat w x y z := by
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp only
    · apply Complex.ext <;> simp [quatMat, w, z]
    · change V 0 1 = quatMat w x y z 0 1; rw [hV01]; apply Complex.ext <;> simp [quatMat, x, y]
    · apply Complex.ext <;> simp [quatMat, x, y]
    · change V 1 1 = quatMat w x y z 1 1; rw [hV11]; apply Complex.ext <;> simp [quatMat, w, z]
  have hnorm : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have hre := congrArg Complex.re h00
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.one_re] at hre
    dsimp only [w, x, y, z]
    nlinarith
  refine ⟨w, x, y, z, hnorm, ?_⟩
  rw [hV_rot, hVeq, rotOfUnitary_quatMat]

private lemma rotOfUnitary_mem_SO3 (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (rotOfUnitary U).transpose * rotOfUnitary U = 1 ∧ (rotOfUnitary U).det = 1 := by
  obtain ⟨w, x, y, z, hnorm, hrot⟩ := exists_quat_of_unitary U hU
  rw [hrot]
  exact ⟨quatRot_transpose_mul w x y z hnorm, quatRot_det w x y z hnorm⟩

private lemma pauli_expand_herm_traceless (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hherm : A.conjTranspose = A) (htr0 : Matrix.trace A = 0) :
    A = Finset.univ.sum fun p : Fin 3 =>
      (((Matrix.trace (A * pauliMat p)).re / 2 : ℝ) : ℂ) • pauliMat p := by
  have htrA : A 0 0 + A 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr0
  have h00_im : (A 0 0).im = 0 := by
    have := congrArg Complex.im (congr_fun (congr_fun hherm 0) 0)
    simp [Matrix.conjTranspose_apply] at this
    linarith
  have h10 : A 1 0 = star (A 0 1) := by
    have := congr_fun (congr_fun hherm 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliMat, TeleportationChannelClassification.pauli, Matrix.trace,
      Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  · apply Complex.ext
    · have hre := congrArg Complex.re htrA; simp at hre ⊢; linarith
    · simp [h00_im]
  · apply Complex.ext
    · have hre := congrArg Complex.re h10; simp at hre ⊢; linarith
    · have him := congrArg Complex.im h10; simp at him ⊢; linarith
  · apply Complex.ext
    · have hre := congrArg Complex.re h10; simp at hre ⊢; linarith
    · have him := congrArg Complex.im h10; simp at him ⊢; linarith
  · apply Complex.ext
    · have hre := congrArg Complex.re htrA; simp at hre ⊢; linarith
    · have him := congrArg Complex.im htrA; simp at him ⊢; linarith

private lemma conj_pauli_expand (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 3) :
    U.conjTranspose * pauliMat i * U =
      Finset.univ.sum fun p : Fin 3 => (rotOfUnitary U i p : ℂ) • pauliMat p := by
  have htr0 : Matrix.trace (U.conjTranspose * pauliMat i * U) = 0 := by
    have hUU : U * U.conjTranspose = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one]
    fin_cases i <;>
      simp [pauliMat, TeleportationChannelClassification.pauli, Matrix.trace, Matrix.diag,
        Fin.sum_univ_two]
  have hherm : (U.conjTranspose * pauliMat i * U).conjTranspose =
      U.conjTranspose * pauliMat i * U := by
    have hp : (pauliMat i).conjTranspose = pauliMat i := by
      fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [pauliMat, TeleportationChannelClassification.pauli, Matrix.conjTranspose_apply]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hp,
      Matrix.mul_assoc]
  exact pauli_expand_herm_traceless _ hherm htr0

private lemma rotOfUnitary_mul (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (_hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    rotOfUnitary (U * V) = rotOfUnitary U * rotOfUnitary V := by
  ext i j
  dsimp only [rotOfUnitary]
  have h1 : (U * V).conjTranspose * pauliMat i * (U * V) =
      V.conjTranspose * (U.conjTranspose * pauliMat i * U) * V := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [h1, conj_pauli_expand U hU i]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Matrix.mul_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only [rotOfUnitary]
  ring

private lemma exists_unitary_of_SO3_trace_pos (O : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : O.transpose * O = 1) (hdet : O.det = 1)
    (h0 : 0 < 1 + O 0 0 + O 1 1 + O 2 2) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ rotOfUnitary U = O := by
  have hO_mul_t : O * O.transpose = 1 := mul_eq_one_comm.mp hO
  have hadj : O.adjugate = O.transpose := by
    calc O.adjugate = O.adjugate * 1 := (Matrix.mul_one _).symm
      _ = O.adjugate * (O * O.transpose) := by rw [hO_mul_t]
      _ = (O.adjugate * O) * O.transpose := (Matrix.mul_assoc _ _ _).symm
      _ = (O.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * O.transpose := by rw [Matrix.adjugate_mul]
      _ = O.transpose := by rw [hdet, one_smul, Matrix.one_mul]
  have hc00 : O 0 0 ^ 2 + O 1 0 ^ 2 + O 2 0 ^ 2 = 1 := by
    have := congr_fun (congr_fun hO 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using this
  have hc11 : O 0 1 ^ 2 + O 1 1 ^ 2 + O 2 1 ^ 2 = 1 := by
    have := congr_fun (congr_fun hO 1) 1; simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using this
  have hc22 : O 0 2 ^ 2 + O 1 2 ^ 2 + O 2 2 ^ 2 = 1 := by
    have := congr_fun (congr_fun hO 2) 2; simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using this
  have hc01 : O 0 0 * O 0 1 + O 1 0 * O 1 1 + O 2 0 * O 2 1 = 0 := by
    have := congr_fun (congr_fun hO 0) 1; simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have hc02 : O 0 0 * O 0 2 + O 1 0 * O 1 2 + O 2 0 * O 2 2 = 0 := by
    have := congr_fun (congr_fun hO 0) 2; simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have hc12 : O 0 1 * O 0 2 + O 1 1 * O 1 2 + O 2 1 * O 2 2 = 0 := by
    have := congr_fun (congr_fun hO 1) 2; simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have hr00 : O 0 0 ^ 2 + O 0 1 ^ 2 + O 0 2 ^ 2 = 1 := by
    have := congr_fun (congr_fun hO_mul_t 0) 0; simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using this
  have hr11 : O 1 0 ^ 2 + O 1 1 ^ 2 + O 1 2 ^ 2 = 1 := by
    have := congr_fun (congr_fun hO_mul_t 1) 1; simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using this
  have hr01 : O 0 0 * O 1 0 + O 0 1 * O 1 1 + O 0 2 * O 1 2 = 0 := by
    have := congr_fun (congr_fun hO_mul_t 0) 1; simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have hr02 : O 0 0 * O 2 0 + O 0 1 * O 2 1 + O 0 2 * O 2 2 = 0 := by
    have := congr_fun (congr_fun hO_mul_t 0) 2; simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have hr12 : O 1 0 * O 2 0 + O 1 1 * O 2 1 + O 1 2 * O 2 2 = 0 := by
    have := congr_fun (congr_fun hO_mul_t 1) 2; simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have ha00 : O 1 1 * O 2 2 - O 1 2 * O 2 1 = O 0 0 := by
    have := congr_fun (congr_fun hadj 0) 0; simpa [Matrix.adjugate_fin_three] using this
  have ha01 : O 1 2 * O 2 0 - O 1 0 * O 2 2 = O 0 1 := by
    have := congr_fun (congr_fun hadj 1) 0; simp [Matrix.adjugate_fin_three] at this; linarith
  have ha02 : O 1 0 * O 2 1 - O 1 1 * O 2 0 = O 0 2 := by
    have := congr_fun (congr_fun hadj 2) 0; simpa [Matrix.adjugate_fin_three] using this
  have ha10 : O 0 2 * O 2 1 - O 0 1 * O 2 2 = O 1 0 := by
    have := congr_fun (congr_fun hadj 0) 1; simp [Matrix.adjugate_fin_three] at this; linarith
  have ha11 : O 0 0 * O 2 2 - O 0 2 * O 2 0 = O 1 1 := by
    have := congr_fun (congr_fun hadj 1) 1; simpa [Matrix.adjugate_fin_three] using this
  have ha12 : O 0 1 * O 2 0 - O 0 0 * O 2 1 = O 1 2 := by
    have := congr_fun (congr_fun hadj 2) 1; simp [Matrix.adjugate_fin_three] at this; linarith
  have ha20 : O 0 1 * O 1 2 - O 0 2 * O 1 1 = O 2 0 := by
    have := congr_fun (congr_fun hadj 0) 2; simpa [Matrix.adjugate_fin_three] using this
  have ha21 : O 0 2 * O 1 0 - O 0 0 * O 1 2 = O 2 1 := by
    have := congr_fun (congr_fun hadj 1) 2; simp [Matrix.adjugate_fin_three] at this; linarith
  have ha22 : O 0 0 * O 1 1 - O 0 1 * O 1 0 = O 2 2 := by
    have := congr_fun (congr_fun hadj 2) 2; simpa [Matrix.adjugate_fin_three] using this
  have id1 : (O 2 1 - O 1 2) ^ 2 = (1 + O 0 0 + O 1 1 + O 2 2) * (1 + O 0 0 - O 1 1 - O 2 2) := by
    linear_combination -hr00 + 2 * ha00 + hc11 + hc22
  have id2 : (O 0 2 - O 2 0) ^ 2 = (1 + O 0 0 + O 1 1 + O 2 2) * (1 - O 0 0 + O 1 1 - O 2 2) := by
    linear_combination hc00 - hr11 + 2 * ha11 + hc22
  have id3 : (O 1 0 - O 0 1) ^ 2 = (1 + O 0 0 + O 1 1 + O 2 2) * (1 - O 0 0 - O 1 1 + O 2 2) := by
    linear_combination hr00 + hr11 - hc22 + 2 * ha22
  have id4 : (O 2 1 - O 1 2) * (O 0 2 - O 2 0) = (1 + O 0 0 + O 1 1 + O 2 2) * (O 0 1 + O 1 0) := by
    linear_combination -hc01 - hr01 + ha10 + ha01
  have id5 : (O 2 1 - O 1 2) * (O 1 0 - O 0 1) = (1 + O 0 0 + O 1 1 + O 2 2) * (O 0 2 + O 2 0) := by
    linear_combination -hc02 - hr02 + ha20 + ha02
  have id6 : (O 0 2 - O 2 0) * (O 1 0 - O 0 1) = (1 + O 0 0 + O 1 1 + O 2 2) * (O 1 2 + O 2 1) := by
    linear_combination -hc12 - hr12 + ha21 + ha12
  let d0 : ℝ := 1 + O 0 0 + O 1 1 + O 2 2
  let w : ℝ := Real.sqrt d0 / 2
  have hw_pos : 0 < w := div_pos (Real.sqrt_pos.mpr h0) two_pos
  have hw_ne : w ≠ 0 := ne_of_gt hw_pos
  have hw_sq : 4 * w ^ 2 = d0 := by
    dsimp only [w]; rw [div_pow, Real.sq_sqrt (le_of_lt h0)]; ring
  let x : ℝ := (O 2 1 - O 1 2) / (4 * w)
  let y : ℝ := (O 0 2 - O 2 0) / (4 * w)
  let z : ℝ := (O 1 0 - O 0 1) / (4 * w)
  have hx_sq : 4 * x ^ 2 = 1 + O 0 0 - O 1 1 - O 2 2 := by
    dsimp only [x]; field_simp [hw_ne]; linear_combination id1 - (1 + O 0 0 - O 1 1 - O 2 2) * hw_sq
  have hy_sq : 4 * y ^ 2 = 1 - O 0 0 + O 1 1 - O 2 2 := by
    dsimp only [y]; field_simp [hw_ne]; linear_combination id2 - (1 - O 0 0 + O 1 1 - O 2 2) * hw_sq
  have hz_sq : 4 * z ^ 2 = 1 - O 0 0 - O 1 1 + O 2 2 := by
    dsimp only [z]; field_simp [hw_ne]; linear_combination id3 - (1 - O 0 0 - O 1 1 + O 2 2) * hw_sq
  have hxy : 4 * x * y = O 0 1 + O 1 0 := by
    dsimp only [x, y]; field_simp [hw_ne]; linear_combination id4 - (O 0 1 + O 1 0) * hw_sq
  have hxz : 4 * x * z = O 0 2 + O 2 0 := by
    dsimp only [x, z]; field_simp [hw_ne]; linear_combination id5 - (O 0 2 + O 2 0) * hw_sq
  have hyz : 4 * y * z = O 1 2 + O 2 1 := by
    dsimp only [y, z]; field_simp [hw_ne]; linear_combination id6 - (O 1 2 + O 2 1) * hw_sq
  have hwx : 4 * w * x = O 2 1 - O 1 2 := by dsimp only [x]; field_simp [hw_ne]
  have hwy : 4 * w * y = O 0 2 - O 2 0 := by dsimp only [y]; field_simp [hw_ne]
  have hwz : 4 * w * z = O 1 0 - O 0 1 := by dsimp only [z]; field_simp [hw_ne]
  have hnorm : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 := by linarith [hw_sq, hx_sq, hy_sq, hz_sq]
  refine ⟨quatMat w x y z, quatMat_mem_unitary w x y z hnorm, ?_⟩
  rw [rotOfUnitary_quatMat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatRot] <;>
    linarith [hw_sq, hx_sq, hy_sq, hz_sq, hxy, hxz, hyz, hwx, hwy, hwz]

private lemma exists_unitary_of_SO3 (O : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : O.transpose * O = 1) (hdet : O.det = 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ rotOfUnitary U = O := by
  by_cases h0 : 0 < 1 + O 0 0 + O 1 1 + O 2 2
  · exact exists_unitary_of_SO3_trace_pos O hO hdet h0
  · let helper : ∀ (P : Matrix (Fin 2) (Fin 2) ℂ),
        P ∈ Matrix.unitaryGroup (Fin 2) ℂ →
        (rotOfUnitary P) * (rotOfUnitary P) = 1 →
        0 < 1 + (rotOfUnitary P * O) 0 0 + (rotOfUnitary P * O) 1 1 + (rotOfUnitary P * O) 2 2 →
        ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ rotOfUnitary U = O := by
      intro P hP hP2 htr
      have hPSO := rotOfUnitary_mem_SO3 P hP
      have hPO_orth : (rotOfUnitary P * O).transpose * (rotOfUnitary P * O) = 1 := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rotOfUnitary P).transpose,
          hPSO.1, Matrix.one_mul, hO]
      have hPO_det : (rotOfUnitary P * O).det = 1 := by
        rw [Matrix.det_mul, hPSO.2, hdet, mul_one]
      obtain ⟨U', hU', hU'rot⟩ := exists_unitary_of_SO3_trace_pos _ hPO_orth hPO_det htr
      refine ⟨P * U', ?_, ?_⟩
      · exact Submonoid.mul_mem _ hP hU'
      · rw [rotOfUnitary_mul P U' hP hU', hU'rot, ← Matrix.mul_assoc, hP2, Matrix.one_mul]
    by_cases h1 : 0 < 1 + O 0 0 - O 1 1 - O 2 2
    · refine helper (quatMat 0 1 0 0) (quatMat_mem_unitary 0 1 0 0 (by norm_num)) ?_ ?_
      · rw [rotOfUnitary_quatMat]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [quatRot, Matrix.mul_apply, Fin.sum_univ_three]
      · simp only [Matrix.mul_apply, Fin.sum_univ_three, rotOfUnitary_quatMat]
        simp [quatRot]
        linarith
    · by_cases h2 : 0 < 1 - O 0 0 + O 1 1 - O 2 2
      · refine helper (quatMat 0 0 1 0) (quatMat_mem_unitary 0 0 1 0 (by norm_num)) ?_ ?_
        · rw [rotOfUnitary_quatMat]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [quatRot, Matrix.mul_apply, Fin.sum_univ_three]
        · simp only [Matrix.mul_apply, Fin.sum_univ_three, rotOfUnitary_quatMat]
          simp [quatRot]
          linarith
      · have h3 : 0 < 1 - O 0 0 - O 1 1 + O 2 2 := by linarith
        refine helper (quatMat 0 0 0 1) (quatMat_mem_unitary 0 0 0 1 (by norm_num)) ?_ ?_
        · rw [rotOfUnitary_quatMat]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [quatRot, Matrix.mul_apply, Fin.sum_univ_three]
        · simp only [Matrix.mul_apply, Fin.sum_univ_three, rotOfUnitary_quatMat]
          simp [quatRot]
          linarith

private lemma corr_local_unitary (ρ : TeleportationChannelClassification.TwoQubitMatrix)
    (U V : TeleportationChannelClassification.QubitMatrix)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.of (TeleportationChannelClassification.corr
        ((Matrix.kroneckerMap (· * ·) U V) * ρ * (Matrix.kroneckerMap (· * ·) U V).conjTranspose)) =
      rotOfUnitary U *
        Matrix.of (TeleportationChannelClassification.corr ρ) *
        (rotOfUnitary V).transpose := by
  ext i j
  have hcyc :
      Matrix.trace (Matrix.kroneckerMap (· * ·) U V * ρ *
          (Matrix.kroneckerMap (· * ·) U V).conjTranspose *
          Matrix.kroneckerMap (· * ·) (pauliMat i) (pauliMat j)) =
      Matrix.trace (ρ * Matrix.kroneckerMap (· * ·)
          (U.conjTranspose * pauliMat i * U) (V.conjTranspose * pauliMat j * V)) := by
    let K := Matrix.kroneckerMap (· * ·) U V
    let P := Matrix.kroneckerMap (· * ·) (pauliMat i) (pauliMat j)
    have hKPK : K.conjTranspose * P * K =
        Matrix.kroneckerMap (· * ·) (U.conjTranspose * pauliMat i * U)
          (V.conjTranspose * pauliMat j * V) := by
      simp only [K, P, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    calc Matrix.trace (K * ρ * K.conjTranspose * P)
        = Matrix.trace ((K * ρ) * (K.conjTranspose * P)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((K.conjTranspose * P) * (K * ρ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((K.conjTranspose * P * K) * ρ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (ρ * (K.conjTranspose * P * K)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (ρ * Matrix.kroneckerMap (· * ·)
            (U.conjTranspose * pauliMat i * U) (V.conjTranspose * pauliMat j * V)) := by rw [hKPK]
  change (Matrix.trace (Matrix.kroneckerMap (· * ·) U V * ρ *
      (Matrix.kroneckerMap (· * ·) U V).conjTranspose *
      Matrix.kroneckerMap (· * ·) (pauliMat i) (pauliMat j))).re =
    (rotOfUnitary U * Matrix.of (TeleportationChannelClassification.corr ρ) *
      (rotOfUnitary V).transpose) i j
  rw [hcyc, conj_pauli_expand U hU i, conj_pauli_expand V hV j]
  have hexp :
      Matrix.kroneckerMap (· * ·)
        (Finset.univ.sum fun p : Fin 3 => (rotOfUnitary U i p : ℂ) • pauliMat p)
        (Finset.univ.sum fun q : Fin 3 => (rotOfUnitary V j q : ℂ) • pauliMat q) =
      Finset.univ.sum fun p : Fin 3 => Finset.univ.sum fun q : Fin 3 =>
        ((rotOfUnitary U i p * rotOfUnitary V j q : ℝ) : ℂ) •
          Matrix.kroneckerMap (· * ·) (pauliMat p) (pauliMat q) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, Complex.ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [hexp, Matrix.mul_sum]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    TeleportationChannelClassification.corr, pauliMat, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

private lemma corr_single_kraus (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (M : TeleportationChannelClassification.QubitMatrix) (i j : Fin 3) :
    let L : TeleportationChannelClassification.TwoQubitMatrix :=
      Matrix.kroneckerMap (· * ·) (1 : TeleportationChannelClassification.QubitMatrix) M
    (Matrix.trace (L * TeleportationChannelClassification.initial a * L.conjTranspose *
        Matrix.kroneckerMap (· * ·) (pauliMat i) (pauliMat j))).re =
      (Matrix.diagonal (![1, -1, 1] : Fin 3 → ℝ) i i) *
        (if i = 0 then
          2 * Real.sqrt (a * (1 - a)) *
            ((Matrix.trace (M * pauliMat 0 * M.conjTranspose * pauliMat j)).re / 2)
        else if i = 1 then
          2 * Real.sqrt (a * (1 - a)) *
            ((Matrix.trace (M * pauliMat 1 * M.conjTranspose * pauliMat j)).re / 2)
        else
          (Matrix.trace (M * pauliMat 2 * M.conjTranspose * pauliMat j)).re / 2 +
            (2 * a - 1) * ((Matrix.trace (M * 1 * M.conjTranspose * pauliMat j)).re / 2)) := by
  dsimp only
  have hsq : Real.sqrt a * Real.sqrt (1 - a) = Real.sqrt (a - a ^ 2) := by
    rw [← Real.sqrt_mul ha0 (1 - a)]; congr 1; ring
  have hsq' : Real.sqrt (1 - a) * Real.sqrt a = Real.sqrt (a - a ^ 2) := by
    rw [mul_comm, hsq]
  have hsq'' : Real.sqrt (a * (1 - a)) = Real.sqrt (a - a ^ 2) := by
    congr 1; ring
  have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0
  have hsq1a : Real.sqrt (1 - a) * Real.sqrt (1 - a) = 1 - a :=
    Real.mul_self_sqrt (by linarith)
  fin_cases i <;> fin_cases j <;>
    simp [pauliMat, TeleportationChannelClassification.pauli,
      TeleportationChannelClassification.initial, TeleportationChannelClassification.psi,
      Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      hsq, hsq', hsq'', hsqa, hsq1a] <;>
    ring

private lemma corr_out_eq_diag_mul_transpose {m : ℕ} (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (K : Fin m → TeleportationChannelClassification.QubitMatrix) :
    Matrix.of (TeleportationChannelClassification.corr (TeleportationChannelClassification.out a K)) =
      Matrix.diagonal ![1, -1, 1] *
        (TeleportationChannelClassification.channelMatrix a K).transpose := by
  ext i j
  have hlhs : Matrix.of (TeleportationChannelClassification.corr (TeleportationChannelClassification.out a K)) i j =
      Finset.univ.sum fun k : Fin m =>
        let L : TeleportationChannelClassification.TwoQubitMatrix :=
          Matrix.kroneckerMap (· * ·) (1 : TeleportationChannelClassification.QubitMatrix) (K k)
        (Matrix.trace (L * TeleportationChannelClassification.initial a * L.conjTranspose *
          Matrix.kroneckerMap (· * ·) (pauliMat i) (pauliMat j))).re := by
    simp [TeleportationChannelClassification.corr, TeleportationChannelClassification.out,
      pauliMat, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  rw [hlhs]
  have hterm : ∀ k : Fin m,
      (Matrix.trace (Matrix.kroneckerMap (· * ·) (1 : TeleportationChannelClassification.QubitMatrix) (K k) *
          TeleportationChannelClassification.initial a *
          (Matrix.kroneckerMap (· * ·) (1 : TeleportationChannelClassification.QubitMatrix) (K k)).conjTranspose *
          Matrix.kroneckerMap (· * ·) (pauliMat i) (pauliMat j))).re =
      (Matrix.diagonal (![1, -1, 1] : Fin 3 → ℝ) i i) *
        (if i = 0 then
          2 * Real.sqrt (a * (1 - a)) *
            ((Matrix.trace (K k * pauliMat 0 * (K k).conjTranspose * pauliMat j)).re / 2)
        else if i = 1 then
          2 * Real.sqrt (a * (1 - a)) *
            ((Matrix.trace (K k * pauliMat 1 * (K k).conjTranspose * pauliMat j)).re / 2)
        else
          (Matrix.trace (K k * pauliMat 2 * (K k).conjTranspose * pauliMat j)).re / 2 +
            (2 * a - 1) * ((Matrix.trace (K k * 1 * (K k).conjTranspose * pauliMat j)).re / 2)) :=
    fun k => corr_single_kraus a ha0 ha1 (K k) i j
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i
  · simp [Matrix.transpose,
      TeleportationChannelClassification.channelMatrix,
      TeleportationChannelClassification.blochCoordinate,
      TeleportationChannelClassification.applyChannel, pauliMat,
      Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_div, Finset.mul_sum]
  · simp [Matrix.transpose,
      TeleportationChannelClassification.channelMatrix,
      TeleportationChannelClassification.blochCoordinate,
      TeleportationChannelClassification.applyChannel, pauliMat,
      Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_div, Finset.mul_sum]
  · simp [Matrix.transpose,
      TeleportationChannelClassification.channelMatrix,
      TeleportationChannelClassification.blochCoordinate,
      TeleportationChannelClassification.applyChannel, pauliMat,
      Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_div, Finset.mul_sum,
      Finset.sum_add_distrib]

theorem wishpool_solution : wishpool_target_prop := by
  intro a ha_half ha_one m K _ _
  let Q := TeleportationChannelClassification.channelMatrix a K
  let G := Q.transpose * Q
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 1]
  have hD_sq : D * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_three]
  have hD_tr : D.transpose = D := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hD_det : D.det = -1 := by
    rw [Matrix.det_diagonal]; simp [Fin.prod_univ_three]
  have hT : Matrix.of (TeleportationChannelClassification.corr (TeleportationChannelClassification.out a K)) =
      D * Q.transpose :=
    corr_out_eq_diag_mul_transpose a (by linarith) (by linarith) K
  constructor
  · rintro ⟨U, V, t, hU, hV, ht, hcorr⟩
    have hloc := corr_local_unitary (TeleportationChannelClassification.out a K) U V hU hV
    rw [hcorr, hT] at hloc
    have hneg : Matrix.of (fun i j : Fin 3 => if i = j then -t else 0) = (-t) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hneg] at hloc
    have hRU := rotOfUnitary_mem_SO3 U hU
    have hRV := rotOfUnitary_mem_SO3 V hV
    have hG_eq : G = (t ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      have h1 : ((-t) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).transpose *
          ((-t) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
          (rotOfUnitary U * (D * Q.transpose) * (rotOfUnitary V).transpose).transpose *
          (rotOfUnitary U * (D * Q.transpose) * (rotOfUnitary V).transpose) := by
        rw [hloc]
      have hlhs : ((-t) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).transpose *
          ((-t) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = (t ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        simp [sq, smul_smul]
      rw [hlhs] at h1
      have hrhs :
          (rotOfUnitary U * (D * Q.transpose) * (rotOfUnitary V).transpose).transpose *
          (rotOfUnitary U * (D * Q.transpose) * (rotOfUnitary V).transpose) =
          rotOfUnitary V * (Q * Q.transpose) * (rotOfUnitary V).transpose := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hD_tr, Matrix.mul_assoc]
        have hstep1 :
            (rotOfUnitary U).transpose * (rotOfUnitary U * (D * (Q.transpose * (rotOfUnitary V).transpose))) =
            D * (Q.transpose * (rotOfUnitary V).transpose) := by
          rw [← Matrix.mul_assoc, hRU.1, Matrix.one_mul]
        rw [hstep1]
        have hstep2 : D * (D * (Q.transpose * (rotOfUnitary V).transpose)) =
            Q.transpose * (rotOfUnitary V).transpose := by
          rw [← Matrix.mul_assoc, hD_sq, Matrix.one_mul]
        rw [hstep2]
      rw [hrhs] at h1
      have hQQt : Q * Q.transpose = (t ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        calc Q * Q.transpose
            = (rotOfUnitary V).transpose *
                (rotOfUnitary V * (Q * Q.transpose) * (rotOfUnitary V).transpose) *
                rotOfUnitary V := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (rotOfUnitary V).transpose (rotOfUnitary V), hRV.1,
                Matrix.one_mul, Matrix.mul_one]
          _ = (rotOfUnitary V).transpose * ((t ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
                rotOfUnitary V := by rw [← h1]
          _ = (t ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
              simp [hRV.1]
      have ht_ne : t ^ 2 ≠ 0 := by positivity
      have hinv : ((t ^ 2)⁻¹ • Q) * Q.transpose = 1 := by
        rw [Matrix.smul_mul, hQQt, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
      have hinv' : Q.transpose * ((t ^ 2)⁻¹ • Q) = 1 := mul_eq_one_comm.mp hinv
      calc G = (t ^ 2) • (Q.transpose * ((t ^ 2)⁻¹ • Q)) := by
            rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht_ne, one_smul]
        _ = (t ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rw [hinv']
    have hG00 : G 0 0 = t ^ 2 := by rw [hG_eq]; simp
    have hdetQ : Q.det = t ^ 3 := by
      have hd := congrArg Matrix.det hloc
      simp only [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
        Matrix.det_mul, Matrix.det_transpose, hRU.2, hRV.2, hD_det] at hd
      linarith
    refine ⟨?_, ?_, ?_⟩
    · change G = G 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ); rw [hG00, hG_eq]
    · change (1 / 9 : ℝ) < G 0 0; rw [hG00]; nlinarith
    · change 0 < Q.det; rw [hdetQ]; positivity
  · rintro ⟨hG_eq, hG00_gt, hdet_pos⟩
    have hc_pos : 0 < G 0 0 := by linarith
    let t : ℝ := Real.sqrt (G 0 0)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hc_pos
    have ht_sq : t ^ 2 = G 0 0 := Real.sq_sqrt (le_of_lt hc_pos)
    have ht_gt : (1 / 3 : ℝ) < t := by
      nlinarith [sq_nonneg (t - 1 / 3)]
    let O : Matrix (Fin 3) (Fin 3) ℝ := t⁻¹ • Q
    have hO_orth : O.transpose * O = 1 := by
      simp only [O, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      change (t⁻¹ * t⁻¹) • G = 1
      dsimp only [G, Q]
      rw [hG_eq, smul_smul]
      change (t⁻¹ * t⁻¹ * G 0 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1
      rw [← ht_sq]
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have : t⁻¹ * t⁻¹ * t ^ 2 = 1 := by field_simp [ht_ne]
      rw [this, one_smul]
    have hO_det : O.det = 1 := by
      have hd_sq : O.det ^ 2 = 1 := by
        have := congrArg Matrix.det hO_orth
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at this
        exact this
      have hd_pos : 0 < O.det := by
        simp only [O, Matrix.det_smul, Fintype.card_fin]
        positivity
      nlinarith
    have hOt_orth : O.transpose.transpose * O.transpose = 1 := by
      rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hO_orth
    have hOt_det : O.transpose.det = 1 := by rw [Matrix.det_transpose]; exact hO_det
    obtain ⟨V, hV, hV_rot⟩ := exists_unitary_of_SO3 O.transpose hOt_orth hOt_det
    let U : Matrix (Fin 2) (Fin 2) ℂ := quatMat 0 0 1 0
    have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      quatMat_mem_unitary 0 0 1 0 (by norm_num)
    have hU_rot : rotOfUnitary U = Matrix.diagonal ![-1, 1, -1] := by
      rw [rotOfUnitary_quatMat]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [quatRot]
    refine ⟨U, V, t, hU, hV, ht_gt, ?_⟩
    have hloc := corr_local_unitary (TeleportationChannelClassification.out a K) U V hU hV
    rw [hT, hU_rot, hV_rot, Matrix.transpose_transpose] at hloc
    have hUD : Matrix.diagonal ![-1, 1, -1] * D = (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_three]
    have hQ_eq : Q = t • O := by
      simp only [O, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul]
    rw [← Matrix.mul_assoc, hUD, hQ_eq, Matrix.transpose_smul] at hloc
    have hloc2 : Matrix.of (TeleportationChannelClassification.corr
        (Matrix.kroneckerMap (· * ·) U V * TeleportationChannelClassification.out a K *
          (Matrix.kroneckerMap (· * ·) U V).conjTranspose)) = (-t) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [hloc]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, hO_orth, smul_smul, mul_neg_one]
    funext i j
    have hij := congr_fun (congr_fun hloc2 i) j
    by_cases h : i = j <;> simpa [h, Matrix.one_apply] using hij
