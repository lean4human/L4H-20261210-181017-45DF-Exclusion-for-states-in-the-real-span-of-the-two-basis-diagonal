import Target

open Complex Matrix
open scoped Matrix ComplexOrder MatrixOrder BigOperators

private lemma reversed_entry {n : ℕ} (a b X : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.IsHermitian) (i j : Fin n) :
    star ((aᴴ * X * b) i j) = (bᴴ * X * a) j i := by
  have h : (aᴴ * X * b)ᴴ = bᴴ * X * a := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hX.eq, Matrix.mul_assoc]
  exact congrArg (fun Y : Matrix (Fin n) (Fin n) ℂ => Y j i) h

private lemma reversed_overlap {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    star ((aᴴ * b) i j) = (bᴴ * a) j i := by
  have h : (aᴴ * b)ᴴ = bᴴ * a := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  exact congrArg (fun Y : Matrix (Fin n) (Fin n) ℂ => Y j i) h

private lemma kd_swap {n : ℕ} (a b X : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.IsHermitian) (h : GenKDReal a b X) :
    GenKDReal b a X := by
  intro j i
  have he : star (genSymbol a b X i j) = genSymbol b a X j i := by
    unfold genSymbol
    rw [star_div₀, reversed_entry a b X hX, reversed_overlap]
  rw [← he]
  simp [h i j]

private lemma kd_entry {n : ℕ} {a b X : Matrix (Fin n) (Fin n) ℂ}
    (hnz : ∀ i j, (aᴴ * b) i j ≠ 0) (h : GenKDReal a b X) (i j : Fin n) :
    (aᴴ * X * b) i j = (genSymbol a b X i j).re * (aᴴ * b) i j := by
  have he : ((genSymbol a b X i j).re : ℂ) = genSymbol a b X i j :=
    Complex.ext rfl (by simpa using (h i j).symm)
  rw [he, genSymbol, div_mul_cancel₀ _ (hnz i j)]

private lemma cross_product {n : ℕ} (a b X L : Matrix (Fin n) (Fin n) ℂ)
    (hb : b ∈ Matrix.unitaryGroup (Fin n) ℂ) (hL : L.IsHermitian) :
    (aᴴ * X * b) * (aᴴ * L * b)ᴴ = aᴴ * (X * L) * a := by
  have hbb : b * bᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hb
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hL.eq]
  calc
    _ = aᴴ * X * (b * bᴴ) * L * a := by noncomm_ring
    _ = _ := by rw [hbb, mul_one, Matrix.mul_assoc aᴴ X L]

private lemma diagonal_of_commutator {n : ℕ} (a b X L : Matrix (Fin n) (Fin n) ℂ)
    (hb : b ∈ Matrix.unitaryGroup (Fin n) ℂ) (hnz : ∀ i j, (aᴴ * b) i j ≠ 0)
    (hX : X.IsHermitian) (hL : L.IsHermitian)
    (hkX : GenKDReal a b X) (hkL : GenKDReal a b L) (i : Fin n) :
    (aᴴ * (X * L - L * X) * a) i i = 0 := by
  rw [Matrix.mul_sub, Matrix.sub_mul]
  change (aᴴ * (X * L) * a) i i - (aᴴ * (L * X) * a) i i = 0
  rw [sub_eq_zero, ← cross_product a b X L hb hL, ← cross_product a b L X hb hX]
  change (∑ j, (aᴴ * X * b) i j * star ((aᴴ * L * b) i j)) =
    ∑ j, (aᴴ * L * b) i j * star ((aᴴ * X * b) i j)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kd_entry hnz hkX, kd_entry hnz hkL, star_mul, star_mul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

private lemma trace_diag_block {n : ℕ} (a Y : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → ℝ)
    (h : ∀ i, (aᴴ * Y * a) i i = 0) :
    ((a * diagonal (fun i => (f i : ℂ)) * aᴴ) * Y).trace = 0 := by
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => (f i : ℂ))
  calc
    _ = (a * (D * (aᴴ * Y))).trace := congrArg trace (by simp [D, Matrix.mul_assoc])
    _ = ((D * (aᴴ * Y)) * a).trace := trace_mul_comm _ _
    _ = (D * (aᴴ * Y * a)).trace := congrArg trace (Matrix.mul_assoc _ _ _)
    _ = 0 := by simp [Matrix.trace, D, Matrix.diagonal_mul, h]

private lemma zero_half_energy {n : ℕ} (ρ X L : Matrix (Fin n) (Fin n) ℂ)
    (h : GenIsSLD ρ X L) (hz : (ρ * (X * L - L * X)).trace = 0) :
    (ρ * L * L).trace = 0 := by
  have he := congrArg (fun V : Matrix (Fin n) (Fin n) ℂ => (L * V).trace) h
  change (L * ((1 / 2 : ℂ) • (L * ρ + ρ * L))).trace =
    (L * (I • (ρ * X - X * ρ))).trace at he
  simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at he
  have h1 : (L * (L * ρ)).trace = (ρ * L * L).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle' L L ρ
  have h2 : (L * (ρ * L)).trace = (ρ * L * L).trace := trace_mul_comm _ _
  have h3 : (L * (ρ * X)).trace = (ρ * (X * L)).trace := by
    rw [trace_mul_comm L, Matrix.mul_assoc]
  have h4 : (L * (X * ρ)).trace = (ρ * (L * X)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm]
  rw [h1,h2,h3,h4] at he
  rw [Matrix.mul_sub, Matrix.trace_sub] at hz
  rw [hz, mul_zero] at he
  linear_combination he

private lemma zero_jordan_of_energy {n : ℕ} (ρ L : Matrix (Fin n) (Fin n) ℂ)
    (hp : ρ.PosSemidef) (hL : L.IsHermitian) (hz : (ρ * L * L).trace = 0) :
    L * ρ + ρ * L = 0 := by
  let R := CFC.sqrt ρ
  have hpR : R.PosSemidef := (CFC.sqrt_nonneg ρ).posSemidef
  have hr : R * R = ρ := by
    rw [← sq]
    exact CFC.sq_sqrt ρ hp.nonneg
  have ht : ((L * R) * (L * R)ᴴ).trace = 0 := by
    rw [conjTranspose_mul, hpR.isHermitian.eq, hL.eq]
    calc
      _ = (L * (R * R) * L).trace := congrArg trace (by noncomm_ring)
      _ = (L * (ρ * L)).trace := by rw [hr, Matrix.mul_assoc]
      _ = _ := by rw [trace_mul_comm L, hz]
  have hLR : L * R = 0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp ht
  have hRL : R * L = 0 := by
    simpa [conjTranspose_mul, hpR.isHermitian.eq, hL.eq] using congrArg Matrix.conjTranspose hLR
  rw [← hr, ← Matrix.mul_assoc L R R, Matrix.mul_assoc R R L, hLR, hRL, zero_mul, mul_zero, zero_add]

theorem wishpool_solution : wishpool_target_prop := by
  intro n a b ha hb hnz f g X L ρ hp _ hX hkX hL hkL hSLD
  let Y := X * L - L * X
  have hnz' (j i : Fin n) : (bᴴ * a) j i ≠ 0 := by
    rw [← reversed_overlap a b i j]
    exact star_ne_zero.mpr (hnz i j)
  have hda : ∀ i, (aᴴ * Y * a) i i = 0 :=
    diagonal_of_commutator a b X L hb hnz hX hL hkX hkL
  have hdb : ∀ i, (bᴴ * Y * b) i i = 0 :=
    diagonal_of_commutator b a X L ha hnz' hX hL (kd_swap a b X hX hkX) (kd_swap a b L hL hkL)
  have hz : (ρ * Y).trace = 0 := by
    simp [ρ, Matrix.add_mul, Matrix.trace_add, trace_diag_block a Y f hda, trace_diag_block b Y g hdb]
  have he := zero_half_energy ρ X L hSLD hz
  refine ⟨he, ?_⟩
  have hJ := zero_jordan_of_energy ρ L hp hL he
  rw [GenIsSLD, hJ, smul_zero] at hSLD
  exact sub_eq_zero.mp ((smul_eq_zero.mp hSLD.symm).resolve_left Complex.I_ne_zero)
