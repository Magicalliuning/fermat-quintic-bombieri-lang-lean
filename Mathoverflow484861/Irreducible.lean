import Mathlib

/-!
# Irreducibility of diagonal forms `∑ i : Fin 4, c i * X i ^ d` (`d ≥ 2`, `c i ≠ 0`)

Proves irreducibility over `ℚ` (and primality of the principal ideal `(diagForm c d)`) using
Eisenstein's criterion in `(MvPolynomial (Fin 3) ℚ)[X]` at an irreducible factor of the
3-variable diagonal form, whose squarefreeness follows from partial derivatives.
-/

namespace Mathoverflow484861

open MvPolynomial

/-- The 4-variable diagonal form `∑ i : Fin 4, c i * X i ^ d` over `ℚ`. -/
noncomputable def diagForm (c : Fin 4 → ℚ) (d : ℕ) : MvPolynomial (Fin 4) ℚ :=
  ∑ i : Fin 4, C (c i) * X i ^ d

lemma diagForm_isHomogeneous (c : Fin 4 → ℚ) (d : ℕ) :
    (diagForm c d).IsHomogeneous d := by
  unfold diagForm
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  have h1 : (C (c i) : MvPolynomial (Fin 4) ℚ).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C _ _
  have h2 : (X i ^ d : MvPolynomial (Fin 4) ℚ).IsHomogeneous d := by
    simpa using (MvPolynomial.isHomogeneous_X ℚ i).pow d
  simpa using h1.mul h2

private lemma not_dvd_X_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ¬ (X i : MvPolynomial (Fin n) ℚ) ∣ X j := by
  rintro ⟨q, hq⟩
  have hev := congrArg (MvPolynomial.eval (fun k : Fin n => if k = j then (1 : ℚ) else 0)) hq
  simp [hij] at hev

private lemma finSuccEquiv_C_rat (n : ℕ) (r : ℚ) :
    MvPolynomial.finSuccEquiv ℚ n (C r) = Polynomial.C (C r) := by
  have hc := (MvPolynomial.finSuccEquiv ℚ n).commutes r
  simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hc

private lemma not_dvd_X0_and_X1 {π : MvPolynomial (Fin 3) ℚ} (hπ : Irreducible π)
    (h0 : π ∣ X 0) (h1 : π ∣ X 1) : False := by
  obtain ⟨r, hr⟩ := h0
  let e := MvPolynomial.finSuccEquiv ℚ 2
  have hX : Polynomial.X = e π * e r := by
    have := congrArg e hr
    simpa [e, MvPolynomial.finSuccEquiv_X_zero] using this
  have hne_π : e π ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hX
    exact Polynomial.X_ne_zero hX
  have hne_r : e r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hX
    exact Polynomial.X_ne_zero hX
  have hdeg : (e π).natDegree + (e r).natDegree = 1 := by
    have := congrArg Polynomial.natDegree hX
    rw [Polynomial.natDegree_X, Polynomial.natDegree_mul hne_π hne_r] at this
    exact this.symm
  have hcases : (e π).natDegree = 0 ∨ (e r).natDegree = 0 := by omega
  rcases hcases with hπ0 | hr0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hπ0] at hX
    have hc1 := congrArg (fun p => p.coeff 1) hX
    simp only [Polynomial.coeff_X_one, Polynomial.coeff_C_mul] at hc1
    have hu_coeff : IsUnit ((e π).coeff 0) :=
      ⟨⟨(e π).coeff 0, (e r).coeff 1, hc1.symm, mul_comm ((e π).coeff 0) ((e r).coeff 1) ▸ hc1.symm⟩,
        rfl⟩
    have hu_e : IsUnit (e π) := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hπ0]
      exact hu_coeff.map Polynomial.C
    have hu_π : IsUnit π := by
      simpa using hu_e.map e.symm.toRingHom
    exact hπ.1 hu_π
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hr0] at hX
    have hc1 := congrArg (fun p => p.coeff 1) hX
    simp only [Polynomial.coeff_X_one, Polynomial.coeff_mul_C] at hc1
    have hu_coeff : IsUnit ((e r).coeff 0) :=
      ⟨⟨(e r).coeff 0, (e π).coeff 1, mul_comm ((e π).coeff 1) ((e r).coeff 0) ▸ hc1.symm,
        hc1.symm⟩, rfl⟩
    have hu_e : IsUnit (e r) := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hr0]
      exact hu_coeff.map Polynomial.C
    have hu_r : IsUnit r := by
      simpa using hu_e.map e.symm.toRingHom
    obtain ⟨u, hu⟩ := hu_r
    have hX0_dvd_π : (X 0 : MvPolynomial (Fin 3) ℚ) ∣ π := by
      refine ⟨(u⁻¹ : (MvPolynomial (Fin 3) ℚ)ˣ).val, ?_⟩
      rw [hr, ← hu, mul_assoc, Units.mul_inv, mul_one]
    exact not_dvd_X_of_ne (by decide : (0 : Fin 3) ≠ 1) (hX0_dvd_π.trans h1)

/-- Every 4-variable diagonal form `∑ c i * X i ^ d` (`d ≥ 2`, `c i ≠ 0`) is irreducible over `ℚ`. -/
theorem irreducible_diagForm {c : Fin 4 → ℚ} (hc : ∀ i, c i ≠ 0) {d : ℕ} (hd : 2 ≤ d) :
    Irreducible (diagForm c d) := by
  let e := MvPolynomial.finSuccEquiv ℚ 3
  let h : MvPolynomial (Fin 3) ℚ :=
    ∑ i : Fin 3, C ((c 0)⁻¹ * c i.succ) * X i ^ d
  have he_diag : e (diagForm c d) =
      Polynomial.C (C (c 0)) * (Polynomial.X ^ d + Polynomial.C h) := by
    unfold diagForm h
    rw [Fin.sum_univ_succ, map_add, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero,
      finSuccEquiv_C_rat, map_sum, mul_add]
    congr 1
    simp only [e, map_sum, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_succ,
      finSuccEquiv_C_rat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc' : Polynomial.C (C (c 0) : MvPolynomial (Fin 3) ℚ) *
        (Polynomial.C (C (c 0)⁻¹) * Polynomial.C (C (c i.succ))) =
        Polynomial.C (C (c i.succ)) := by
      rw [← mul_assoc, ← map_mul Polynomial.C, ← map_mul MvPolynomial.C, mul_inv_cancel₀ (hc 0),
        map_one, map_one, one_mul]
    rw [← mul_assoc, hc']
  have hunit_c0 : IsUnit (Polynomial.C (C (c 0)) : Polynomial (MvPolynomial (Fin 3) ℚ)) :=
    ((Ne.isUnit (hc 0)).map C).map Polynomial.C
  suffices hirr_poly : Irreducible (Polynomial.X ^ d + Polynomial.C h) by
    obtain ⟨u0, hu0⟩ := hunit_c0
    have h1 : Irreducible (e (diagForm c d)) := by
      rw [he_diag, ← hu0]
      exact (irreducible_units_mul u0).mpr hirr_poly
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mp h1
  -- Show h is nonzero and non-unit, then pick an irreducible factor π of h.
  have hh_ne : h ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun k : Fin 3 => if k = 0 then (1 : ℚ) else 0)) h0
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [h, Fin.sum_univ_three, map_add, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, ↓reduceIte, h10, h20, one_pow, mul_one, zero_pow (by omega : d ≠ 0),
      mul_zero, add_zero, map_zero] at hev
    exact mul_ne_zero (inv_ne_zero (hc 0)) (hc 1) (by simpa using hev)
  have hh_not_unit : ¬ IsUnit h := by
    rintro ⟨u, hu⟩
    have h0 : MvPolynomial.eval (0 : Fin 3 → ℚ) h = 0 := by
      simp [h, Fin.sum_univ_three, show d ≠ 0 by omega]
    have h1 : MvPolynomial.eval (0 : Fin 3 → ℚ) (u.val * u.inv) = 1 := by
      simp
    rw [map_mul, hu, h0, zero_mul] at h1
    norm_num at h1
  obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hh_not_unit hh_ne
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
  -- Show ¬ π^2 ∣ h using partial derivatives in X 0 and X 1.
  have hπ_sq_not_dvd : ¬ π ^ 2 ∣ h := by
    rintro ⟨q, hq⟩
    have hdvd_pderiv : ∀ j : Fin 3, π ∣ MvPolynomial.pderiv j h := by
      intro j
      have hpd := congrArg (MvPolynomial.pderiv j) hq
      rw [Derivation.leibniz, pow_two, Derivation.leibniz] at hpd
      refine ⟨(MvPolynomial.pderiv j π * q + MvPolynomial.pderiv j π * q) + π * MvPolynomial.pderiv j q, ?_⟩
      rw [hpd]
      ring
    have hdvd_X : ∀ j : Fin 3, π ∣ X j := by
      intro j
      have hpd_j : MvPolynomial.pderiv j h =
          C ((c 0)⁻¹ * c j.succ * (d : ℚ)) * X j ^ (d - 1) := by
        simp only [h, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero,
          Derivation.leibniz_pow, MvPolynomial.pderiv_X]
        rw [Finset.sum_eq_single j]
        · simp only [Pi.single_eq_same, smul_eq_mul, mul_one, nsmul_eq_mul, add_zero]
          rw [show (d : MvPolynomial (Fin 3) ℚ) = C (d : ℚ) by simp]
          simp only [map_mul]
          ring
        · intro k _ hkj
          simp [hkj]
        · intro hmem; exact (hmem (Finset.mem_univ j)).elim
      have hdvd1 : π ∣ C ((c 0)⁻¹ * c j.succ * (d : ℚ)) * X j ^ (d - 1) := by
        rw [← hpd_j]
        exact hdvd_pderiv j
      have hu_coeff : IsUnit (C ((c 0)⁻¹ * c j.succ * (d : ℚ)) : MvPolynomial (Fin 3) ℚ) := by
        refine (Ne.isUnit ?_).map C
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact mul_ne_zero (mul_ne_zero (inv_ne_zero (hc 0)) (hc j.succ)) hd0
      have hdvd_pow : π ∣ X j ^ (d - 1) := by
        obtain ⟨u, hu⟩ := hu_coeff
        obtain ⟨t, ht⟩ := hdvd1
        refine ⟨(u⁻¹ : (MvPolynomial (Fin 3) ℚ)ˣ).val * t, ?_⟩
        calc X j ^ (d - 1) = (u⁻¹ : (MvPolynomial (Fin 3) ℚ)ˣ).val * (u.val * X j ^ (d - 1)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (u⁻¹ : (MvPolynomial (Fin 3) ℚ)ˣ).val * (π * t) := by rw [hu, ht]
          _ = π * ((u⁻¹ : (MvPolynomial (Fin 3) ℚ)ˣ).val * t) := by ring
      exact hπ_prime.dvd_of_dvd_pow hdvd_pow
    exact not_dvd_X0_and_X1 hπ_irr (hdvd_X 0) (hdvd_X 1)
  -- Apply Eisenstein's criterion at the prime ideal P = Ideal.span {π}.
  let P : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {π}
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hπ_prime.ne_zero).mpr hπ_prime
  have hf_monic : (Polynomial.X ^ d + Polynomial.C h).Monic :=
    Polynomial.monic_X_pow_add_C h (by omega)
  have hf_deg : (Polynomial.X ^ d + Polynomial.C h).natDegree = d := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow d
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      omega
  refine Polynomial.irreducible_of_eisenstein_criterion (P := P) hP_prime ?_ ?_ ?_ ?_ ?_
  · rw [hf_monic.leadingCoeff]
    intro hmem
    exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hmem isUnit_one)
  · intro n hn
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_deg] at hn
    have hn' : n < d := by exact_mod_cast hn
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun heq => by omega),
      zero_add]
    by_cases hn0 : n = 0
    · subst hn0
      rw [Polynomial.coeff_C_zero]
      exact Ideal.mem_span_singleton.mpr hπ_dvd
    · rw [Polynomial.coeff_C_of_ne_zero hn0]
      exact P.zero_mem
  · rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_deg]
    exact_mod_cast (by omega : 0 < d)
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun heq => by omega),
      zero_add, Polynomial.coeff_C_zero, pow_two, Ideal.span_singleton_mul_span_singleton,
      ← pow_two, Ideal.mem_span_singleton]
    exact hπ_sq_not_dvd
  · exact hf_monic.isPrimitive

lemma prime_diagForm {c : Fin 4 → ℚ} (hc : ∀ i, c i ≠ 0) {d : ℕ} (hd : 2 ≤ d) :
    Prime (diagForm c d) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_diagForm hc hd)

lemma ideal_span_diagForm_isPrime {c : Fin 4 → ℚ} (hc : ∀ i, c i ≠ 0) {d : ℕ} (hd : 2 ≤ d) :
    (Ideal.span {diagForm c d}).IsPrime :=
  (Ideal.span_singleton_prime (prime_diagForm hc hd).ne_zero).mpr (prime_diagForm hc hd)

end Mathoverflow484861
