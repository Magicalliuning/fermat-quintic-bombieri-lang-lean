import Definitions.Variety.Projective
import Definitions.Variety.GeneralType
import Mathoverflow484861.Irreducible

/-!
# Projective variety and general type of diagonal surfaces `∑ c i * X i ^ d = 0` (`d ≥ 5`)

Constructs the `ProjVariety ℚ` for `diagForm c d` (`c i ≠ 0`, `d ≥ 5`) and proves:
1. `Algebra.trdeg ℚ (diagProjVariety c hc hd).functionField = 2` (in particular `> 0`);
2. `FunctionField.IsGeneralType ℚ (diagProjVariety c hc hd).functionField`.

The proof of `IsGeneralType` works directly on the 2-form
`ω = (1 / z ^ (d - 1)) • (dx ∧ dy)` across all 12 affine charts `(i, j)` of any valuation
subring `O` of the function field, generalizing `Theorems.Bridge.FermatForms` to surfaces
and establishing `ω ≠ 0` via explicit derivations on `ℚ[X₀, X₁, X₂, X₃] / (diagForm c d)`.
-/

namespace Mathoverflow484861

open MvPolynomial FunctionField KaehlerDifferential IntermediateField

/-! ### Homogeneity and relevance of `(diagForm c d)` -/

private lemma weight_one_eq_degree {σ : Type*} (t : σ →₀ ℕ) :
    Finsupp.weight 1 t = t.degree := by
  simp [Finsupp.weight_apply, Finsupp.degree, Finsupp.sum]
  rfl

private lemma homogeneousComponent_of_isHomogeneous {σ : Type*}
    {p : MvPolynomial σ ℚ} {k m : ℕ} (hp : p.IsHomogeneous k) :
    MvPolynomial.homogeneousComponent m p = if k = m then p else 0 := by
  ext t
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hkm : k = m
  · subst hkm
    rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
    by_cases h0 : p.coeff t = 0
    · simp [h0]
    · have hdeg : t.degree = k := (weight_one_eq_degree t).symm.trans (hp h0)
      exact ite_eq_left_iff.mpr (fun h => (h hdeg).elim)
  · rw [ite_eq_right_iff.mpr (fun h => (hkm h).elim)]
    change (if t.degree = m then p.coeff t else 0) = 0
    by_cases h0 : p.coeff t = 0
    · simp [h0]
    · have hdeg : t.degree = k := (weight_one_eq_degree t).symm.trans (hp h0)
      exact ite_eq_right_iff.mpr (fun h => (hkm (hdeg.symm.trans h)).elim)

private lemma homogeneousComponent_mul_of_isHomogeneous {σ : Type*} [DecidableEq σ]
    {p q : MvPolynomial σ ℚ} {d m : ℕ} (hq : q.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent m (p * q) =
      if d ≤ m then MvPolynomial.homogeneousComponent (m - d) p * q else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    have hmon : (MvPolynomial.monomial s a).IsHomogeneous s.degree := by
      intro t ht
      rw [MvPolynomial.coeff_monomial] at ht
      by_cases hst : s = t
      · subst hst; exact weight_one_eq_degree s
      · rw [ite_eq_right_iff.mpr (fun h => (hst h).elim)] at ht
        exact (ht rfl).elim
    have hmul : (MvPolynomial.monomial s a * q).IsHomogeneous (s.degree + d) := hmon.mul hq
    rw [homogeneousComponent_of_isHomogeneous hmul, homogeneousComponent_of_isHomogeneous hmon]
    by_cases hdm : d ≤ m
    · rw [ite_eq_left_iff.mpr (fun h => (h hdm).elim)]
      by_cases hsm : s.degree = m - d
      · have hsd : s.degree + d = m := by omega
        rw [ite_eq_left_iff.mpr (fun h => (h hsd).elim),
          ite_eq_left_iff.mpr (fun h => (h hsm).elim)]
      · have hsd : s.degree + d ≠ m := by omega
        rw [ite_eq_right_iff.mpr (fun h => (hsd h).elim),
          ite_eq_right_iff.mpr (fun h => (hsm h).elim), zero_mul]
    · have hsd : s.degree + d ≠ m := by omega
      rw [ite_eq_right_iff.mpr (fun h => (hsd h).elim),
        ite_eq_right_iff.mpr (fun h => (hdm h).elim)]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, map_add, ih₁, ih₂, map_add]
    split_ifs <;> simp [add_mul]

private lemma diagForm_ideal_homogeneous (c : Fin 4 → ℚ) (d : ℕ) :
    ∀ p ∈ Ideal.span {diagForm c d}, ∀ m,
      MvPolynomial.homogeneousComponent m p ∈ Ideal.span {diagForm c d} := by
  intro p hp m
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [mul_comm, homogeneousComponent_mul_of_isHomogeneous (diagForm_isHomogeneous c d)]
  split_ifs
  · exact Ideal.mem_span_singleton.mpr ⟨MvPolynomial.homogeneousComponent (m - d) q, mul_comm _ _⟩
  · exact Ideal.zero_mem _

lemma X_notMem_span_diagForm {c : Fin 4 → ℚ} (hc : ∀ i, c i ≠ 0) {d : ℕ} (hd : 2 ≤ d)
    (j : Fin 4) : (X j : MvPolynomial (Fin 4) ℚ) ∉ Ideal.span {diagForm c d} := by
  intro hmem
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  have hex : ∃ k : Fin 4, k ≠ j := by
    fin_cases j
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨k, hkj⟩ := hex
  let φ : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun i : Fin 4 =>
      if i = k then Polynomial.X else if i = j then (1 : Polynomial ℚ) else 0)
  have h1 : (1 : Polynomial ℚ) = φ (diagForm c d) * φ q := by
    have hmap := congrArg φ hq
    simpa [φ, hkj.symm] using hmap
  have hφd : φ (diagForm c d) =
      Polynomial.C (c k) * Polynomial.X ^ d + Polynomial.C (c j) := by
    unfold diagForm
    rw [map_sum]
    have hsum : ∀ i ∈ Finset.univ, i ≠ k → i ≠ j →
        φ (C (c i) * X i ^ d) = 0 := by
      intro i _ hik hij
      simp [φ, hik, hij, zero_pow (by omega : d ≠ 0)]
    have hsub : ({k, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hkj]
      simp [φ, hkj.symm]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hsum i (Finset.mem_univ i) hi.1 hi.2
  have hdeg_d : (φ (diagForm c d)).natDegree = d := by
    rw [hφd, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul (hc k), Polynomial.natDegree_X_pow]
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul (hc k), Polynomial.natDegree_X_pow]
      omega
  have hne_d : φ (diagForm c d) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg_d
    omega
  have hne_q : φ q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact one_ne_zero h1
  have hdeg1 := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_one, Polynomial.natDegree_mul hne_d hne_q, hdeg_d] at hdeg1
  omega

/-- The projective surface `V ⊆ ℙ³_ℚ` cut out by `diagForm c d = 0` (`d ≥ 2`, `c i ≠ 0`). -/
noncomputable def diagProjVariety (c : Fin 4 → ℚ) (hc : ∀ i, c i ≠ 0) {d : ℕ} (hd : 2 ≤ d) :
    ProjVariety ℚ where
  M := 3
  ideal := Ideal.span {diagForm c d}
  isPrime := ideal_span_diagForm_isPrime hc hd
  homogeneous := diagForm_ideal_homogeneous c d
  relevant := ⟨0, X_notMem_span_diagForm hc hd 0⟩

/-! ### Explicit derivation descent on `FractionRing (R ⧸ (f))` -/

private noncomputable def extendDerivationToFrac {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℚ A] (δ : Derivation ℚ A A) :
    Derivation ℚ (FractionRing A) (FractionRing A) := by
  classical
  let ι : A →+* FractionRing A := algebraMap A (FractionRing A)
  let raw : A → nonZeroDivisors A → FractionRing A := fun a b =>
    (ι b * ι (δ a) - ι a * ι (δ b)) / (ι b) ^ 2
  have hwd : ∀ {a₁ a₂ : A} {b₁ b₂ : nonZeroDivisors A},
      Localization.r (nonZeroDivisors A) (a₁, b₁) (a₂, b₂) → raw a₁ b₁ = raw a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ hr
    obtain ⟨u, hu⟩ := Localization.r_iff_exists.mp hr
    have hu' : (u : A) * (b₂ * a₁) = (u : A) * (b₁ * a₂) := by simpa [mul_assoc] using hu
    have heq : (b₂ : A) * a₁ = (b₁ : A) * a₂ := mul_left_cancel₀ (nonZeroDivisors.ne_zero u.2) hu'
    have hδ := congrArg δ heq
    simp only [Derivation.leibniz, smul_eq_mul] at hδ
    have hb1 : ι b₁ ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero b₁.2 ((IsFractionRing.injective A (FractionRing A)) (by rw [map_zero]; exact h0))
    have hb2 : ι b₂ ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero b₂.2 ((IsFractionRing.injective A (FractionRing A)) (by rw [map_zero]; exact h0))
    have heqF : ι b₂ * ι a₁ = ι b₁ * ι a₂ := by
      simpa [ι, map_mul] using congrArg ι heq
    have hδF : ι b₂ * ι (δ a₁) + ι a₁ * ι (δ b₂) = ι b₁ * ι (δ a₂) + ι a₂ * ι (δ b₁) := by
      simpa [ι, map_add, map_mul, mul_comm] using congrArg ι hδ
    dsimp only [raw]
    rw [div_eq_div_iff (pow_ne_zero 2 hb1) (pow_ne_zero 2 hb2)]
    linear_combination (ι b₁ * ι b₂) * hδF - (ι b₁ * ι (δ b₂) + ι b₂ * ι (δ b₁)) * heqF
  let f : FractionRing A → FractionRing A := fun x =>
    Localization.liftOn x raw (fun {a₁ a₂ b₁ b₂} hr => hwd hr)
  have hf_mk : ∀ (a : A) (b : nonZeroDivisors A), f (Localization.mk a b) = raw a b :=
    fun a b => Localization.liftOn_mk raw (fun {a₁ a₂ b₁ b₂} hr => hwd hr) a b
  have hadd : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    induction x using Localization.induction_on with
    | H x =>
      rcases x with ⟨a₁, b₁⟩
      induction y using Localization.induction_on with
      | H y =>
        rcases y with ⟨a₂, b₂⟩
        dsimp only
        rw [Localization.add_mk, hf_mk, hf_mk, hf_mk]
        have hb1 : ι b₁ ≠ 0 := by
          intro h0
          exact nonZeroDivisors.ne_zero b₁.2 ((IsFractionRing.injective A (FractionRing A)) (by rw [map_zero]; exact h0))
        have hb2 : ι b₂ ≠ 0 := by
          intro h0
          exact nonZeroDivisors.ne_zero b₂.2 ((IsFractionRing.injective A (FractionRing A)) (by rw [map_zero]; exact h0))
        dsimp only [raw]
        simp only [Submonoid.coe_mul, map_add, map_mul, Derivation.leibniz, smul_eq_mul]
        field_simp [hb1, hb2]
        ring
  have hmul : ∀ x y, f (x * y) = x * f y + y * f x := by
    intro x y
    induction x using Localization.induction_on with
    | H x =>
      rcases x with ⟨a₁, b₁⟩
      induction y using Localization.induction_on with
      | H y =>
        rcases y with ⟨a₂, b₂⟩
        dsimp only
        rw [Localization.mk_mul, hf_mk, hf_mk, hf_mk]
        have hb1 : ι b₁ ≠ 0 := by
          intro h0
          exact nonZeroDivisors.ne_zero b₁.2 ((IsFractionRing.injective A (FractionRing A)) (by rw [map_zero]; exact h0))
        have hb2 : ι b₂ ≠ 0 := by
          intro h0
          exact nonZeroDivisors.ne_zero b₂.2 ((IsFractionRing.injective A (FractionRing A)) (by rw [map_zero]; exact h0))
        have hmk_div : ∀ (a : A) (b : nonZeroDivisors A), ι b ≠ 0 →
            Localization.mk a b = ι a / ι b := fun a b hb => by
          rw [eq_div_iff hb]
          change Localization.mk a b * algebraMap A (FractionRing A) (b : A) =
            algebraMap A (FractionRing A) a
          rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
            Localization.mk_mul, mul_one]
          exact Localization.mk_eq_mk_iff.mpr
            (Localization.r_iff_exists.mpr ⟨1, by simp [mul_comm]⟩)
        rw [hmk_div a₁ b₁ hb1, hmk_div a₂ b₂ hb2]
        dsimp only [raw]
        simp only [Submonoid.coe_mul, map_add, map_mul, Derivation.leibniz, smul_eq_mul]
        field_simp [hb1, hb2]
        ring
  have hsmul : ∀ (r : ℚ) (x : FractionRing A), f (r • x) = r • f x := by
    intro r x
    have hrat : f (algebraMap ℚ (FractionRing A) r) = 0 := by
      have h1 : algebraMap ℚ (FractionRing A) r = Localization.mk (algebraMap ℚ A r) 1 := by
        rw [Localization.mk_one_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
      rw [h1, hf_mk]
      dsimp only [raw]
      simp
    rw [Algebra.smul_def, Algebra.smul_def, hmul, hrat, mul_zero, add_zero]
  exact
    { toFun := f
      map_add' := hadd
      map_smul' := hsmul
      map_one_eq_zero' := by
        change f 1 = 0
        have h1 : (1 : FractionRing A) = Localization.mk 1 1 := Localization.mk_one.symm
        rw [h1, hf_mk]
        simp [raw]
      leibniz' := fun x y => by simpa [smul_eq_mul, add_comm] using hmul x y }

private lemma extendDerivationToFrac_algebraMap {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (a : A) :
    extendDerivationToFrac D (algebraMap A (FractionRing A) a) =
      algebraMap A (FractionRing A) (D a) := by
  rw [← Localization.mk_one_eq_algebraMap]
  dsimp [extendDerivationToFrac]
  rw [Localization.liftOn_mk]
  simp

private noncomputable def descendDerivation {σ : Type*}
    (I : Ideal (MvPolynomial σ ℚ))
    (δ : Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ))
    (hkill : ∀ x ∈ I, δ x ∈ I) :
    Derivation ℚ (MvPolynomial σ ℚ ⧸ I) (MvPolynomial σ ℚ ⧸ I) := by
  let q := Ideal.Quotient.mkₐ ℚ I
  let toFun : (MvPolynomial σ ℚ ⧸ I) → (MvPolynomial σ ℚ ⧸ I) :=
    Quotient.lift (fun x => q (δ x)) fun a b hab => by
      have hsub : a - b ∈ I := (Submodule.quotientRel_def I).mp hab
      apply Ideal.Quotient.eq.mpr
      rw [← map_sub]
      exact hkill (a - b) hsub
  exact
    { toFun := toFun
      map_add' := fun x y => Quotient.inductionOn₂ x y fun a b => by
        change q (δ (a + b)) = q (δ a) + q (δ b)
        rw [map_add, map_add]
      map_smul' := fun r x => Quotient.inductionOn x fun a => by
        change q (δ (r • a)) = r • q (δ a)
        rw [δ.map_smul, map_smul]
      map_one_eq_zero' := by
        change q (δ 1) = 0
        simp
      leibniz' := fun x y => Quotient.inductionOn₂ x y fun a b => by
        change q (δ (a * b)) = q a • q (δ b) + q b • q (δ a)
        rw [Derivation.leibniz]
        simp [q, smul_eq_mul] }

private lemma descendDerivation_mk {σ : Type*}
    (I : Ideal (MvPolynomial σ ℚ))
    (δ : Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ))
    (hkill : ∀ x ∈ I, δ x ∈ I) (p : MvPolynomial σ ℚ) :
    descendDerivation I δ hkill (Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk I (δ p) := rfl

/-! ### Transcendence basis and 2-form nonvanishing -/

private lemma aeval_coord_eq (V : ProjVariety ℚ) (p : MvPolynomial (Fin (V.M + 1)) ℚ) :
    MvPolynomial.aeval V.coord p =
      algebraMap (MvPolynomial (Fin (V.M + 1)) ℚ ⧸ V.ideal) V.FracField
        (Ideal.Quotient.mk V.ideal p) := by
  let ψ : MvPolynomial (Fin (V.M + 1)) ℚ →ₐ[ℚ] V.FracField :=
    (IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin (V.M + 1)) ℚ ⧸ V.ideal) V.FracField).comp
      (Ideal.Quotient.mkₐ ℚ V.ideal)
  have hψ : MvPolynomial.aeval V.coord = ψ := by
    ext i
    simp [ψ, ProjVariety.coord]
  rw [hψ]
  rfl

private lemma diagProjVariety_coord_ne_zero (c : Fin 4 → ℚ) (hc : ∀ i, c i ≠ 0)
    {d : ℕ} (hd : 2 ≤ d) (j : Fin 4) :
    (diagProjVariety c hc hd).coord j ≠ 0 := by
  let V := diagProjVariety c hc hd
  change V.coord j ≠ 0
  unfold ProjVariety.coord
  intro h0
  have hinj := IsFractionRing.injective (MvPolynomial (Fin (V.M + 1)) ℚ ⧸ V.ideal) V.FracField
  have hmk0 : Ideal.Quotient.mk V.ideal (X (j : Fin (V.M + 1))) = 0 :=
    hinj (by rw [map_zero]; exact h0)
  exact X_notMem_span_diagForm hc hd j (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)

private lemma diagProjVariety_sum_eq_zero (c : Fin 4 → ℚ) (hc : ∀ i, c i ≠ 0)
    {d : ℕ} (hd : 2 ≤ d) :
    ∑ i : Fin 4, algebraMap ℚ (diagProjVariety c hc hd).FracField (c i) *
      (diagProjVariety c hc hd).coord i ^ d = 0 := by
  let V := diagProjVariety c hc hd
  let fV : MvPolynomial (Fin (V.M + 1)) ℚ := ∑ i : Fin (V.M + 1), C (c i) * X i ^ d
  have hmem : fV ∈ V.ideal := Ideal.mem_span_singleton.mpr dvd_rfl
  have hq0 : Ideal.Quotient.mk V.ideal fV = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have haev : MvPolynomial.aeval V.coord fV = 0 := by
    rw [aeval_coord_eq V, hq0, map_zero]
  dsimp only [fV] at haev
  simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X] at haev
  exact haev

private lemma diagProjVariety_algIndep (c : Fin 4 → ℚ) (hc : ∀ i, c i ≠ 0)
    {d : ℕ} (hd : 2 ≤ d) :
    let V := diagProjVariety c hc hd
    let h3 := X_notMem_span_diagForm hc hd 3
    AlgebraicIndependent ℚ ![V.affineCoord h3 0, V.affineCoord h3 1] := by
  intro V h3
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hPne
  let e := P.totalDegree
  let H : MvPolynomial (Fin (V.M + 1)) ℚ :=
    ∑ m ∈ P.support, C (P.coeff m) * X (0 : Fin (V.M + 1)) ^ (m 0) *
      X (1 : Fin (V.M + 1)) ^ (m 1) * X (3 : Fin (V.M + 1)) ^ (e - (m 0 + m 1))
  -- Show H maps to 0 in V.FracField.
  have hH_val : MvPolynomial.aeval V.coord H = 0 := by
    have hP_frac : MvPolynomial.aeval ![V.coord 0 / V.coord 3, V.coord 1 / V.coord 3] P = 0 := by
      have hval : (V.functionField.toSubring.subtype : V.functionField →+* V.FracField)
            (MvPolynomial.aeval ![V.affineCoord h3 0, V.affineCoord h3 1] P) =
          MvPolynomial.aeval ![V.coord 0 / V.coord 3, V.coord 1 / V.coord 3] P := by
        rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
        congr 1
        · ext q
          rw [← Rat.cast_id q, map_ratCast, map_ratCast]
        · funext i; fin_cases i <;> rfl
      rw [← hval, hP, map_zero]
    have h3ne : V.coord 3 ≠ 0 := diagProjVariety_coord_ne_zero c hc hd 3
    have hH_eq : MvPolynomial.aeval V.coord H =
        V.coord 3 ^ e * MvPolynomial.aeval ![V.coord 0 / V.coord 3, V.coord 1 / V.coord 3] P := by
      conv_rhs => rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
      dsimp only [H]
      simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_le : m 0 + m 1 ≤ e := by
        have h1 : m.sum (fun _ n => n) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
        have h2 : m.sum (fun _ n => n) = m 0 + m 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        omega
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_pow]
      have hpow : V.coord 3 ^ e =
          V.coord 3 ^ (m 0) * V.coord 3 ^ (m 1) * V.coord 3 ^ (e - (m 0 + m 1)) := by
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le hm_le]
      rw [hpow]
      field_simp [h3ne]
    rw [hH_eq, hP_frac, mul_zero]
  have hH_memV : H ∈ V.ideal := by
    have h1 := aeval_coord_eq V H
    rw [hH_val] at h1
    have hinj := IsFractionRing.injective (MvPolynomial (Fin (V.M + 1)) ℚ ⧸ V.ideal) V.FracField
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj (by rw [map_zero]; exact h1.symm))
  let H4 : MvPolynomial (Fin 4) ℚ :=
    ∑ m ∈ P.support, C (P.coeff m) * X 0 ^ (m 0) * X 1 ^ (m 1) * X 3 ^ (e - (m 0 + m 1))
  have hH_mem : H4 ∈ Ideal.span {diagForm c d} := hH_memV
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.mp hH_mem
  -- Show H4 ≠ 0 by evaluating X 0 ↦ X 0, X 1 ↦ X 1, X 2 ↦ 0, X 3 ↦ 1.
  have hH_ne : H4 ≠ 0 := by
    let ψ : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.aeval ![X 0, X 1, 0, 1]
    have hψH : ψ H4 = P := by
      dsimp only [H4, ψ]
      simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three]
      conv_rhs => rw [MvPolynomial.as_sum P]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp [mul_assoc]
    intro hH0
    rw [hH0, map_zero] at hψH
    exact hPne hψH.symm
  have hQ_ne : Q ≠ 0 := by
    intro hQ0; rw [hQ0, mul_zero] at hQ; exact hH_ne hQ
  -- Compare degree in X 2 using swap 0 2 followed by finSuccEquiv ℚ 3.
  let φ : MvPolynomial (Fin 4) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 3) ℚ) :=
    (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 4) 2)).trans (MvPolynomial.finSuccEquiv ℚ 3)
  have hφX : ∀ k : Fin 4, φ (X k) = MvPolynomial.finSuccEquiv ℚ 3 (X (Equiv.swap (0 : Fin 4) 2 k)) :=
    fun k => by simp only [φ, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  have hX2 : φ (X 2) = Polynomial.X := by
    rw [hφX 2, show (Equiv.swap (0 : Fin 4) 2) 2 = 0 by decide, MvPolynomial.finSuccEquiv_X_zero]
  have hX0 : φ (X 0) = Polynomial.C (X 1) := by
    rw [hφX 0, show (Equiv.swap (0 : Fin 4) 2) 0 = (1 : Fin 3).succ by decide, MvPolynomial.finSuccEquiv_X_succ]
  have hX1 : φ (X 1) = Polynomial.C (X 0) := by
    rw [hφX 1, show (Equiv.swap (0 : Fin 4) 2) 1 = (0 : Fin 3).succ by decide, MvPolynomial.finSuccEquiv_X_succ]
  have hX3 : φ (X 3) = Polynomial.C (X 2) := by
    rw [hφX 3, show (Equiv.swap (0 : Fin 4) 2) 3 = (2 : Fin 3).succ by decide, MvPolynomial.finSuccEquiv_X_succ]
  have hC : ∀ r : ℚ, φ (C r) = Polynomial.C (C r) := fun r => by
    have hc := φ.commutes r
    simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using hc
  have hφ_H_deg : (φ H4).natDegree = 0 := by
    have hconst : ∃ p : MvPolynomial (Fin 3) ℚ, φ H4 = Polynomial.C p := by
      have hterm : ∀ m ∈ P.support, ∃ p : MvPolynomial (Fin 3) ℚ,
          φ (C (P.coeff m) * X 0 ^ (m 0) * X 1 ^ (m 1) * X 3 ^ (e - (m 0 + m 1))) = Polynomial.C p := by
        intro m _
        refine ⟨C (P.coeff m) * X 1 ^ (m 0) * X 0 ^ (m 1) * X 2 ^ (e - (m 0 + m 1)), ?_⟩
        simp [map_mul, map_pow, hX0, hX1, hX3, hC]
      choose g hg using hterm
      refine ⟨∑ m ∈ P.support.attach, g m.1 m.2, ?_⟩
      simp only [H4, map_sum, ← Finset.sum_attach P.support]
      exact Finset.sum_congr rfl fun m _ => hg m.1 m.2
    rcases hconst with ⟨p, hp⟩
    rw [hp, Polynomial.natDegree_C]
  have hφ_f_deg : (φ (diagForm c d)).natDegree = d := by
    have hφf : φ (diagForm c d) =
        Polynomial.C (C (c 2)) * Polynomial.X ^ d +
          Polynomial.C (C (c 0) * X 1 ^ d + C (c 1) * X 0 ^ d + C (c 3) * X 2 ^ d) := by
      unfold diagForm
      rw [Fin.sum_univ_four]
      simp only [map_add, map_mul, map_pow, hX0, hX1, hX2, hX3, hC]
      ring
    rw [hφf, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul (MvPolynomial.C_ne_zero.mpr (hc 2)), Polynomial.natDegree_X_pow]
    · rw [Polynomial.natDegree_C,
        Polynomial.natDegree_C_mul (MvPolynomial.C_ne_zero.mpr (hc 2)), Polynomial.natDegree_X_pow]
      omega
  have hφ_f_ne : φ (diagForm c d) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hφ_f_deg; omega
  have hφ_Q_ne : φ Q ≠ 0 := by
    intro h0; exact hQ_ne (φ.injective (by simpa using h0))
  have hdeg_eq := congrArg Polynomial.natDegree (congrArg φ hQ)
  rw [hφ_H_deg, map_mul, Polynomial.natDegree_mul hφ_f_ne hφ_Q_ne, hφ_f_deg] at hdeg_eq
  omega

private noncomputable def restrictDerivationToIntermediateField {L : Type*} [Field L]
    [Algebra ℚ L] (K : IntermediateField ℚ L) (D : Derivation ℚ L L) :
    Derivation ℚ K L where
  toFun x := D x.1
  map_add' x y := D.map_add x.1 y.1
  map_smul' q x := by
    have hq_alg : ((algebraMap ℚ K q : K) : L) = algebraMap ℚ L q := by
      have h : (K.toSubring.subtype.comp (algebraMap ℚ K)) q = algebraMap ℚ L q := by
        rw [← Rat.cast_id q, map_ratCast, map_ratCast]
      simpa only [RingHom.comp_apply, Subring.coe_subtype] using h
    have hq : ((q • x : K) : L) = q • (x : L) := by
      rw [Algebra.smul_def, Algebra.smul_def, IntermediateField.coe_mul, hq_alg]
    change D ((q • x : K) : L) = q • D x.1
    rw [hq, D.map_smul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' x y := by
    change D (x.1 * y.1) = x.1 * D y.1 + y.1 * D x.1
    simp [smul_eq_mul]

private lemma topWedge_two_ne_zero_of_derivations {K L : Type*} [Field K] [Field L]
    [Algebra ℚ K] [Algebra ℚ L] [Algebra K L]
    (D₀ D₁ : Derivation ℚ K L) (x y : K)
    (hdet : D₀ x * D₁ y - D₁ x * D₀ y ≠ 0) :
    topWedge ℚ ![x, y] ≠ 0 := by
  let φ₀ : Ω[K⁄ℚ] →ₗ[K] L := D₀.liftKaehlerDifferential
  let φ₁ : Ω[K⁄ℚ] →ₗ[K] L := D₁.liftKaehlerDifferential
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  let A : AlternatingMap K Ω[K⁄ℚ] L (Fin 2) :=
    { toFun := fun v => φ₀ (v 0) * φ₁ (v 1) - φ₁ (v 0) * φ₀ (v 1)
      map_update_add' := fun v i a b => by
        rcases hfin2 i with rfl | rfl <;> simp [Function.update, map_add] <;> ring
      map_update_smul' := fun v i r a => by
        rcases hfin2 i with rfl | rfl <;> simp [Function.update, map_smul, Algebra.smul_def] <;> ring
      map_eq_zero_of_eq' := fun v i j hv hij => by
        rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
        · exact (hij rfl).elim
        · rw [hv]; ring
        · rw [hv]; ring
        · exact (hij rfl).elim }
  intro hzero
  have hev := congrArg (exteriorPower.alternatingMapLinearEquiv A) hzero
  rw [map_zero, topWedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at hev
  change φ₀ (D ℚ K x) * φ₁ (D ℚ K y) - φ₁ (D ℚ K x) * φ₀ (D ℚ K y) = 0 at hev
  simp only [φ₀, φ₁, Derivation.liftKaehlerDifferential_comp_D] at hev
  exact hdet hev

private lemma derivation_div_of_eq_zero {L : Type*} [Field L] [Algebra ℚ L]
    (D : Derivation ℚ L L) {a b : L} (hb : b ≠ 0) (hDb : D b = 0) :
    D (a / b) = D a / b := by
  have h1 := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, hDb, smul_zero, zero_add, smul_eq_mul] at h1
  rw [eq_div_iff hb, mul_comm]
  exact h1.symm

private lemma projVariety_topWedge_ne_zero_of_derivations (V : ProjVariety ℚ)
    {i₀ i₁ i₃ : Fin (V.M + 1)} (h3 : X i₃ ∉ V.ideal)
    (δ₀ δ₁ : Derivation ℚ (MvPolynomial (Fin (V.M + 1)) ℚ) (MvPolynomial (Fin (V.M + 1)) ℚ))
    (hkill₀ : ∀ x ∈ V.ideal, δ₀ x ∈ V.ideal) (hkill₁ : ∀ x ∈ V.ideal, δ₁ x ∈ V.ideal)
    (h03 : δ₀ (X i₃) = 0) (h13 : δ₁ (X i₃) = 0)
    (h01 : δ₀ (X i₁) = 0) (h10 : δ₁ (X i₀) = 0)
    (h00 : MvPolynomial.aeval V.coord (δ₀ (X i₀)) ≠ 0)
    (h11 : MvPolynomial.aeval V.coord (δ₁ (X i₁)) ≠ 0) :
    topWedge ℚ ![V.affineCoord h3 i₀, V.affineCoord h3 i₁] ≠ 0 := by
  have : V.ideal.IsPrime := V.isPrime
  have : IsDomain (MvPolynomial (Fin (V.M + 1)) ℚ ⧸ V.ideal) := Ideal.Quotient.isDomain V.ideal
  let D₀F : Derivation ℚ V.FracField V.FracField :=
    extendDerivationToFrac (descendDerivation V.ideal δ₀ hkill₀)
  let D₁F : Derivation ℚ V.FracField V.FracField :=
    extendDerivationToFrac (descendDerivation V.ideal δ₁ hkill₁)
  let D₀ : Derivation ℚ V.functionField V.FracField :=
    restrictDerivationToIntermediateField V.functionField D₀F
  let D₁ : Derivation ℚ V.functionField V.FracField :=
    restrictDerivationToIntermediateField V.functionField D₁F
  have hcoord : ∀ (δ : Derivation ℚ (MvPolynomial (Fin (V.M + 1)) ℚ) (MvPolynomial (Fin (V.M + 1)) ℚ))
      (hk : ∀ x ∈ V.ideal, δ x ∈ V.ideal) (j : Fin (V.M + 1)),
      extendDerivationToFrac (descendDerivation V.ideal δ hk) (V.coord j) =
        MvPolynomial.aeval V.coord (δ (X j)) := fun δ hk j => by
    rw [ProjVariety.coord, extendDerivationToFrac_algebraMap, descendDerivation_mk, aeval_coord_eq]
  have h3ne : V.coord i₃ ≠ 0 := by
    rw [ProjVariety.coord]
    intro h0
    have hinj := IsFractionRing.injective (MvPolynomial (Fin (V.M + 1)) ℚ ⧸ V.ideal) V.FracField
    have hq : Ideal.Quotient.mk V.ideal (X i₃) = 0 := hinj (by rw [map_zero]; exact h0)
    exact h3 (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have hD₀_3 : D₀F (V.coord i₃) = 0 := by
    dsimp only [D₀F]; rw [hcoord, h03, map_zero]
  have hD₁_3 : D₁F (V.coord i₃) = 0 := by
    dsimp only [D₁F]; rw [hcoord, h13, map_zero]
  have hD₀_x : D₀ (V.affineCoord h3 i₀) = MvPolynomial.aeval V.coord (δ₀ (X i₀)) / V.coord i₃ := by
    change D₀F (V.coord i₀ / V.coord i₃) = _
    rw [derivation_div_of_eq_zero D₀F h3ne hD₀_3]
    dsimp only [D₀F]; rw [hcoord]
  have hD₀_y : D₀ (V.affineCoord h3 i₁) = 0 := by
    change D₀F (V.coord i₁ / V.coord i₃) = 0
    rw [derivation_div_of_eq_zero D₀F h3ne hD₀_3]
    dsimp only [D₀F]; rw [hcoord, h01, map_zero, zero_div]
  have hD₁_x : D₁ (V.affineCoord h3 i₀) = 0 := by
    change D₁F (V.coord i₀ / V.coord i₃) = 0
    rw [derivation_div_of_eq_zero D₁F h3ne hD₁_3]
    dsimp only [D₁F]; rw [hcoord, h10, map_zero, zero_div]
  have hD₁_y : D₁ (V.affineCoord h3 i₁) = MvPolynomial.aeval V.coord (δ₁ (X i₁)) / V.coord i₃ := by
    change D₁F (V.coord i₁ / V.coord i₃) = _
    rw [derivation_div_of_eq_zero D₁F h3ne hD₁_3]
    dsimp only [D₁F]; rw [hcoord]
  refine topWedge_two_ne_zero_of_derivations D₀ D₁ (V.affineCoord h3 i₀) (V.affineCoord h3 i₁) ?_
  rw [hD₀_x, hD₁_y, hD₁_x, hD₀_y, mul_zero, sub_zero]
  exact mul_ne_zero (div_ne_zero h00 h3ne) (div_ne_zero h11 h3ne)

private lemma diagProjVariety_topWedge_ne_zero (c : Fin 4 → ℚ) (hc : ∀ i, c i ≠ 0)
    {d : ℕ} (hd : 2 ≤ d) :
    let V := diagProjVariety c hc hd
    let h3 := X_notMem_span_diagForm hc hd 3
    topWedge ℚ ![V.affineCoord h3 0, V.affineCoord h3 1] ≠ 0 := by
  intro V h3
  -- Build two ℚ-derivations δ₀, δ₁ on ℚ[X₀, X₁, X₂, X₃] killing diagForm c d.
  let δ₀ : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ) :=
    ((C (c 2) * X 2 ^ (d - 1) : MvPolynomial (Fin 4) ℚ)) • MvPolynomial.pderiv (R := ℚ) (0 : Fin 4) -
    ((C (c 0) * X 0 ^ (d - 1) : MvPolynomial (Fin 4) ℚ)) • MvPolynomial.pderiv (R := ℚ) (2 : Fin 4)
  let δ₁ : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ) :=
    ((C (c 2) * X 2 ^ (d - 1) : MvPolynomial (Fin 4) ℚ)) • MvPolynomial.pderiv (R := ℚ) (1 : Fin 4) -
    ((C (c 1) * X 1 ^ (d - 1) : MvPolynomial (Fin 4) ℚ)) • MvPolynomial.pderiv (R := ℚ) (2 : Fin 4)
  have hpderiv_diag : ∀ j : Fin 4,
      MvPolynomial.pderiv j (diagForm c d) = C (c j * (d : ℚ)) * X j ^ (d - 1) := by
    intro j
    unfold diagForm
    simp only [map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, smul_eq_mul, mul_one, nsmul_eq_mul, add_zero]
      rw [show (d : MvPolynomial (Fin 4) ℚ) = (C (d : ℚ) : MvPolynomial (Fin 4) ℚ) by
        exact (map_natCast (C : ℚ →+* MvPolynomial (Fin 4) ℚ) d).symm]
      simp only [map_mul]
      ring
    · intro k _ hkj; simp [hkj]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  have hδ₀f : δ₀ (diagForm c d) = 0 := by
    simp only [δ₀, sub_apply, smul_apply, smul_eq_mul, hpderiv_diag, map_mul]
    ring
  have hδ₁f : δ₁ (diagForm c d) = 0 := by
    simp only [δ₁, sub_apply, smul_apply, smul_eq_mul, hpderiv_diag, map_mul]
    ring
  have hkill : ∀ (δ : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ)),
      δ (diagForm c d) = 0 → ∀ x ∈ Ideal.span ({diagForm c d} : Set (MvPolynomial (Fin 4) ℚ)),
        δ x ∈ Ideal.span ({diagForm c d} : Set (MvPolynomial (Fin 4) ℚ)) := by
    intro δ hδf x hx
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [Derivation.leibniz, hδf, smul_zero, add_zero, smul_eq_mul]
    exact Ideal.mem_span_singleton.mpr ⟨δ g, rfl⟩
  have h03 : δ₀ (X 3) = 0 := by simp [δ₀, MvPolynomial.pderiv_X]
  have h13 : δ₁ (X 3) = 0 := by simp [δ₁, MvPolynomial.pderiv_X]
  have h01 : δ₀ (X 1) = 0 := by simp [δ₀, MvPolynomial.pderiv_X]
  have h10 : δ₁ (X 0) = 0 := by simp [δ₁, MvPolynomial.pderiv_X]
  have h00_eq : δ₀ (X 0) = C (c 2) * X 2 ^ (d - 1) := by simp [δ₀, MvPolynomial.pderiv_X]
  have h11_eq : δ₁ (X 1) = C (c 2) * X 2 ^ (d - 1) := by simp [δ₁, MvPolynomial.pderiv_X]
  have h2ne : V.coord 2 ≠ 0 := diagProjVariety_coord_ne_zero c hc hd 2
  have hval_ne : MvPolynomial.aeval V.coord
      ((C (c 2) * X (2 : Fin (V.M + 1)) ^ (d - 1) : MvPolynomial (Fin (V.M + 1)) ℚ)) ≠ 0 := by
    rw [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    exact mul_ne_zero ((map_ne_zero (algebraMap ℚ V.FracField)).mpr (hc 2)) (pow_ne_zero _ h2ne)
  exact projVariety_topWedge_ne_zero_of_derivations V h3 δ₀ δ₁
    (hkill δ₀ hδ₀f) (hkill δ₁ hδ₁f) h03 h13 h01 h10
    (fun h0 => hval_ne ((congrArg (MvPolynomial.aeval V.coord)
      (h00_eq : (δ₀ (X 0) : MvPolynomial (Fin (V.M + 1)) ℚ) =
        (C (c 2) * X (2 : Fin (V.M + 1)) ^ (d - 1) : MvPolynomial (Fin (V.M + 1)) ℚ))).symm.trans h0))
    (fun h0 => hval_ne ((congrArg (MvPolynomial.aeval V.coord)
      (h11_eq : (δ₁ (X 1) : MvPolynomial (Fin (V.M + 1)) ℚ) =
        (C (c 2) * X (2 : Fin (V.M + 1)) ^ (d - 1) : MvPolynomial (Fin (V.M + 1)) ℚ))).symm.trans h0))

/-! ### Wedge-product identities and regularity on every valuation ring -/

private noncomputable def wedge2 {K : Type*} [Field K] [Algebra ℚ K] (a b : K) :
    ⋀[K]^2 Ω[K⁄ℚ] :=
  topWedge ℚ ![a, b]

private lemma wedge2_self {K : Type*} [Field K] [Algebra ℚ K] (a : K) :
    wedge2 a a = 0 := by
  unfold wedge2 topWedge
  exact (exteriorPower.ιMulti K 2).map_eq_zero_of_eq (fun _ : Fin 2 => D ℚ K a)
    (i := 0) (j := 1) rfl (by decide)

private lemma wedge2_swap {K : Type*} [Field K] [Algebra ℚ K] (a b : K) :
    wedge2 b a = -wedge2 a b := by
  unfold wedge2 topWedge
  have h := (exteriorPower.ιMulti K 2).map_swap (fun i : Fin 2 => D ℚ K (![a, b] i))
    (by decide : (0 : Fin 2) ≠ 1)
  have hfun : (fun i : Fin 2 => D ℚ K (![a, b] i)) ∘ Equiv.swap (0 : Fin 2) 1 =
      fun i : Fin 2 => D ℚ K (![b, a] i) := by
    funext i
    fin_cases i <;> rfl
  rw [hfun] at h
  exact h

private lemma wedge2_add_left {K : Type*} [Field K] [Algebra ℚ K]
    (u v w : Ω[K⁄ℚ]) :
    exteriorPower.ιMulti K 2 ![u + v, w] =
      exteriorPower.ιMulti K 2 ![u, w] + exteriorPower.ιMulti K 2 ![v, w] := by
  have h := (exteriorPower.ιMulti K 2).map_update_add ![u, w] (0 : Fin 2) u v
  have h0 : Function.update ![u, w] (0 : Fin 2) (u + v) = ![u + v, w] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![u, w] (0 : Fin 2) u = ![u, w] := by
    funext i; fin_cases i <;> rfl
  have h2 : Function.update ![u, w] (0 : Fin 2) v = ![v, w] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1, h2] at h
  exact h

private lemma wedge2_add_right {K : Type*} [Field K] [Algebra ℚ K]
    (u v w : Ω[K⁄ℚ]) :
    exteriorPower.ιMulti K 2 ![u, v + w] =
      exteriorPower.ιMulti K 2 ![u, v] + exteriorPower.ιMulti K 2 ![u, w] := by
  have h := (exteriorPower.ιMulti K 2).map_update_add ![u, v] (1 : Fin 2) v w
  have h0 : Function.update ![u, v] (1 : Fin 2) (v + w) = ![u, v + w] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![u, v] (1 : Fin 2) v = ![u, v] := by
    funext i; fin_cases i <;> rfl
  have h2 : Function.update ![u, v] (1 : Fin 2) w = ![u, w] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1, h2] at h
  exact h

private lemma wedge2_smul_left {K : Type*} [Field K] [Algebra ℚ K]
    (r : K) (u v : Ω[K⁄ℚ]) :
    exteriorPower.ιMulti K 2 ![r • u, v] = r • exteriorPower.ιMulti K 2 ![u, v] := by
  have h := (exteriorPower.ιMulti K 2).map_update_smul ![u, v] (0 : Fin 2) r u
  have h0 : Function.update ![u, v] (0 : Fin 2) (r • u) = ![r • u, v] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![u, v] (0 : Fin 2) u = ![u, v] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1] at h
  exact h

private lemma wedge2_smul_right {K : Type*} [Field K] [Algebra ℚ K]
    (r : K) (u v : Ω[K⁄ℚ]) :
    exteriorPower.ιMulti K 2 ![u, r • v] = r • exteriorPower.ιMulti K 2 ![u, v] := by
  have h := (exteriorPower.ιMulti K 2).map_update_smul ![u, v] (1 : Fin 2) r v
  have h0 : Function.update ![u, v] (1 : Fin 2) (r • v) = ![u, r • v] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![u, v] (1 : Fin 2) v = ![u, v] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1] at h
  exact h

private lemma wedge2_eq_ιMulti {K : Type*} [Field K] [Algebra ℚ K] (a b : K) :
    wedge2 a b = exteriorPower.ιMulti K 2 ![D ℚ K a, D ℚ K b] := by
  unfold wedge2 topWedge
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma wedge2_one_left {K : Type*} [Field K] [Algebra ℚ K] (a : K) :
    wedge2 (1 : K) a = 0 := by
  rw [wedge2_eq_ιMulti, Derivation.map_one_eq_zero, ← zero_smul K (D ℚ K a), wedge2_smul_left,
    zero_smul]

private lemma wedge2_one_right {K : Type*} [Field K] [Algebra ℚ K] (a : K) :
    wedge2 a (1 : K) = 0 := by
  rw [wedge2_swap, wedge2_one_left, neg_zero]

private lemma D_div {K : Type*} [Field K] [Algebra ℚ K] (a s : K) (hs : s ≠ 0) :
    D ℚ K (a / s) = (1 / s) • D ℚ K a + (-a / s ^ 2) • D ℚ K s := by
  have h1 := (D ℚ K).leibniz (a / s) s
  rw [div_mul_cancel₀ a hs, add_comm] at h1
  have h2 : s • D ℚ K (a / s) = D ℚ K a + (- (a / s)) • D ℚ K s := by
    rw [neg_smul]
    exact eq_add_neg_of_add_eq h1.symm
  have h3 := congrArg (fun v : Ω[K⁄ℚ] => (1 / s) • v) h2
  rw [smul_smul, one_div_mul_cancel hs, one_smul, smul_add, smul_smul] at h3
  rw [h3]
  congr 2
  field_simp [hs]

private lemma wedge2_div {K : Type*} [Field K] [Algebra ℚ K] (a b s : K) (hs : s ≠ 0) :
    wedge2 (a / s) (b / s) =
      (1 / s ^ 3) • (s • wedge2 a b + b • wedge2 s a + a • wedge2 b s) := by
  rw [wedge2_eq_ιMulti, D_div a s hs, D_div b s hs, wedge2_add_left, wedge2_add_right,
    wedge2_add_right, wedge2_smul_left, wedge2_smul_right, wedge2_smul_left, wedge2_smul_right,
    wedge2_smul_left, wedge2_smul_right, wedge2_smul_left, wedge2_smul_right]
  have hss : exteriorPower.ιMulti K 2 ![D ℚ K s, D ℚ K s] = 0 := by
    simpa [wedge2_eq_ιMulti] using wedge2_self s
  rw [hss, smul_zero, smul_zero, add_zero]
  rw [← wedge2_eq_ιMulti, ← wedge2_eq_ιMulti, ← wedge2_eq_ιMulti]
  have hba : wedge2 a s = -wedge2 s a := by rw [wedge2_swap]
  have hsb : wedge2 s b = -wedge2 b s := by rw [wedge2_swap]
  rw [hba, hsb, smul_neg, smul_neg, smul_neg, smul_neg]
  simp only [smul_add, smul_smul]
  have h1 : (1 / s) * (1 / s) = (1 / s ^ 3) * s := by field_simp [hs]
  have h2 : -((1 / s) * (-b / s ^ 2)) = (1 / s ^ 3) * b := by field_simp [hs]
  have h3 : -((-a / s ^ 2) * (1 / s)) = (1 / s ^ 3) * a := by field_simp [hs]
  rw [← neg_smul, ← neg_smul, h1, h2, h3]

private lemma isRegularOn_of_wedge2_eq {K : Type*} [Field K] [Algebra ℚ K]
    {S : Set K} {f a b c u v : K} (hc : c ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (heq : f • wedge2 a b = c • wedge2 u v) :
    IsRegularOn S
      (f • PiTensorProduct.tprod K (fun _ : Fin 1 => topWedge ℚ ![a, b]) : PluriForm ℚ K 2 1) := by
  refine ⟨1, fun _ => c, fun _ _ => ![u, v], fun _ => hc, fun _ _ i => by fin_cases i <;> assumption, ?_⟩
  let e : PluriForm ℚ K 2 1 ≃ₗ[K] (⋀[K]^2 Ω[K⁄ℚ]) := PiTensorProduct.subsingletonEquiv (0 : Fin 1)
  let L : (⋀[K]^2 Ω[K⁄ℚ]) →ₗ[K] PluriForm ℚ K 2 1 := e.symm.toLinearMap
  have hL : ∀ w : ⋀[K]^2 Ω[K⁄ℚ],
      (PiTensorProduct.tprod K (fun _ : Fin 1 => w) : PluriForm ℚ K 2 1) = L w := by
    intro w
    apply e.injective
    simp [e, L]
  simp only [Finset.univ_unique, Finset.sum_singleton, hL, ← map_smul]
  exact congrArg L heq

/-- Chart-by-chart valuation regularity of `(w_a / z^(d-1)) dx ∧ dy` for any diagonal surface
`∑ c_t w_t^d = 0` (`d ≥ 5`, `w = ![x, y, z, 1]`) over an abstract field `K / ℚ`. -/
private lemma diag_chart_regular {K : Type*} [Field K] [Algebra ℚ K]
    {c : Fin 4 → ℚ} (hc : ∀ i, c i ≠ 0) {d : ℕ} (hd : 5 ≤ d)
    {x y z : K} (hx_ne : x ≠ 0) (hy_ne : y ≠ 0) (hz_ne : z ≠ 0)
    (hrel : algebraMap ℚ K (c 0) * x ^ d + algebraMap ℚ K (c 1) * y ^ d +
      algebraMap ℚ K (c 2) * z ^ d + algebraMap ℚ K (c 3) = 0)
    (O : ValuationSubring K) (hO : O.IsOver ℚ) (a : Fin 4) :
    IsRegularOn O (((![x, y, z, (1 : K)] a) / z ^ (d - 1)) •
      (PiTensorProduct.tprod K fun _ : Fin 1 => topWedge ℚ ![x, y] : PluriForm ℚ K 2 1)) := by
  let w : Fin 4 → K := ![x, y, z, 1]
  have hw_ne : ∀ t : Fin 4, w t ≠ 0 := fun t => by
    fin_cases t
    · exact hx_ne
    · exact hy_ne
    · exact hz_ne
    · exact one_ne_zero
  have hw_sum : ∑ t : Fin 4, algebraMap ℚ K (c t) * w t ^ d = 0 := by
    rw [Fin.sum_univ_four]
    simpa [w, one_pow, mul_one] using hrel
  -- Pick i maximizing O.valuation (w i).
  obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun t => O.valuation (w t)) Finset.univ_nonempty
  clear hi_mem
  let u : Fin 4 → K := fun t => w t / w i
  have hu_mem : ∀ t : Fin 4, u t ∈ O := fun t => by
    rw [← O.valuation_le_one_iff]
    have hwi_pos : 0 < O.valuation (w i) := zero_lt_iff.mpr ((map_ne_zero _).mpr (hw_ne i))
    rw [map_div₀]
    exact div_le_one_of_le₀ (hi_max t (Finset.mem_univ t)) hwi_pos.le
  have hu_ne : ∀ t : Fin 4, u t ≠ 0 := fun t => div_ne_zero (hw_ne t) (hw_ne i)
  have hui : u i = 1 := div_self (hw_ne i)
  have hu_sum : ∑ t : Fin 4, algebraMap ℚ K (c t) * u t ^ d = 0 := by
    have hdiv := congrArg (fun r => r / w i ^ d) hw_sum
    simp only [zero_div, Finset.sum_div, mul_div_assoc, ← div_pow] at hdiv
    exact hdiv
  -- Find j ≠ i with O.valuation (u j) = 1 (hence (u j)⁻¹ ∈ O).
  have hex_j : ∃ j : Fin 4, j ≠ i ∧ (u j)⁻¹ ∈ O := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ t : Fin 4, t ≠ i → O.valuation (algebraMap ℚ K (c t) * u t ^ d) < 1 := by
      intro t hti
      have hnot_inv : (u t)⁻¹ ∉ O := hnone t hti
      have hut_lt : O.valuation (u t) < 1 := by
        rw [← O.valuation_le_one_iff, map_inv₀] at hnot_inv
        have hpos : 0 < O.valuation (u t) := zero_lt_iff.mpr ((map_ne_zero _).mpr (hu_ne t))
        exact (one_lt_inv_iff₀.mp (lt_of_not_ge hnot_inv)).2
      have hc_val : O.valuation (algebraMap ℚ K (c t)) = 1 := by
        apply le_antisymm
        · exact (O.valuation_le_one_iff _).mpr (hO (c t))
        · have hinv : (algebraMap ℚ K (c t))⁻¹ ∈ O := by
            simpa [map_inv₀] using hO (c t)⁻¹
          have hle := (O.valuation_le_one_iff _).mpr hinv
          rw [map_inv₀] at hle
          have hpos : 0 < O.valuation (algebraMap ℚ K (c t)) :=
            zero_lt_iff.mpr ((map_ne_zero _).mpr ((map_ne_zero _).mpr (hc t)))
          exact (inv_le_one_iff₀.mp hle).resolve_left (not_le.mpr hpos)
      rw [map_mul, hc_val, one_mul, map_pow]
      exact pow_lt_one₀ zero_le hut_lt (by omega)
    have hsum_lt : O.valuation (∑ t ∈ Finset.univ.erase i,
        algebraMap ℚ K (c t) * u t ^ d) < 1 := by
      have hlt_all : ∀ t ∈ Finset.univ.erase i,
          O.valuation (algebraMap ℚ K (c t) * u t ^ d) < 1 := fun t ht =>
        hlt t (Finset.mem_erase.mp ht).1
      have hstrict : ∀ s : Finset (Fin 4),
          (∀ t ∈ s, O.valuation (algebraMap ℚ K (c t) * u t ^ d) < 1) →
          O.valuation (∑ t ∈ s, algebraMap ℚ K (c t) * u t ^ d) < 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert b s hbs ih =>
          intro hall
          rw [Finset.sum_insert hbs]
          exact lt_of_le_of_lt (O.valuation.map_add _ _)
            (max_lt (hall b (Finset.mem_insert_self b s))
              (ih fun t ht => hall t (Finset.mem_insert_of_mem ht)))
      exact hstrict _ hlt_all
    have hsum_eq : ∑ t ∈ Finset.univ.erase i, algebraMap ℚ K (c t) * u t ^ d =
        -(algebraMap ℚ K (c i)) := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun t => algebraMap ℚ K (c t) * u t ^ d) (Finset.mem_univ i)
      rw [hu_sum, hui, one_pow, mul_one] at hsplit
      exact eq_neg_of_add_eq_zero_right hsplit
    rw [hsum_eq, Valuation.map_neg] at hsum_lt
    have hci_val : O.valuation (algebraMap ℚ K (c i)) = 1 := by
      apply le_antisymm
      · exact (O.valuation_le_one_iff _).mpr (hO (c i))
      · have hinv : (algebraMap ℚ K (c i))⁻¹ ∈ O := by
          simpa [map_inv₀] using hO (c i)⁻¹
        have hle := (O.valuation_le_one_iff _).mpr hinv
        rw [map_inv₀] at hle
        have hpos : 0 < O.valuation (algebraMap ℚ K (c i)) :=
          zero_lt_iff.mpr ((map_ne_zero _).mpr ((map_ne_zero _).mpr (hc i)))
        exact (inv_le_one_iff₀.mp hle).resolve_left (not_le.mpr hpos)
    rw [hci_val] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  obtain ⟨j, hji, huj_inv⟩ := hex_j
  -- Differentiate ∑ c_t u_t^d = 0 to get ∑ c_t u_t^(d-1) D(u_t) = 0.
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hDsum : ∑ t : Fin 4, (algebraMap ℚ K (c t) * u t ^ (d - 1)) • D ℚ K (u t) = 0 := by
    have hd0 : ((d : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h0 : ((d : ℕ) : K) • ∑ t : Fin 4, (algebraMap ℚ K (c t) * u t ^ (d - 1)) • D ℚ K (u t) = 0 := by
      have hderiv := congrArg (D ℚ K) hu_sum
      rw [map_zero, map_sum] at hderiv
      rw [Finset.smul_sum, ← hderiv]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
        Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    exact (smul_eq_zero.mp h0).resolve_left hd0
  -- Express w_a / z^(d-1) • wedge2 x y in u-coordinates.
  have hω_u : (w a / z ^ (d - 1)) • wedge2 x y =
      (u a * u 3 ^ (d - 5) / u 2 ^ (d - 1)) •
        (u 3 • wedge2 (u 0) (u 1) + u 1 • wedge2 (u 3) (u 0) + u 0 • wedge2 (u 1) (u 3)) := by
    have hwa_eq : ∀ t : Fin 4, w t = u t / u 3 := fun t => by
      dsimp only [u]
      rw [div_div_div_cancel_right₀ (hw_ne i)]
      change w t = w t / 1
      rw [div_one]
    have hx_eq : x = u 0 / u 3 := hwa_eq 0
    have hy_eq : y = u 1 / u 3 := hwa_eq 1
    have hz_eq : z = u 2 / u 3 := hwa_eq 2
    rw [hx_eq, hy_eq, hz_eq, hwa_eq a, wedge2_div (u 0) (u 1) (u 3) (hu_ne 3), smul_smul]
    congr 1
    have hd5 : d - 1 = (d - 5) + 4 := by omega
    rw [hd5, div_pow, pow_add]
    field_simp [hu_ne 2, hu_ne 3]
    ring
  -- Helper: eliminate D (u j) from wedge2 (u r) (u j) when u i = 1.
  have hElim : ∀ (r s : Fin 4), r ≠ i → s ≠ i → r ≠ j → s ≠ j → r ≠ s →
      wedge2 (u r) (u j) =
        (-(algebraMap ℚ K (c s) / algebraMap ℚ K (c j)) *
          (u s ^ (d - 1) / u j ^ (d - 1))) • wedge2 (u r) (u s) := by
    intro r s hri hsi hrj hsj hrs
    have hci_ne : algebraMap ℚ K (c j) ≠ 0 := (map_ne_zero _).mpr (hc j)
    have hcoeff_ne : algebraMap ℚ K (c j) * u j ^ (d - 1) ≠ 0 :=
      mul_ne_zero hci_ne (pow_ne_zero _ (hu_ne j))
    have h4 : (algebraMap ℚ K (c j) * u j ^ (d - 1)) • D ℚ K (u j) +
        (algebraMap ℚ K (c r) * u r ^ (d - 1)) • D ℚ K (u r) +
        (algebraMap ℚ K (c s) * u s ^ (d - 1)) • D ℚ K (u s) = 0 := by
      have hnr : r ∉ ({s} : Finset (Fin 4)) := by simp [hrs]
      have hnj : j ∉ ({r, s} : Finset (Fin 4)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hrj.symm, hsj.symm⟩
      have hni : i ∉ ({j, r, s} : Finset (Fin 4)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hji.symm, hri.symm, hsi.symm⟩
      have huniv : ({i, j, r, s} : Finset (Fin 4)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem hni, Finset.card_insert_of_notMem hnj,
          Finset.card_insert_of_notMem hnr, Finset.card_singleton]
        rfl
      rw [← huniv, Finset.sum_insert hni, Finset.sum_insert hnj, Finset.sum_insert hnr,
        Finset.sum_singleton] at hDsum
      rw [hui, Derivation.map_one_eq_zero, smul_zero, zero_add] at hDsum
      simpa [add_assoc] using hDsum
    have hDj : D ℚ K (u j) =
        (-(algebraMap ℚ K (c r) / algebraMap ℚ K (c j)) * (u r ^ (d - 1) / u j ^ (d - 1))) • D ℚ K (u r) +
        (-(algebraMap ℚ K (c s) / algebraMap ℚ K (c j)) * (u s ^ (d - 1) / u j ^ (d - 1))) • D ℚ K (u s) := by
      have hneg : (algebraMap ℚ K (c j) * u j ^ (d - 1)) • D ℚ K (u j) =
          -((algebraMap ℚ K (c r) * u r ^ (d - 1)) • D ℚ K (u r) +
            (algebraMap ℚ K (c s) * u s ^ (d - 1)) • D ℚ K (u s)) :=
        eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using h4)
      have hscale := congrArg (fun v : Ω[K⁄ℚ] => (algebraMap ℚ K (c j) * u j ^ (d - 1))⁻¹ • v) hneg
      rw [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul, smul_neg, smul_add, neg_add,
        smul_smul, smul_smul, ← neg_smul, ← neg_smul] at hscale
      rw [hscale]
      congr 2 <;> field_simp [hci_ne, hu_ne j]
    rw [wedge2_eq_ιMulti, hDj, wedge2_add_right, wedge2_smul_right, wedge2_smul_right,
      ← wedge2_eq_ιMulti, ← wedge2_eq_ιMulti, wedge2_self, smul_zero, zero_add]
  have hc_div_mem : ∀ p q : Fin 4, algebraMap ℚ K (c p) / algebraMap ℚ K (c q) ∈ O := fun p q => by
    simpa [map_div₀] using hO (c p / c q)
  have hcoeff_pow : ∀ (e : ℕ), (u j)⁻¹ ^ e ∈ O := fun e => pow_mem huj_inv e
  have hmem_pow : ∀ (t : Fin 4) (e : ℕ), u t ^ e ∈ O := fun t e => pow_mem (hu_mem t) e
  have hc_ne : ∀ t : Fin 4, algebraMap ℚ K (c t) ≠ 0 := fun t => (map_ne_zero _).mpr (hc t)
  have hchart2 : ∀ (A B C D_ x₁ x₂ x₃ P₁ P₂ U : K), A ≠ 0 → U ≠ 0 →
      A * U * x₁ + B * P₁ * x₂ + C * P₂ * x₃ = -D_ →
      -(x₃ * (-(C / A) * (P₂ / U))) + -(x₂ * (-(B / A) * (P₁ / U))) + x₁ = -(D_ / A) * U⁻¹ := by
    intro A B C D_ x₁ x₂ x₃ P₁ P₂ U hA hU hsum
    apply mul_right_cancel₀ (mul_ne_zero hA hU)
    simp only [div_eq_mul_inv]
    have h1 : A⁻¹ * A = 1 := inv_mul_cancel₀ hA
    have h2 : U⁻¹ * U = 1 := inv_mul_cancel₀ hU
    linear_combination hsum + (C * x₃ * P₂ * U⁻¹ * U) * h1 + (C * x₃ * P₂) * h2 +
      (B * x₂ * P₁ * U⁻¹ * U) * h1 + (B * x₂ * P₁) * h2 +
      (D_ * U⁻¹ * U) * h1 + D_ * h2
  have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hfin4 i with rfl | rfl | rfl | rfl <;> rcases hfin4 j with rfl | rfl | rfl | rfl
  · exact (hji rfl).elim
  · refine isRegularOn_of_wedge2_eq (c := -(algebraMap ℚ K (c 2) / algebraMap ℚ K (c 1)) *
        u a * u 3 ^ (d - 5) * (u 1)⁻¹ ^ (d - 1))
      (O.mul_mem _ _ (O.mul_mem _ _ (O.mul_mem _ _ (neg_mem (hc_div_mem 2 1)) (hu_mem a))
        (hmem_pow 3 (d - 5))) (hcoeff_pow (d - 1))) (hu_mem 2) (hu_mem 3) ?_
    rw [hω_u, hui, wedge2_one_left, wedge2_one_right, smul_zero, smul_zero, add_zero, zero_add,
      one_smul, wedge2_swap (u 3) (u 1),
      hElim 3 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      wedge2_swap (u 2) (u 3)]
    simp only [smul_neg, neg_neg, smul_smul]
    congr 1; simp only [inv_pow]; field_simp [hc_ne 1, hu_ne 1, hu_ne 2]
  · refine isRegularOn_of_wedge2_eq (c := u a * u 3 ^ (d - 5) * (u 2)⁻¹ ^ (d - 1))
      (O.mul_mem _ _ (O.mul_mem _ _ (hu_mem a) (hmem_pow 3 (d - 5))) (hcoeff_pow (d - 1)))
      (hu_mem 1) (hu_mem 3) ?_
    rw [hω_u, hui, wedge2_one_left, wedge2_one_right, smul_zero, smul_zero, add_zero, zero_add,
      one_smul]
    congr 1; simp only [inv_pow]; field_simp [hu_ne 2]
  · refine isRegularOn_of_wedge2_eq (c := -(algebraMap ℚ K (c 2) / algebraMap ℚ K (c 3)) *
        u a * (u 3)⁻¹ ^ 4)
      (O.mul_mem _ _ (O.mul_mem _ _ (neg_mem (hc_div_mem 2 3)) (hu_mem a)) (hcoeff_pow 4))
      (hu_mem 1) (hu_mem 2) ?_
    rw [hω_u, hui, wedge2_one_left, wedge2_one_right, smul_zero, smul_zero, add_zero, zero_add,
      one_smul, hElim 1 2 (by decide) (by decide) (by decide) (by decide) (by decide), smul_smul]
    congr 1
    have hd5 : d - 1 = (d - 5) + 4 := by omega
    rw [hd5, inv_pow, pow_add]
    field_simp [hc_ne 3, hu_ne 2, hu_ne 3]
    ring
  · refine isRegularOn_of_wedge2_eq (c := (algebraMap ℚ K (c 2) / algebraMap ℚ K (c 0)) *
        u a * u 3 ^ (d - 5) * (u 0)⁻¹ ^ (d - 1))
      (O.mul_mem _ _ (O.mul_mem _ _ (O.mul_mem _ _ (hc_div_mem 2 0) (hu_mem a))
        (hmem_pow 3 (d - 5))) (hcoeff_pow (d - 1))) (hu_mem 2) (hu_mem 3) ?_
    rw [hω_u, hui, wedge2_one_right, wedge2_one_left, smul_zero, smul_zero, zero_add, add_zero,
      one_smul, hElim 3 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      wedge2_swap (u 2) (u 3), smul_neg, smul_neg, ← neg_smul, smul_smul]
    congr 1; simp only [inv_pow]; field_simp [hc_ne 0, hu_ne 0, hu_ne 2]
  · exact (hji rfl).elim
  · refine isRegularOn_of_wedge2_eq (c := u a * u 3 ^ (d - 5) * (u 2)⁻¹ ^ (d - 1))
      (O.mul_mem _ _ (O.mul_mem _ _ (hu_mem a) (hmem_pow 3 (d - 5))) (hcoeff_pow (d - 1)))
      (hu_mem 3) (hu_mem 0) ?_
    rw [hω_u, hui, wedge2_one_right, wedge2_one_left, smul_zero, smul_zero, zero_add, add_zero,
      one_smul]
    congr 1; simp only [inv_pow]; field_simp [hu_ne 2]
  · refine isRegularOn_of_wedge2_eq (c := (algebraMap ℚ K (c 2) / algebraMap ℚ K (c 3)) *
        u a * (u 3)⁻¹ ^ 4)
      (O.mul_mem _ _ (O.mul_mem _ _ (hc_div_mem 2 3) (hu_mem a)) (hcoeff_pow 4))
      (hu_mem 0) (hu_mem 2) ?_
    rw [hω_u, hui, wedge2_one_right, wedge2_one_left, smul_zero, smul_zero, zero_add, add_zero,
      one_smul, wedge2_swap (u 0) (u 3),
      hElim 0 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      smul_neg, ← neg_smul, smul_smul]
    congr 1
    have hd5 : d - 1 = (d - 5) + 4 := by omega
    rw [hd5, inv_pow, pow_add]
    field_simp [hc_ne 3, hu_ne 2, hu_ne 3]
    ring
  · refine isRegularOn_of_wedge2_eq (c := -(algebraMap ℚ K (c 2) / algebraMap ℚ K (c 0)) *
        u a * u 3 ^ (d - 5) * (u 0)⁻¹ ^ (d - 1))
      (O.mul_mem _ _ (O.mul_mem _ _ (O.mul_mem _ _ (neg_mem (hc_div_mem 2 0)) (hu_mem a))
        (hmem_pow 3 (d - 5))) (hcoeff_pow (d - 1))) (hu_mem 1) (hu_mem 3) ?_
    have hu2_sum : algebraMap ℚ K (c 0) * u 0 ^ d + algebraMap ℚ K (c 1) * u 1 ^ d +
        algebraMap ℚ K (c 3) * u 3 ^ d = -algebraMap ℚ K (c 2) := by
      rw [Fin.sum_univ_four, hui, one_pow, mul_one] at hu_sum
      linear_combination hu_sum
    rw [hω_u, hui, one_pow, div_one,
      wedge2_swap (u 1) (u 0), hElim 1 3 (by decide) (by decide) (by decide) (by decide) (by decide),
      hElim 3 1 (by decide) (by decide) (by decide) (by decide) (by decide),
      wedge2_swap (u 1) (u 3)]
    simp only [smul_neg, smul_smul, ← neg_smul, ← add_smul]
    congr 1
    have hd1 : d = (d - 1) + 1 := by omega
    have hupow : ∀ t : Fin 4, u t ^ d = u t ^ (d - 1) * u t := fun t => by
      conv_lhs => rw [hd1, pow_succ]
    have hsum_d : algebraMap ℚ K (c 0) * u 0 ^ (d - 1) * u 0 +
        algebraMap ℚ K (c 1) * u 1 ^ (d - 1) * u 1 +
        algebraMap ℚ K (c 3) * u 3 ^ (d - 1) * u 3 = -algebraMap ℚ K (c 2) := by
      rw [hupow 0, hupow 1, hupow 3] at hu2_sum
      linear_combination hu2_sum
    have hmid := hchart2 (algebraMap ℚ K (c 0)) (algebraMap ℚ K (c 1)) (algebraMap ℚ K (c 3))
      (algebraMap ℚ K (c 2)) (u 0) (u 1) (u 3) (u 1 ^ (d - 1)) (u 3 ^ (d - 1)) (u 0 ^ (d - 1))
      (hc_ne 0) (pow_ne_zero _ (hu_ne 0)) hsum_d
    rw [inv_pow]
    linear_combination (u a * u 3 ^ (d - 5)) * hmid
  · refine isRegularOn_of_wedge2_eq (c := -(algebraMap ℚ K (c 2) / algebraMap ℚ K (c 1)) *
        u a * u 3 ^ (d - 5) * (u 1)⁻¹ ^ (d - 1))
      (O.mul_mem _ _ (O.mul_mem _ _ (O.mul_mem _ _ (neg_mem (hc_div_mem 2 1)) (hu_mem a))
        (hmem_pow 3 (d - 5))) (hcoeff_pow (d - 1))) (hu_mem 3) (hu_mem 0) ?_
    have hu2_sum : algebraMap ℚ K (c 0) * u 0 ^ d + algebraMap ℚ K (c 1) * u 1 ^ d +
        algebraMap ℚ K (c 3) * u 3 ^ d = -algebraMap ℚ K (c 2) := by
      rw [Fin.sum_univ_four, hui, one_pow, mul_one] at hu_sum
      linear_combination hu_sum
    rw [hω_u, hui, one_pow, div_one,
      hElim 0 3 (by decide) (by decide) (by decide) (by decide) (by decide),
      wedge2_swap (u 3) (u 1),
      hElim 3 0 (by decide) (by decide) (by decide) (by decide) (by decide),
      wedge2_swap (u 3) (u 0)]
    simp only [smul_neg, smul_smul, ← neg_smul, ← add_smul]
    congr 1
    have hd1 : d = (d - 1) + 1 := by omega
    have hupow : ∀ t : Fin 4, u t ^ d = u t ^ (d - 1) * u t := fun t => by
      conv_lhs => rw [hd1, pow_succ]
    have hsum_d : algebraMap ℚ K (c 1) * u 1 ^ (d - 1) * u 1 +
        algebraMap ℚ K (c 0) * u 0 ^ (d - 1) * u 0 +
        algebraMap ℚ K (c 3) * u 3 ^ (d - 1) * u 3 = -algebraMap ℚ K (c 2) := by
      rw [hupow 0, hupow 1, hupow 3] at hu2_sum
      linear_combination hu2_sum
    have hmid := hchart2 (algebraMap ℚ K (c 1)) (algebraMap ℚ K (c 0)) (algebraMap ℚ K (c 3))
      (algebraMap ℚ K (c 2)) (u 1) (u 0) (u 3) (u 0 ^ (d - 1)) (u 3 ^ (d - 1)) (u 1 ^ (d - 1))
      (hc_ne 1) (pow_ne_zero _ (hu_ne 1)) hsum_d
    rw [inv_pow]
    linear_combination (u a * u 3 ^ (d - 5)) * hmid
  · exact (hji rfl).elim
  · refine isRegularOn_of_wedge2_eq (c := -(algebraMap ℚ K (c 2) / algebraMap ℚ K (c 3)) *
        u a * (u 3)⁻¹ ^ 4)
      (O.mul_mem _ _ (O.mul_mem _ _ (neg_mem (hc_div_mem 2 3)) (hu_mem a)) (hcoeff_pow 4))
      (hu_mem 0) (hu_mem 1) ?_
    have hu2_sum : algebraMap ℚ K (c 0) * u 0 ^ d + algebraMap ℚ K (c 1) * u 1 ^ d +
        algebraMap ℚ K (c 3) * u 3 ^ d = -algebraMap ℚ K (c 2) := by
      rw [Fin.sum_univ_four, hui, one_pow, mul_one] at hu_sum
      linear_combination hu_sum
    rw [hω_u, hui, one_pow, div_one,
      wedge2_swap (u 0) (u 3),
      hElim 0 1 (by decide) (by decide) (by decide) (by decide) (by decide),
      hElim 1 0 (by decide) (by decide) (by decide) (by decide) (by decide),
      wedge2_swap (u 0) (u 1)]
    simp only [smul_neg, smul_smul, ← neg_smul, ← add_smul]
    congr 1
    have hd1 : d = (d - 1) + 1 := by omega
    have hupow : ∀ t : Fin 4, u t ^ d = u t ^ (d - 1) * u t := fun t => by
      conv_lhs => rw [hd1, pow_succ]
    have hsum_d : algebraMap ℚ K (c 3) * u 3 ^ (d - 1) * u 3 +
        algebraMap ℚ K (c 0) * u 0 ^ (d - 1) * u 0 +
        algebraMap ℚ K (c 1) * u 1 ^ (d - 1) * u 1 = -algebraMap ℚ K (c 2) := by
      rw [hupow 0, hupow 1, hupow 3] at hu2_sum
      linear_combination hu2_sum
    have hmid := hchart2 (algebraMap ℚ K (c 3)) (algebraMap ℚ K (c 0)) (algebraMap ℚ K (c 1))
      (algebraMap ℚ K (c 2)) (u 3) (u 0) (u 1) (u 0 ^ (d - 1)) (u 1 ^ (d - 1)) (u 3 ^ (d - 1))
      (hc_ne 3) (pow_ne_zero _ (hu_ne 3)) hsum_d
    have hpow3 : u 3 ^ (d - 5) * (u 3 ^ (d - 1))⁻¹ = (u 3)⁻¹ ^ 4 := by
      have hd5 : d - 1 = (d - 5) + 4 := by omega
      rw [hd5, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hu_ne 3)),
        one_mul, inv_pow]
    linear_combination (u a * u 3 ^ (d - 5)) * hmid -
      ((algebraMap ℚ K (c 2) / algebraMap ℚ K (c 3)) * u a) * hpow3
  · refine isRegularOn_of_wedge2_eq (c := (algebraMap ℚ K (c 2) / algebraMap ℚ K (c 0)) *
        u a * (u 0)⁻¹ ^ (d - 1))
      (O.mul_mem _ _ (O.mul_mem _ _ (hc_div_mem 2 0) (hu_mem a)) (hcoeff_pow (d - 1)))
      (hu_mem 1) (hu_mem 2) ?_
    rw [hω_u, hui, one_pow, mul_one, one_smul, wedge2_one_left, wedge2_one_right,
      smul_zero, smul_zero, add_zero, add_zero, wedge2_swap (u 1) (u 0),
      hElim 1 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      smul_neg, ← neg_smul, smul_smul]
    congr 1; simp only [inv_pow]; field_simp [hc_ne 0, hu_ne 0, hu_ne 2]
  · refine isRegularOn_of_wedge2_eq (c := -(algebraMap ℚ K (c 2) / algebraMap ℚ K (c 1)) *
        u a * (u 1)⁻¹ ^ (d - 1))
      (O.mul_mem _ _ (O.mul_mem _ _ (neg_mem (hc_div_mem 2 1)) (hu_mem a)) (hcoeff_pow (d - 1)))
      (hu_mem 0) (hu_mem 2) ?_
    rw [hω_u, hui, one_pow, mul_one, one_smul, wedge2_one_left, wedge2_one_right,
      smul_zero, smul_zero, add_zero, add_zero,
      hElim 0 2 (by decide) (by decide) (by decide) (by decide) (by decide), smul_smul]
    congr 1; simp only [inv_pow]; field_simp [hc_ne 1, hu_ne 1, hu_ne 2]
  · refine isRegularOn_of_wedge2_eq (c := u a * (u 2)⁻¹ ^ (d - 1))
      (O.mul_mem _ _ (hu_mem a) (hcoeff_pow (d - 1))) (hu_mem 0) (hu_mem 1) ?_
    rw [hω_u, hui, one_pow, mul_one, one_smul, wedge2_one_left, wedge2_one_right,
      smul_zero, smul_zero, add_zero, add_zero]
    congr 1; simp only [inv_pow]; field_simp [hu_ne 2]
  · exact (hji rfl).elim

/-- Abstract transcendence-basis helper: if `![x, y]` is algebraically independent over `ℚ`,
`ℚ⟮x, y, z⟯ = ⊤`, and `∑ c_i w_i^d = 0` (`c 2 ≠ 0`, `d ≥ 1`), then `![x, y]` is a
transcendence basis of `K / ℚ`. -/
private lemma diag_transcendenceBasis {K : Type*} [Field K] [Algebra ℚ K]
    {c : Fin 4 → ℚ} (hc2 : c 2 ≠ 0) {d : ℕ} (hd : 1 ≤ d)
    {x y z : K}
    (hindep : AlgebraicIndependent ℚ ![x, y])
    (hgen : IntermediateField.adjoin ℚ ({x, y, z} : Set K) = ⊤)
    (hrel : algebraMap ℚ K (c 0) * x ^ d + algebraMap ℚ K (c 1) * y ^ d +
      algebraMap ℚ K (c 2) * z ^ d + algebraMap ℚ K (c 3) = 0) :
    IsTranscendenceBasis ℚ ![x, y] := by
  refine hindep.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  let F := IntermediateField.adjoin ℚ (Set.range ![x, y])
  have hxF : x ∈ F := IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
  have hyF : y ∈ F := IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hz_alg : IsAlgebraic F z := by
    refine IsAlgebraic.of_pow (n := d) (by omega) ?_
    let rhsF : F := -(algebraMap ℚ F (c 2))⁻¹ *
      (algebraMap ℚ F (c 0) * ⟨x, hxF⟩ ^ d + algebraMap ℚ F (c 1) * ⟨y, hyF⟩ ^ d +
        algebraMap ℚ F (c 3))
    have hzpow : z ^ d = algebraMap F K rhsF := by
      have hc2ne : algebraMap ℚ K (c 2) ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hc2
      have h1 : algebraMap ℚ K (c 2) * z ^ d =
          -(algebraMap ℚ K (c 0) * x ^ d + algebraMap ℚ K (c 1) * y ^ d + algebraMap ℚ K (c 3)) :=
        eq_neg_of_add_eq_zero_left (by linear_combination hrel)
      have h2 : z ^ d = -(algebraMap ℚ K (c 2))⁻¹ *
          (algebraMap ℚ K (c 0) * x ^ d + algebraMap ℚ K (c 1) * y ^ d + algebraMap ℚ K (c 3)) := by
        symm
        rw [neg_mul, ← mul_neg, inv_mul_eq_iff_eq_mul₀ hc2ne]
        exact h1.symm
      rw [h2]
      simp [rhsF]
    rw [hzpow]
    exact isAlgebraic_algebraMap rhsF
  have htop : F⟮z⟯ = ⊤ := by
    rw [eq_top_iff]
    intro k _
    have hk : k ∈ IntermediateField.adjoin ℚ ({x, y, z} : Set K) := hgen ▸ trivial
    have hsub : IntermediateField.adjoin ℚ ({x, y, z} : Set K) ≤ (F⟮z⟯).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with ht | ht | ht
      · rw [ht]; exact (F⟮z⟯).algebraMap_mem ⟨x, hxF⟩
      · rw [ht]; exact (F⟮z⟯).algebraMap_mem ⟨y, hyF⟩
      · rw [ht]; exact IntermediateField.mem_adjoin_simple_self F z
    exact hsub hk
  have : Algebra.IsAlgebraic F F⟮z⟯ := IntermediateField.isAlgebraic_adjoin_simple hz_alg.isIntegral
  have : Algebra.IsAlgebraic F (⊤ : IntermediateField F K) := htop ▸ inferInstance
  exact Algebra.IsAlgebraic.of_injective
    (IntermediateField.topEquiv (F := F) (E := K)).symm.toAlgHom
    (IntermediateField.topEquiv (F := F) (E := K)).symm.injective

private lemma diag_isGeneralType_of_gens {K : Type*} [Field K] [Algebra ℚ K]
    {c : Fin 4 → ℚ} (hc : ∀ i, c i ≠ 0) {d : ℕ} (hd : 5 ≤ d)
    {x y z : K} (hx_ne : x ≠ 0) (hy_ne : y ≠ 0) (hz_ne : z ≠ 0)
    (hindep : AlgebraicIndependent ℚ ![x, y])
    (hgen : IntermediateField.adjoin ℚ ({x, y, z} : Set K) = ⊤)
    (hrel : algebraMap ℚ K (c 0) * x ^ d + algebraMap ℚ K (c 1) * y ^ d +
      algebraMap ℚ K (c 2) * z ^ d + algebraMap ℚ K (c 3) = 0)
    (htop_ne : topWedge ℚ ![x, y] ≠ 0) :
    Algebra.trdeg ℚ K = 2 ∧ IsGeneralType ℚ K := by
  have hbasis : IsTranscendenceBasis ℚ ![x, y] :=
    diag_transcendenceBasis (hc 2) (by omega) hindep hgen hrel
  have htrdeg : Algebra.trdeg ℚ K = 2 := by
    simpa using hbasis.lift_cardinalMk_eq_trdeg.symm
  refine ⟨htrdeg, ?_⟩
  let dxdy : PluriForm ℚ K 2 1 :=
    PiTensorProduct.tprod K fun _ : Fin 1 => topWedge ℚ ![x, y]
  have hdxdy_ne : dxdy ≠ 0 := by
    intro h0
    let e : PluriForm ℚ K 2 1 ≃ₗ[K] (⋀[K]^2 Ω[K⁄ℚ]) :=
      PiTensorProduct.subsingletonEquiv (0 : Fin 1)
    have h1 := congrArg e h0
    simp only [dxdy, e, map_zero, PiTensorProduct.subsingletonEquiv_apply_tprod] at h1
    exact htop_ne h1
  let ω : PluriForm ℚ K 2 1 := (1 / z ^ (d - 1)) • dxdy
  have hω_ne : ω ≠ 0 := smul_ne_zero (div_ne_zero one_ne_zero (pow_ne_zero _ hz_ne)) hdxdy_ne
  refine ⟨IntermediateField.fg_top_iff.1 (hgen ▸ IntermediateField.fg_adjoin_of_finite (Set.toFinite _)),
    2, 1, ![x, y], ω, hbasis, hω_ne, fun O hO => ?_⟩
  have hO_over : O.IsOver ℚ := by
    obtain ⟨F, hOF, _⟩ := hO.exists_curve
    intro q
    simpa [IsScalarTower.algebraMap_apply ℚ F K] using hOF (algebraMap ℚ F q)
  refine ⟨by simpa [ω, dxdy] using diag_chart_regular hc hd hx_ne hy_ne hz_ne hrel O hO_over 3,
    fun i => ?_⟩
  fin_cases i
  · simpa [ω, dxdy, smul_smul, div_eq_mul_inv] using
      diag_chart_regular hc hd hx_ne hy_ne hz_ne hrel O hO_over 0
  · simpa [ω, dxdy, smul_smul, div_eq_mul_inv] using
      diag_chart_regular hc hd hx_ne hy_ne hz_ne hrel O hO_over 1

/-- **General type of diagonal surfaces** `∑ c i * X i ^ d = 0` (`d ≥ 5`, `c i ≠ 0`) over `ℚ`. -/
theorem diagProjVariety_trdeg_and_generalType (c : Fin 4 → ℚ) (hc : ∀ i, c i ≠ 0)
    {d : ℕ} (hd : 5 ≤ d) :
    let V := diagProjVariety c hc (d := d) (by omega : 2 ≤ d)
    Algebra.trdeg ℚ V.functionField = 2 ∧ IsGeneralType ℚ V.functionField := by
  have hd2 : 2 ≤ d := by omega
  intro V
  let h3 : X 3 ∉ V.ideal := X_notMem_span_diagForm hc hd2 3
  let x : V.functionField := V.affineCoord h3 0
  let y : V.functionField := V.affineCoord h3 1
  let z : V.functionField := V.affineCoord h3 2
  have hindep : AlgebraicIndependent ℚ ![x, y] := diagProjVariety_algIndep c hc hd2
  have hcoe_alg : ∀ q : ℚ, ((algebraMap ℚ V.functionField q : V.functionField) : V.FracField) =
      algebraMap ℚ V.FracField q := fun q => by
    change V.functionField.toSubring.subtype (algebraMap ℚ V.functionField q) =
      algebraMap ℚ V.FracField q
    rw [← Rat.cast_id q]
    simp only [map_ratCast]
  -- Show adjoin ℚ {x, y, z} = ⊤ in V.functionField.
  have hgen : IntermediateField.adjoin ℚ ({x, y, z} : Set V.functionField) = ⊤ := by
    have hmem_coord : ∀ i : Fin 4,
        V.affineCoord h3 i ∈ IntermediateField.adjoin ℚ ({x, y, z} : Set V.functionField) := by
      intro i
      fin_cases i
      · exact IntermediateField.subset_adjoin _ _ (Or.inl rfl)
      · exact IntermediateField.subset_adjoin _ _ (Or.inr (Or.inl rfl))
      · exact IntermediateField.subset_adjoin _ _ (Or.inr (Or.inr rfl))
      · have h1 : V.affineCoord h3 (3 : Fin 4) = 1 := by
          apply Subtype.ext
          exact div_self (diagProjVariety_coord_ne_zero c hc hd2 3)
        change V.affineCoord h3 (3 : Fin 4) ∈ _
        rw [h1]
        exact IntermediateField.one_mem _
    let M : IntermediateField ℚ V.FracField :=
      { carrier := {s | ∃ g ∈ IntermediateField.adjoin ℚ ({x, y, z} : Set V.functionField),
          (g : V.FracField) = s}
        add_mem' := fun ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩ =>
          ⟨g₁ + g₂, add_mem hg₁ hg₂, by simp [h₁, h₂]⟩
        mul_mem' := fun ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩ =>
          ⟨g₁ * g₂, mul_mem hg₁ hg₂, by simp [h₁, h₂]⟩
        zero_mem' := ⟨0, zero_mem _, rfl⟩
        one_mem' := ⟨1, one_mem _, rfl⟩
        inv_mem' := fun _ ⟨g, hg, h⟩ => ⟨g⁻¹, inv_mem hg, by simp [h]⟩
        algebraMap_mem' := fun q =>
          ⟨algebraMap ℚ V.functionField q, IntermediateField.algebraMap_mem _ q, hcoe_alg q⟩ }
    have hVM : V.functionField ≤ M := by
      unfold ProjVariety.functionField
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, j, hj, rfl⟩
      have h3ne : V.coord 3 ≠ 0 := diagProjVariety_coord_ne_zero c hc hd2 3
      have hdiv : V.coord i / V.coord j = (V.coord i / V.coord 3) / (V.coord j / V.coord 3) := by
        field_simp [h3ne]
      rw [hdiv]
      exact M.div_mem ⟨V.affineCoord h3 i, hmem_coord i, rfl⟩
        ⟨V.affineCoord h3 j, hmem_coord j, rfl⟩
    rw [eq_top_iff]
    intro f _
    obtain ⟨g, hg, hgf⟩ := hVM f.2
    have : g = f := Subtype.ext hgf
    exact this ▸ hg
  -- Polynomial relation c 0 * x^d + c 1 * y^d + c 2 * z^d + c 3 = 0 in V.functionField.
  have hrel : (algebraMap ℚ V.functionField (c 0)) * x ^ d +
      (algebraMap ℚ V.functionField (c 1)) * y ^ d +
      (algebraMap ℚ V.functionField (c 2)) * z ^ d +
      algebraMap ℚ V.functionField (c 3) = 0 := by
    apply Subtype.ext
    have hsum : algebraMap ℚ V.FracField (c 0) * V.coord (0 : Fin (V.M + 1)) ^ d +
        algebraMap ℚ V.FracField (c 1) * V.coord (1 : Fin (V.M + 1)) ^ d +
        algebraMap ℚ V.FracField (c 2) * V.coord (2 : Fin (V.M + 1)) ^ d +
        algebraMap ℚ V.FracField (c 3) * V.coord (3 : Fin (V.M + 1)) ^ d = 0 := by
      have h := diagProjVariety_sum_eq_zero c hc hd2
      rw [Fin.sum_univ_four] at h
      exact h
    have h3ne : V.coord (3 : Fin (V.M + 1)) ≠ 0 := diagProjVariety_coord_ne_zero c hc hd2 3
    have hdiv := congrArg (fun t => t / V.coord (3 : Fin (V.M + 1)) ^ d) hsum
    simp only [zero_div, add_div, mul_div_assoc, ← div_pow] at hdiv
    rw [div_self h3ne, one_pow, mul_one] at hdiv
    simp only [ZeroMemClass.coe_zero, IntermediateField.coe_add, IntermediateField.coe_mul,
      IntermediateField.coe_pow, hcoe_alg]
    exact hdiv
  have hx_ne : x ≠ 0 := fun h0 =>
    div_ne_zero (diagProjVariety_coord_ne_zero c hc hd2 0)
      (diagProjVariety_coord_ne_zero c hc hd2 3) (congrArg Subtype.val h0)
  have hy_ne : y ≠ 0 := fun h0 =>
    div_ne_zero (diagProjVariety_coord_ne_zero c hc hd2 1)
      (diagProjVariety_coord_ne_zero c hc hd2 3) (congrArg Subtype.val h0)
  have hz_ne : z ≠ 0 := fun h0 =>
    div_ne_zero (diagProjVariety_coord_ne_zero c hc hd2 2)
      (diagProjVariety_coord_ne_zero c hc hd2 3) (congrArg Subtype.val h0)
  exact diag_isGeneralType_of_gens hc hd hx_ne hy_ne hz_ne hindep hgen hrel
    (diagProjVariety_topWedge_ne_zero c hc hd2)

end Mathoverflow484861
