import Theorems.BombieriLang
import Mathoverflow484861.Statement
import Mathoverflow484861.GeneralType

/-!
# Weak Bombieri–Lang for the Fermat quintic and `X₀^d + X₁^d = X₂^d + X₃^d` (`d ≥ 6`)

Proves both open research theorems in `FormalConjectures/Mathoverflow/484861.lean`
unconditionally from `Theorems.bombieri_lang` in `lsernau/abc-lean`:
1. `Mathoverflow484861.fermat_quintic_ratPoints_not_dense`
2. `Mathoverflow484861.fermat_quintic_ratPoints_not_dense.variants.equalSums`
-/

namespace Mathoverflow484861

open MvPolynomial

/-- Weak Bombieri–Lang for any diagonal surface `∑ c i * X i ^ d = 0` (`d ≥ 5`, `c i ≠ 0`) over `ℚ`. -/
theorem diagForm_ratPoints_not_dense (c : Fin 4 → ℚ) (hc : ∀ i, c i ≠ 0) {d : ℕ} (hd : 5 ≤ d) :
    RatPointsNotDense (diagForm c d) := by
  let V := diagProjVariety c hc (d := d) (by omega : 2 ≤ d)
  obtain ⟨htrdeg, hgt⟩ := diagProjVariety_trdeg_and_generalType c hc hd
  have halg : V.functionField.algebra' = DivisionRing.toRatAlgebra := by
    apply Algebra.algebra_ext
    intro r
    exact RingHom.congr_fun (Subsingleton.elim _ _) r
  have hpos : 0 < @Algebra.trdeg ℚ V.functionField _ _ V.functionField.algebra' := by
    rw [halg, htrdeg]
    norm_num
  have hgt' : @FunctionField.IsGeneralType ℚ V.functionField _ _ V.functionField.algebra' := by
    rw [halg]
    exact hgt
  obtain ⟨G, e, hhom, hnotMem, hvanish⟩ := Theorems.bombieri_lang V hpos hgt' ℚ
  let G' : MvPolynomial (Fin 4) ℚ := G
  refine ⟨G', ⟨e, hhom⟩, ?_, fun x hx => ?_⟩
  · intro hdvd
    exact hnotMem (Ideal.mem_span_singleton.mpr hdvd)
  · have haeval_eq_eval : ∀ p : MvPolynomial (Fin 4) ℚ, aeval x p = eval x p := fun p => by
      rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
      rfl
    have hpt : V.IsPoint x := by
      refine ⟨hx.1, fun p hp => ?_⟩
      let p' : MvPolynomial (Fin 4) ℚ := p
      have hp' : p' ∈ Ideal.span ({diagForm c d} : Set (MvPolynomial (Fin 4) ℚ)) := hp
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hp'
      change aeval x p' = 0
      rw [hq, map_mul, haeval_eq_eval, hx.2, zero_mul]
    rw [← haeval_eq_eval G']
    exact hvanish x hpt

private lemma fermatQuintic_eq_diagForm :
    fermatQuintic = diagForm ![1, 1, 1, 1] 5 := by
  unfold fermatQuintic diagForm
  rw [Fin.sum_univ_four]
  simp

private lemma equalSums_eq_diagForm (d : ℕ) :
    equalSums d = diagForm ![1, 1, -1, -1] d := by
  unfold equalSums diagForm
  rw [Fin.sum_univ_four]
  simp [sub_eq_add_neg]

/-- **Weak Bombieri–Lang for the Fermat quintic surface** (`X₀⁵ + X₁⁵ + X₂⁵ + X₃⁵ = 0`),
matching `FormalConjectures/Mathoverflow/484861.lean` verbatim. -/
theorem fermat_quintic_ratPoints_not_dense : RatPointsNotDense fermatQuintic := by
  rw [fermatQuintic_eq_diagForm]
  exact diagForm_ratPoints_not_dense ![1, 1, 1, 1] (fun i => by fin_cases i <;> norm_num) (by omega)

/-- **Weak Bombieri–Lang for `X₀^d + X₁^d = X₂^d + X₃^d`, `d ≥ 6`**,
matching `FormalConjectures/Mathoverflow/484861.lean` verbatim. -/
theorem fermat_quintic_ratPoints_not_dense.variants.equalSums (d : ℕ) (hd : 6 ≤ d) :
    RatPointsNotDense (equalSums d) := by
  rw [equalSums_eq_diagForm]
  exact diagForm_ratPoints_not_dense ![1, 1, -1, -1] (fun i => by fin_cases i <;> norm_num) (by omega)

end Mathoverflow484861
