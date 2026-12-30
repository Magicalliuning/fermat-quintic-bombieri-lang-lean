import Mathlib

/-!
# Target statements: Weak Bombieri–Lang for the Fermat quintic and `X₀^d + X₁^d = X₂^d + X₃^d` (`d ≥ 6`)

Reproduces verbatim the definitions and target statements from `google-deepmind/formal-conjectures`
(`FormalConjectures/Mathoverflow/484861.lean`) using only `Mathlib`.
-/

namespace Mathoverflow484861

open MvPolynomial

/-- The Fermat quintic form $X_0^5 + X_1^5 + X_2^5 + X_3^5$ over $\mathbb{Q}$. -/
noncomputable def fermatQuintic : MvPolynomial (Fin 4) ℚ :=
  X 0 ^ 5 + X 1 ^ 5 + X 2 ^ 5 + X 3 ^ 5

/-- The form $X_0^d + X_1^d - X_2^d - X_3^d$ over $\mathbb{Q}$. -/
noncomputable def equalSums (d : ℕ) : MvPolynomial (Fin 4) ℚ :=
  X 0 ^ d + X 1 ^ d - X 2 ^ d - X 3 ^ d

/-- The rational points of the projective surface $f = 0$ in $\mathbb{P}^3$, each represented by
all of its nonzero vectors in $\mathbb{Q}^4$. -/
def RatPoints (f : MvPolynomial (Fin 4) ℚ) : Set (Fin 4 → ℚ) :=
  {x | x ≠ 0 ∧ eval x f = 0}

/-- The rational points of the surface $f = 0$ are not Zariski dense in it. -/
def RatPointsNotDense (f : MvPolynomial (Fin 4) ℚ) : Prop :=
  ∃ g : MvPolynomial (Fin 4) ℚ, (∃ e : ℕ, g.IsHomogeneous e) ∧ ¬ f ∣ g ∧
    ∀ x ∈ RatPoints f, eval x g = 0

/-- Verbatim proposition type of `Mathoverflow484861.fermat_quintic_ratPoints_not_dense`. -/
abbrev FermatQuinticStatement : Prop :=
  RatPointsNotDense fermatQuintic

/-- Verbatim proposition type of `Mathoverflow484861.fermat_quintic_ratPoints_not_dense.variants.equalSums`. -/
abbrev EqualSumsStatement : Prop :=
  ∀ (d : ℕ), 6 ≤ d → RatPointsNotDense (equalSums d)

end Mathoverflow484861
