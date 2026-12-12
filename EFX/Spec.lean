import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card

namespace EFX

def Statement : Prop :=
  ∀ (n m : ℕ), 0 < n → m ≤ n + 4 →
  ∀ v : Fin n → Finset (Fin m) → ℝ,
  (∀ i S, 0 ≤ v i S) → (∀ i, Monotone (v i)) →
  ∃ X : Fin n → Finset (Fin m),
    (∀ g, ∃! i, g ∈ X i) ∧
    ∀ i j, ∀ g ∈ X j, v i ((X j).erase g) ≤ v i (X i)

end EFX
