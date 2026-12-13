import EFX.SevenPaper

/-!
# Complete EFX for monotone valuations with up to four extra goods

The public statement is in EFX/Spec.lean. No normalization, strictness or
additivity is required. In particular every actual good is tested.
-/
namespace EFX

/-- A stronger form in which monotonicity suffices, including signed values. -/
theorem monotone_four_real (n m : ℕ) (hn : 0 < n) (hm : m ≤ n + 4)
    (v : Fin n → Finset (Fin m) → ℝ) (mon : ∀ i, Monotone (v i)) :
    ∃ X : Fin n → Finset (Fin m),
      (∀ g, ∃! i, g ∈ X i) ∧
      ∀ i j, ∀ g ∈ X j, v i ((X j).erase g) ≤ v i (X i) := by
  refine reduce ?_ v mon
  intro p
  by_contra no
  obtain ⟨r⟩ := board (p := p) hn (by simpa using hm) no
  exact Board.absurdBoard r

/-- The main existence theorem of the paper, with nonnegative valuations. -/
theorem monotone_four : Statement := by
  intro n m hn hm v _ mon
  exact monotone_four_real n m hn hm v mon

end EFX
