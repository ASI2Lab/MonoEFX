import EFX

#print EFX.Statement
#check EFX.monotone_four
#print axioms EFX.monotone_four
#print axioms EFX.monotone_four_real
#print axioms EFX.Board.absurdBoard

-- Check the stated conclusion directly, independently of the name Statement.
example (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n + 4)
    (v : Fin n → Finset (Fin m) → ℝ)
    (nonneg : ∀ i S, 0 ≤ v i S)
    (mono : ∀ i S T, S ⊆ T → v i S ≤ v i T) :
    ∃ X : Fin n → Finset (Fin m),
      (∀ g, ∃! i, g ∈ X i) ∧
      ∀ i j, ∀ g ∈ X j, v i (X i) ≥ v i ((X j).erase g) :=
  EFX.monotone_four n m hn hm v nonneg (fun i _ _ h => mono i _ _ h)

-- Lemma 3, the insertion statement for any second-case witness and the completion corollary.
#check EFX.Seven.seven_goods
#check EFX.Seven.finish_second
#check EFX.Seven.seven_complete
#print axioms EFX.Seven.seven_goods
#print axioms EFX.Seven.finish_second
#print axioms EFX.Seven.seven_complete

-- Explicit agent-level statement without matching or multiset hypotheses.
#check EFX.Seven.lemma_three
#print axioms EFX.Seven.lemma_three
