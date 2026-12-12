import EFX.Spec
import Mathlib
open Lean in
run_cmd do
  let env ← getEnv
  if env.contains `EFX.monotone_four then throwError "The main theorem should not be in scope"
  logInfo "Only EFX.Spec is loaded from the project. The existence theorem is not in scope."

/-!
A check of the public EFX₀ statement, separate from the existence proof.
Each good has exactly one owner by construction. The comparison uses only
the observer i and the deleted good g. The other agent is owner g.
-/

namespace EFXXCheck
open Finset
variable {n m : ℕ}

/-- The bundle of i, reconstructed from the total owner function. -/
def bag (owner : Fin m → Fin n) (i : Fin n) : Finset (Fin m) :=
  univ.filter fun x => owner x = i

/-- All other goods with the same owner as g. No test on the value of g. -/
def remainder (owner : Fin m → Fin n) (g : Fin m) : Finset (Fin m) :=
  univ.filter fun x => owner x = owner g ∧ x ≠ g

def respects (v : Fin n → Finset (Fin m) → ℝ) (owner : Fin m → Fin n) : Prop :=
  ∀ i g, v i (bag owner i) ≥ v i (remainder owner g)

theorem remaining (owner : Fin m → Fin n) (g : Fin m) :
    remainder owner g = (bag owner (owner g)).erase g := by
  ext x
  simp [remainder, bag, and_comm]

/-- The two encodings are equivalent for each table, with no valuation
or cardinality assumptions and without using the existence theorem. -/
theorem allocation_iff (v : Fin n → Finset (Fin m) → ℝ) :
    (∃ X : Fin n → Finset (Fin m),
      (∀ g, ∃! i, g ∈ X i) ∧
      ∀ i j, ∀ g ∈ X j, v i ((X j).erase g) ≤ v i (X i)) ↔
    ∃ owner : Fin m → Fin n, respects v owner := by
  constructor
  · rintro ⟨X, unique, fair⟩
    choose owner assigned using fun g => (unique g).exists
    have same (i) : bag owner i = X i := by
      ext g
      simp only [bag, mem_filter, mem_univ, true_and]
      exact ⟨fun e => e ▸ assigned g, fun k => (unique g).unique (assigned g) k⟩
    refine ⟨owner, ?_⟩
    intro i g
    rw [remaining, same, same]
    exact fair i _ g (assigned g)
  · rintro ⟨owner, fair⟩
    refine ⟨bag owner, ?_, ?_⟩
    · intro g
      exact ⟨owner g, by simp [bag], fun i h => ((mem_filter.mp h).2).symm⟩
    · intro i j g hg
      have eq : owner g = j := (mem_filter.mp hg).2
      have h := fair i g
      rw [remaining, eq] at h
      exact h

/-- Valuations with pointwise nonnegativity and weak inclusion monotonicity. -/
def paper : Prop :=
  ∀ n m : ℕ, 1 ≤ n → m ≤ n + 4 →
  ∀ v : Fin n → Finset (Fin m) → ℝ,
    (∀ i S, v i S ≥ 0) →
    (∀ i S T, S ⊆ T → v i S ≤ v i T) →
    ∃ owner : Fin m → Fin n, respects v owner

theorem statement_iff : EFX.Statement ↔ paper := by
  constructor
  · intro h n m hn hm v hv mon
    exact (allocation_iff v).mp (h n m hn hm v hv (fun i _ _ k => mon i _ _ k))
  · intro h n m hn hm v hv mon
    exact (allocation_iff v).mpr (h n m hn hm v hv (fun i _ _ k => mon i k))


/- A deliberate negative control. Both agents assign one unit to good 0 and
zero to good 1. Assigning both goods to agent 0 passes every positive-value
deletion but fails the deletion of good 1 for observer 1. -/
def v2 (_ : Fin 2) (S : Finset (Fin 2)) : ℝ := if 0 ∈ S then 1 else 0
def both (_ : Fin 2) : Fin 2 := 0

theorem test_valid : (∀ i S, 0 ≤ v2 i S) ∧ (∀ i, Monotone (v2 i)) := by
  constructor
  · intro i S
    unfold v2
    split <;> simp
  · intro i S T h
    by_cases k : (0 : Fin 2) ∈ S
    · simp [v2, k, h k]
    · simp only [v2, if_neg k]
      split <;> simp

theorem positive_only :
    ∀ i g, 0 < v2 i {g} → v2 i (bag both i) ≥ v2 i (remainder both g) := by
  intro i g pos
  have eq : (0 : Fin 2) = g := by
    by_contra ne
    simp [v2, ne] at pos
  subst g
  simp [v2, remainder]
  split <;> simp

/-- The same allocation also passes the positive-marginal-only test. -/
theorem positive_marginal_only :
    ∀ i g, v2 i (remainder both g) < v2 i (bag both (both g)) →
      v2 i (bag both i) ≥ v2 i (remainder both g) := by
  intro i g h
  apply positive_only i g
  have eq : (0 : Fin 2) = g := by
    by_contra ne
    simp [v2, remainder, bag, both, ne] at h
  subst g
  simp [v2]

theorem zero_detected : v2 1 {1} = 0 ∧
    v2 1 (remainder both 1) = v2 1 (bag both 0) ∧
    v2 1 (bag both 1) < v2 1 (remainder both 1) ∧ ¬respects v2 both := by
  have loss : v2 1 (bag both 1) < v2 1 (remainder both 1) := by
    norm_num [v2, bag, both, remainder]
  refine ⟨?_, ?_, loss, fun h => loss.not_ge (h 1 1)⟩ <;>
    norm_num [v2, bag, both, remainder]

#print axioms allocation_iff
#print axioms statement_iff
#print axioms positive_only
#print axioms positive_marginal_only
#print axioms zero_detected
end EFXXCheck
