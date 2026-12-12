import Mathlib
open Finset

namespace EFX

def EdgeIn {V : Type} (O x : Finset V) : Prop := x.card = 2 ∧ x ⊆ O

/-- Fix an edge u. Read P d as the feasibility of (u,d) and Q d e as that of
(u,d,e). No agents, utilities, or ordering are involved. On any set of at
least six vertices, a nonrepeatable u in no disjoint triple has intersecting
disjoint companions. Only augmentation by a repeated entry is needed. -/
theorem companionsMeet {V : Type} [DecidableEq V] {O u d e : Finset V}
    (size : 6 ≤ O.card) (U : EdgeIn O u) (D : EdgeIn O d) (E : EdgeIn O e)
    (P : Finset V → Prop) (Q : Finset V → Finset V → Prop)
    (once : ¬P u) (drop : Q d u → P u)
    (dead : ∀ f, EdgeIn O f → Disjoint u f → Disjoint d f → ¬Q d f)
    (ext : P d → ∃ h ∈ O, ∀ f : Finset V, EdgeIn O f → h ∈ f → Q d f)
    (aug : P e → Q d d → Q d e)
    (ud : Disjoint u d) (ue : Disjoint u e)
    (pd : P d) (pe : P e) : ¬Disjoint d e := by
  obtain ⟨h,ho,star⟩ := ext pd
  have hu : h ∉ u := fun x => once (drop (star u U x))
  have hd : h ∈ d := by
    by_contra miss
    have len : (insert h (u ∪ d)).card = 5 := by
      rw [card_insert_of_notMem (by simp [hu,miss]),card_union_of_disjoint ud,U.1,D.1]
    obtain ⟨k,ko,out⟩ : ∃ k ∈ O, k ∉ insert h (u ∪ d) := by
      by_contra! sub
      have := card_le_card sub
      omega
    simp only [mem_insert,mem_union,not_or] at out
    have sz : ({h,k} : Finset V).card = 2 := by simp [Ne.symm out.1]
    have sub : ({h,k} : Finset V) ⊆ O := by intro z hz; simp at hz; rcases hz with rfl|rfl <;> assumption
    exact dead _ ⟨sz,sub⟩ (by simp [disjoint_left]; grind) (by simp [disjoint_left]; grind)
      (star _ ⟨sz,sub⟩ (by simp))
  -- The entire star is available, including d itself.
  exact fun de => dead e E ue de (aug pe (star d D hd))

end EFX
