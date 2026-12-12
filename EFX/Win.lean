import EFX.Duel
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
def Loser (a) := ∃ b, r.Beats b a
def Top (a) := r.Live a ∧ ¬ r.Loser a
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}
theorem Top.win (u : r.Top b) (m : r.Mate a b) : r.Beats b a :=
  m.compare.resolve_left fun q => u.2 ⟨a,q⟩

theorem tooMany (h : r.Feas (M+{a})) (q : M.card = 3) : False := by
  obtain ⟨_,f⟩ := h
  have := f.bound; simp [q] at this

theorem Beats.swap (h : r.Beats b a) (k : r.Fit (M+{a}) Y) :
    ∃ d Z, (d = b ∧ b ∉ M ∨ r.Away a b d) ∧ r.Fit (M+{d}) Z ∧
      (∀ i, Y i = ∅ → Z i = ∅) ∧ r.val Y < r.val Z := by
  obtain ⟨m,d,e,X,u,v,f,mx⟩ := h
  have less : (({b} : Bags G)+{d}+{e}).count a < (M+{a}).count a := by
    simp [Multiset.count_singleton,m.ne,m.edge.not u.2.1,m.edge.not v.2.1]
  rcases exchange k f less with aug|⟨z,P,Q,U,V,neg,hP,hQ,l,t,preserve,better⟩
  · exact (tooMany aug (three ..)).elim
  have y : z ∈ ({b} : Bags G)+{d}+{e} := Multiset.count_pos.mp (Nat.zero_lt_of_lt neg)
  simp only [Multiset.mem_add,Multiset.mem_singleton] at y
  have test : r.Test a b V := by
    rcases y with (rfl|rfl)|rfl
    · have qq : Q = {d}+{e} := add_right_cancel (hQ.symm.trans (by ac_rfl))
      rw [qq,add_comm] at t
      exact .inr (.inl ⟨d,e,u,v,by rw [add_assoc]; exact t⟩)
    · have qq : Q = {b}+{e} := add_right_cancel (hQ.symm.trans (by ac_rfl))
      rw [qq,add_comm] at t
      exact .inl ⟨e,v,by rw [add_assoc]; exact t⟩
    · rw [← add_right_cancel hQ,add_comm] at t
      exact .inl ⟨d,u,by rw [add_assoc]; exact t⟩
  have pp := add_right_cancel hP
  subst P
  have keep := preserve (three ..)
  refine ⟨z,U,?_,l,keep,better.resolve_right (mx V test).not_gt⟩
  rcases y with (rfl|rfl)|rfl
  · left; refine ⟨rfl,fun hz => ?_⟩
    have pos := Multiset.count_pos.mpr hz
    simp only [Multiset.count_add,Multiset.count_singleton,if_neg (m.flip.edge.not u.2.2),if_neg (m.flip.edge.not v.2.2),if_neg m.ne.symm,if_true,if_pos rfl] at neg
    omega
  · exact Or.inr u
  · exact Or.inr v
end Board
end EFX
