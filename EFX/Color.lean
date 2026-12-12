import EFX.Favorite
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
def Pair (a b : Finset G) := r.Feas ({a}+{b})
def Single (a : Finset G) := r.Feas {a}
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}

theorem Pair.rev (h : r.Pair a b) : r.Pair b a := by unfold Pair; rw [add_comm]; exact h
theorem Pair.one (h : r.Pair a b) : r.Single a := h.sub (Multiset.le_add_right ..)
theorem extra {A B : Bags G} (k : A.count a < B.count a) : a ∈ B :=
  Multiset.count_pos.mp (Nat.zero_lt_of_lt k)
theorem carry {P : Bags G} (e : M + {a} = P + {c}) (ne : a ≠ c) : a ∈ P := by
  have h : a ∈ P + {c} := by rw [← e]; simp
  simpa [ne] using h
theorem incompatible (h : ¬r.Pair a b) (k : r.Fit (M+{a}) Y) : b ∉ M := by
  intro e
  exact h (by unfold Pair; rw [add_comm]; exact k.incl (add_le_add_left (Multiset.singleton_le.mpr e) _))
theorem forced (ne : a ≠ b) (h : ¬r.Pair a b) (k : r.Fit (M+{a}) Y)
    (l : r.Fit (N+{b}) Z) :
    ∃ U V, r.Fit (M+{b}) U ∧ r.Fit (N+{a}) V ∧
      (r.val Y < r.val U ∨ r.val Z < r.val V) := by
  have e : (N+{b}).count a < (M+{a}).count a := by
    have z := incompatible (a := b) (b := a) (fun q => h q.rev) l
    simp [Multiset.count_singleton,ne,Multiset.count_eq_zero_of_notMem z]
  rcases exchange k l e with q|⟨c,P,Q,U,V,_,p,q,u,v,_,t⟩
  · exact (h (by unfold Pair; rw [add_comm]; exact q.sub (add_le_add_left (Multiset.le_add_left ..) _))).elim
  have ec : b = c := by
    by_contra no; exact incompatible h v (carry q no)
  subst c
  have pp := add_right_cancel p
  have qq := add_right_cancel q
  subst P; subst Q
  exact ⟨_,_,u,v,t⟩
theorem replaceOne (ne : a ≠ b) (h : ¬r.Pair a b) (single : r.Single b)
    (l : r.Feas (M+{a})) : r.Feas (M+{b}) := by
  obtain ⟨X,f⟩ := l
  obtain ⟨Y,g⟩ := single
  obtain ⟨U,_,u,_⟩ := forced ne h f (M := M) (N := 0) (Z := Y) (by simpa using g)
  exact ⟨_,u⟩
theorem substPair (ne : a ≠ b) (h : ¬r.Pair a b) (single : r.Single b)
    (q : r.Pair a c) : r.Pair b c :=
  Pair.rev (replaceOne ne h single q.rev)
theorem noRepeat (ne : a ≠ b) (h : ¬r.Pair a b) (single : r.Single b) : ¬r.Pair a a :=
  fun q => h (substPair ne h single q).rev
theorem grow (k : r.Fit {a} Y) (h : r.Pair a b) :
    ∃ Z, r.Fit ({a}+{b}) Z ∧ vacant Z ⊆ vacant Y := by
  obtain ⟨V,f⟩ := h
  obtain ⟨d,U,m,u,_,s⟩ := augment k f.1 (by
    have := k.size; have z := f.size; simp at this z; omega)
  rw [k.2,f.2] at m
  have e : d = b := by
    by_contra ne
    simp only [Multiset.count_add,Multiset.count_singleton,if_neg ne] at m
    omega
  subst d
  exact ⟨_,u,s⟩
theorem Mate.rest (m : r.Mate a b) : ∃ d e, r.Away a b d ∧ r.Away a b e ∧ r.Pair d e := by
  rcases m.compare with ⟨_,d,e,Y,u,v,k,_⟩|⟨_,d,e,Y,u,v,k,_⟩
  · rw [add_assoc] at k
    exact ⟨_,_,u.flip,v.flip,k.incl (Multiset.le_add_left ..)⟩
  · rw [add_assoc] at k
    exact ⟨_,_,u,v,k.incl (Multiset.le_add_left ..)⟩
theorem close (k : r.Fit ({a}+{b}) Y) {i} (hi : r.Core i) (fr : Y i = ∅)
    (ea : r.Edge a) (eb : r.Edge b) (ab : Disjoint a b)
    (xa : r.fav i ∉ a) (xb : r.fav i ∉ b) : r.Live a := by
  obtain ⟨c,u,v⟩ := through ea eb ab (r.favMem i) xa xb
  exact ⟨b,c,ea,eb,ab,u,_,k.take hi fr u.1 v⟩

end Board
end EFX
