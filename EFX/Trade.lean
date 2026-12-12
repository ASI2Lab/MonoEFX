import EFX.Fit
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}
theorem counts (h : r.Fit M Y) {a} (ne : a ≠ ∅) :
    (stock Y).count a = r.L.count a + M.count a := by
  have e := usedCount Y a
  rw [h.2,Multiset.count_add,if_pos ne] at e
  exact e.symm

theorem exchange (l : r.Fit M Y) (k : r.Fit N Z) (e : N.count a < M.count a) :
    r.Feas (N + {a}) ∨
    ∃ b P Q U V, M.count b < N.count b ∧ M = P + {a} ∧ N = Q + {b} ∧
     r.Fit (P + {b}) U ∧ r.Fit (Q + {a}) V ∧
     (N.card = 3 → ∀ i, Y i = ∅ → U i = ∅) ∧
     (r.val Y < r.val U ∨ r.val Z < r.val V) := by
  have ma := Multiset.count_pos.mp (Nat.zero_lt_of_lt e)
  have ne := l.no ma
  have pos : (stock Z).count a < (stock Y).count a := by
    rw [counts k ne,counts l ne]; omega
  obtain ⟨b,U,V,hb,u,v,s,t⟩ := switch r.p.u Y Z r.p.inj pos
  have uv : r.Ok U ∧ r.Ok V := by
    constructor <;> intro i <;> rcases s i with ⟨x,y⟩|⟨x,y,_⟩
    · rw [x]; exact l.1 i
    · rw [x]; exact k.1 i
    · rw [y]; exact k.1 i
    · rw [y]; exact l.1 i
  have eq := congrArg (Multiset.filter (· ≠ (∅ : Finset G))) v
  rw [Multiset.filter_add,Multiset.filter_add] at eq
  by_cases nb : b = ∅
  · left
    refine ⟨V,uv.2,?_⟩
    simp only [nb,Multiset.filter_singleton,if_pos ne,ne_eq,not_true_eq_false,if_false,Multiset.empty_eq_zero,add_zero] at eq
    change used V = used Z + {a} at eq
    rwa [k.2,add_assoc] at eq
  right
  rw [counts l nb,counts k nb] at hb
  have neg : M.count b < N.count b := by omega
  obtain ⟨P,hP⟩ := Multiset.exists_cons_of_mem ma
  obtain ⟨Q,hQ⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp (Nat.zero_lt_of_lt neg))
  rw [← Multiset.singleton_add,add_comm] at hP hQ
  have fu : r.Fit (P+{b}) U := by
    refine ⟨uv.1,?_⟩
    have z := congrArg (Multiset.filter (· ≠ (∅ : Finset G))) u
    simp only [Multiset.filter_add,Multiset.filter_singleton,if_pos ne,if_pos nb] at z
    change used U + {a} = used Y + {b} at z
    rw [l.2,hP,← add_assoc,add_right_comm,add_assoc r.L P] at z
    exact add_right_cancel z
  have fv : r.Fit (Q+{a}) V := by
    refine ⟨uv.2,?_⟩
    simp only [Multiset.filter_singleton,if_pos ne,if_pos nb] at eq
    change used V + {b} = used Z + {a} at eq
    rw [k.2,hQ,← add_assoc,add_right_comm,add_assoc r.L Q] at eq
    exact add_right_cancel eq
  refine ⟨b,P,Q,U,V,neg,hP,hQ,fu,fv,?_,t⟩
  intro full
  have sub : vacant U ⊆ vacant Y := by
    intro i hi
    have q := (mem_filter.mp hi).2
    rcases s i with ⟨x,_⟩|⟨x,_⟩
    · exact mem_filter.mpr ⟨mem_univ _,x.symm.trans q⟩
    · have m := k.size
      have p : i ∈ vacant Z := mem_filter.mpr ⟨mem_univ _,x.symm.trans q⟩
      have := card_pos.mpr (show (vacant Z).Nonempty from ⟨_,p⟩)
      omega
  have z := l.size
  have z' := fu.size
  rw [hP,Multiset.card_add,Multiset.card_singleton] at z
  rw [Multiset.card_add,Multiset.card_singleton] at z'
  have same := eq_of_subset_of_card_le sub (by omega)
  intro i hi
  exact (mem_filter.mp (show i ∈ vacant U by rw [same]; exact mem_filter.mpr ⟨mem_univ _,hi⟩)).2

theorem augment (l : r.Fit M Y) (ok : r.Ok Z)
    (more : (vacant Z).card < (vacant Y).card) :
    ∃ b U, (used Y).count b < (used Z).count b ∧ r.Fit (M+{b}) U ∧
      (∀ i, Y i = ∅ → (U i = ∅ ∨ Z i ≠ ∅)) ∧ vacant U ⊆ vacant Y := by
  rw [← num,← num] at more
  obtain ⟨b,U,V,neg,u,v,s,_⟩ := switch r.p.u Y Z r.p.inj more
  have ne : b ≠ ∅ := by rintro rfl; omega
  refine ⟨b,U,by simpa [ne] using (show (stock Y).count b < (stock Z).count b from neg),
    ⟨?_,?_⟩,?_,?_⟩
  · intro i
    rcases s i with ⟨x,_⟩|⟨x,_⟩
    · rw [x]; exact l.1 i
    · rw [x]; exact ok i
  · have d := congrArg (Multiset.filter (· ≠ (∅ : Finset G))) u
    simp only [Multiset.filter_add,Multiset.filter_singleton,if_pos ne,ne_eq,not_true_eq_false,if_false,Multiset.empty_eq_zero,add_zero] at d
    change used U = used Y + {b} at d
    rwa [l.2,add_assoc] at d
  · intro i h
    rcases s i with ⟨x,_⟩|⟨_,_,_,q⟩
    · exact .inl (x.trans h)
    · exact .inr q

  · intro i hi
    have e := (mem_filter.mp hi).2
    rcases s i with ⟨x,_⟩|⟨x,_,_,q⟩
    · exact mem_filter.mpr ⟨mem_univ _,x.symm.trans e⟩
    · exact (q (x.symm.trans e)).elim

theorem extend (l : r.Fit M Y) (k : r.Fit N Z) (less : M.card < N.card) :
    ∃ b U, M.count b < N.count b ∧ r.Fit (M+{b}) U := by
  obtain ⟨b,U,q,f,_⟩ := augment l k.1 (by have := k.size; have := l.size; omega)
  rw [l.2,k.2,Multiset.count_add,Multiset.count_add] at q
  exact ⟨b,U,by omega,f⟩

theorem avoid (l : r.Fit {a} Y) (k : r.Fit ({a}+{b}+{c}) Z) {i} (fr : Y i = ∅) :
    ∃ d U, (d = b ∨ d = c) ∧ r.Fit ({a}+{d}) U ∧ U i = ∅ := by
  let W := Function.update Z i ∅
  have ok : r.Ok W := by
    intro j; by_cases h : j = i
    · subst j; simp [W]
    · simpa [W,h] using k.1 j
  have mm : (vacant W).card < (vacant Y).card := by
    have le : vacant W ⊆ insert i (vacant Z) := by
      intro j hj
      by_cases h : j = i
      · simp [h]
      · simpa [vacant,W,h] using hj
    have := (card_le_card le).trans (card_insert_le ..)
    have z := k.size
    have y := l.size
    simp only [Multiset.card_add,Multiset.card_singleton] at z y
    omega
  obtain ⟨d,U,q,f,h,_⟩ := augment l ok mm
  refine ⟨d,U,?_,f,(h i fr).resolve_right (by simp [W])⟩
  have ne : d ≠ ∅ := f.no (by simp)
  have zz : (used W).count d ≤ (used Z).count d := by
    have e := congrArg (Multiset.count d) (upd Z i ∅)
    simp only [Multiset.count_add,Multiset.count_singleton,if_neg ne,add_zero] at e
    rw [usedCount,usedCount,if_pos ne,if_pos ne]
    unfold W; omega
  have qq := lt_of_lt_of_le q zz
  rw [l.2,k.2] at qq
  simp only [Multiset.count_add,Multiset.count_singleton] at qq
  split_ifs at qq <;> grind
end Board
end EFX
