import EFX.Two
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 1800000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]

/-- A seven-good instance has two acceptable outcomes before the last insertion.
The multiset equations track the goods themselves, including those valued at zero. -/
def SevenResult (p : Pref n G) (O : Finset G) (L : Bags G) (X : Alloc n G) : Prop :=
  ∃ Y : Alloc n G, Fair p Y ∧
    (∀ i, (∀ g ∈ O, p.u i {g} ≤ p.u i (Y i)) ∧
      (X i ∈ L → p.u i (X i) ≤ p.u i (Y i))) ∧
    (∀ i, Y i ≠ ∅) ∧ (∀ b ∈ L, b ∈ stock Y) ∧
    (goods (stock Y) = univ.val ∨
     ∃ (g : G) (s : Fin n), g ∈ O ∧ goods (stock Y) + {g} = univ.val ∧
       Y s ∈ L ∧ (Y s).card = 1 ∧ (∀ i, p.u i (Y s) ≤ p.u i (Y i)) ∧
       ∃ a b c : Finset G, a.card = 2 ∧ b.card = 2 ∧ c.card = 2 ∧
         a.val + b.val + c.val + {g} = O.val ∧ stock Y = L + {a} + {b} + {c})

/-- The global proof only needs an unrestricted complete allocation. -/
theorem SevenResult.toDone {p : Pref n G} {O : Finset G} {L : Bags G} {X : Alloc n G}
    (h : SevenResult p O L X) : Done p := by
  obtain ⟨Y,f,bounds,_,_,full|⟨g,s,go,ge,_,len,hs,_⟩⟩ := h
  · exact ⟨Y,full,f⟩
  · have og : g ∉ Y s := fun k => sep ge.le (subm (part (has Y s)) k) (by simp)
    have safe := addSafe p Y og hs (fun i => (bounds i).1 g go) len.le
    let U := Function.update Y s (insert g (Y s))
    have up (i) : p.u i (Y i) ≤ p.u i (U i) := by
      by_cases e : i = s
      · subst i; simpa [U] using p.mono s (subset_insert g (Y s))
      · simp [U,e]
    refine ⟨U,?_,?_⟩
    · have q := congrArg goods (upd Y s (insert g (Y s)))
      rw [gadd,gone,gadd,gone,ins og,← add_assoc,add_right_comm _ (Y s).val,ge] at q
      exact add_right_cancel q
    · intro l hl
      rcases changed (upd Y s (insert g (Y s))) hl with h|rfl
      · exact (f _ h).up up
      · exact safe.up up

structure Board (n : ℕ) (G : Type) [Fintype G] [DecidableEq G] where
  p : Pref n G
  O : Finset G
  L : Bags G
  X : Alloc n G
  seven : O.card = 7
  size : L.card + 3 = n
  single : ∀ b ∈ L, Finset.card b = 1
  cover : goods L + O.val = univ.val
  initial : ∃ x y z : Finset G, x.card = 2 ∧ y.card = 2 ∧ z.card = 2 ∧
    x.val + y.val + z.val ≤ O.val ∧ stock X = L + {x} + {y} + {z}
  floor : ∀ i, ∀ g ∈ O, p.u i {g} ≤ p.u i (X i)
  fail : ¬ SevenResult p O L X
theorem split3 {B : Type} {P : Multiset B} (h : P.card = 3) :
    ∃ x y z, P = {x} + {y} + {z} := by
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < P.card by omega)
  obtain ⟨A,e⟩ := Multiset.exists_cons_of_mem hx
  rw [← Multiset.singleton_add] at e
  subst P
  simp only [Multiset.card_add,Multiset.card_singleton] at h
  obtain ⟨y,hy⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < A.card by omega)
  obtain ⟨B,e⟩ := Multiset.exists_cons_of_mem hy
  rw [← Multiset.singleton_add] at e
  subst A
  simp only [Multiset.card_add,Multiset.card_singleton] at h
  obtain ⟨z,rfl⟩ := Multiset.card_eq_one.mp (show B.card = 1 by omega)
  exact ⟨x,y,z,(add_assoc ..).symm⟩

theorem board {p : Pref n G} (hn : 0 < n) (hm : Fintype.card G ≤ n+4)
    (fail : ¬Done p) : Nonempty (Board n G) := by
  obtain ⟨X,⟨leg,f⟩,opt⟩ := existsOpt p
  have m : ¬univ.val ≤ goods (stock X) := fun k => fail ⟨X,le_antisymm leg k,f⟩
  rw [Multiset.le_iff_count] at m
  push Not at m
  obtain ⟨g,hg⟩ := m
  have h : Hard p X g := by
    refine ⟨f,Multiset.le_iff_count.mpr fun a => ?_,opt,fail,hm⟩
    rw [Multiset.count_add,Multiset.count_singleton]
    split
    · subst a; exact hg
    · simpa using Multiset.le_iff_count.mp leg a
  obtain ⟨a,ha,_⟩ := h.fromSource ⟨0,hn⟩
  obtain ⟨_,i,_,_,_,_,bad,_⟩ := h.other ha
  obtain ⟨b,hb,path⟩ := h.fromSource i
  have ne : a ≠ b := by rintro rfl; contradiction
  have ex : ∃ c, c ≠ a ∧ c ≠ b ∧ 2 ≤ (X c).card := by
    by_contra! no
    rcases lt_or_gt_of_ne ne with l|l
    · exact two h l ha hb fun j x y => Nat.le_of_lt_succ (no j x y)
    · exact two h l hb ha fun j y x => Nat.le_of_lt_succ (no j x y)
  obtain ⟨c,ca,cb,hc⟩ := ex
  let L := (univ \ {a,b,c}).val.map X
  have dec : stock X = L + {X a} + {X b} + {X c} := by
    have de : (univ : Finset (Fin n)).val =
        (univ \ {a,b,c}).val + {a} + {b} + {c} := by
      let S : Finset (Fin n) := {a,b,c}
      have e := plus (show Disjoint (univ \ S) S from disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2)
      rw [sdiff_union_of_subset (subset_univ _)] at e
      have se : S.val = {c} + {b} + {a} := by
        unfold S
        rw [ins (by simp [ne,ca.symm] : a ∉ ({b,c} : Finset (Fin n))),ins (by simp [cb.symm] : b ∉ ({c} : Finset (Fin n)))]
        rfl
      rw [se] at e
      exact e.trans (by unfold S; ac_rfl)
    unfold stock; rw [de]; simp [L]
  have len := sizeS X
  rw [dec] at len
  simp only [Multiset.card_add,Multiset.card_singleton] at len
  have minL : ∀ b ∈ L, 0 < Finset.card b := by
    intro d hd
    obtain ⟨j,rfl⟩ := memS.mp (show d ∈ stock X by rw [dec]; simp [hd])
    exact card_pos.mpr (h.nonempty j)
  have count (P : Bags G) (u : ∀ d ∈ P, 0 < Finset.card d) :
      P.card ≤ (goods P).card ∧ (P.card = (goods P).card → ∀ d ∈ P, Finset.card d = 1) := by
    induction P using Multiset.induction_on with
    | empty => simp
    | @cons x s ih =>
      rw [← Multiset.singleton_add] at *
      have k := u x (by simp)
      obtain ⟨v,t⟩ := ih fun y hy => u y (by simp [hy])
      simp only [gadd,gone,Multiset.card_add,Multiset.card_singleton,Finset.card_val]
      refine ⟨by omega, fun e d hd => ?_⟩
      simp only [Multiset.mem_add,Multiset.mem_singleton] at hd
      rcases hd with rfl|hd
      · omega
      · exact t (by omega) _ hd
  obtain ⟨lb,sl⟩ := count L minL
  have room := h.room
  rw [dec] at room
  simp only [gadd,gone] at room
  have bound := Multiset.card_le_card room
  simp only [Multiset.card_add,Multiset.card_singleton,Finset.card_val,card_univ] at bound
  have la := h.large ha
  have lb' := h.large hb
  let M := (X a).val + (X b).val + (X c).val + {g}
  have me : goods L + M = univ.val := by
    apply Multiset.eq_of_le_of_card_le
    · simpa [M,add_assoc] using room
    · simp only [M,Multiset.card_add,Multiset.card_singleton,Finset.card_val,card_univ]; omega
  have nd : M.Nodup := (Multiset.nodup_add.mp (me.symm ▸ (univ : Finset G).nodup :
      (goods L + M).Nodup)).2.1
  let O : Finset G := ⟨M,nd⟩
  refine ⟨⟨p,O,L,X,?_,by omega,sl (by omega),me,
    ⟨X a,X b,X c,by omega,by omega,by omega,Multiset.le_add_right ..,dec⟩,?_,fun res => fail res.toDone⟩⟩
  · change M.card = 7
    simp only [M,Multiset.card_add,Multiset.card_singleton,Finset.card_val]; omega
  · intro j d hd
    have q (k) (hk : 2 ≤ (X k).card) (hd' : d ∈ X k) : p.u j {d} ≤ p.u j (X j) :=
      f _ (has X k) j _ ⟨singleton_subset_iff.mpr hd',fun e => by have := card_le_card e; simp at this; omega⟩
    change d ∈ M at hd
    simp only [M,Multiset.mem_add,mem_val,Multiset.mem_singleton] at hd
    rcases hd with ((x|x)|x)|rfl
    · exact q _ la x
    · exact q _ lb' x
    · exact q _ hc x
    · exact h.floor j
end EFX
