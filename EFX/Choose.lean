import EFX.Live
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
structure Opt (F : Bags G) (P : Finset G → Prop) (M : Bags G) (Y : Alloc n G) : Prop where
  fit : r.Fit (M+F) Y
  good : ∀ x ∈ M, P x
  length : ∀ N : Bags G, (∀ x ∈ N, P x) → r.Feas (N+F) → N.card ≤ M.card
  rank : ∀ N : Bags G, (∀ x ∈ N, P x) → ∀ Z, r.Fit (N+F) Z → M.card = N.card → r.val Z ≤ r.val Y
theorem optimize (F : Bags G) (P : Finset G → Prop) (ex : r.Feas F) :
    ∃ M Y, r.Opt F P M Y := by
  let Q (Z : Alloc n G) := ∃ N, (∀ x ∈ N, P x) ∧ r.Fit (N+F) Z
  let W (Z : Alloc n G) := toLex ((used Z).card,r.val Z)
  obtain ⟨Z,h⟩ := ex
  obtain ⟨Y,⟨M,g,f⟩,mx⟩ := best Q W ⟨Z,0,by simp,by simpa using h⟩
  refine ⟨M,Y,f,g,?_,?_⟩
  · rintro N gn ⟨U,u⟩
    apply le_of_not_gt; intro lt
    exact (mx U ⟨N,gn,u⟩).not_gt (Prod.Lex.left _ _ (show (used Y).card < (used U).card by
      rw [f.2,u.2]; simp only [Multiset.card_add]; omega))
  · intro N gn U u len
    apply le_of_not_gt; intro lt
    apply (mx U ⟨N,gn,u⟩).not_gt
    unfold W
    have eq : (used Y).card = (used U).card := by rw [f.2,u.2]; simp [len]
    rw [eq]; exact Prod.Lex.right _ lt
abbrev Best := r.Opt 0 r.Loser
def Mark (s a) := r.Top s ∧ r.Mate s a
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}
variable {P : Finset G → Prop} {F : Bags G}
theorem Opt.block (o : r.Opt F P M Y) {K} (e : M = K+{a})
    (h : r.Fit (K+{b}+F) Z) (win : r.val Y < r.val Z) : ¬P b := by
  intro p
  apply win.not_ge
  apply o.rank _ _ _ h (by rw [e]; simp)
  intro x hx
  rcases Multiset.mem_add.mp hx with q|q
  · exact o.good x (by rw [e]; simp [q])
  · rwa [Multiset.mem_singleton.mp q]

theorem peel {A : Bags G} {x} (h : x ∈ A) : ∃ P : Bags G, A = P + {x} := by
  obtain ⟨P,e⟩ := Multiset.exists_cons_of_mem h
  exact ⟨P,by rw [e,add_comm,Multiset.singleton_add]⟩
theorem Opt.base (o : r.Best M Y) : r.Fit M Y := by simpa using o.fit
theorem loserEdge (l : r.Loser a) : r.Edge a := l.choose_spec.1.edge

theorem Opt.mark (o : r.Best M Y) (m : a ∈ M) (w : r.Beats b a) :
    ∃ d, r.Mark d a ∧ (d = b ∨ r.Mark d b) := by
  obtain ⟨K,e⟩ := peel m
  have l := o.base
  rw [e] at l
  obtain ⟨d,U,u,f,_,win⟩ := w.swap l
  have no := o.block e (by simpa using f : r.Fit (K+{d}+0) U) win
  rcases u with ⟨rfl,_⟩|ad
  · exact ⟨_,⟨⟨⟨_,w.1.flip⟩,no⟩,w.1.flip⟩,.inl rfl⟩
  have top : r.Top d := ⟨w.1.live ad (f.incl (Multiset.le_add_left ..)),no⟩
  have pk : r.Pack a b d :=
    ⟨w.1.edge,w.1.flip.edge,w.1.dis,ad,top.insert w.1.fit (by simp)⟩
  exact ⟨_,⟨top,_,pk.back.flip⟩,.inr ⟨top,_,pk.flip.back.flip⟩⟩
theorem Opt.marked (o : r.Best M Y) (m : a ∈ M) : ∃ d, r.Mark d a := by
  obtain ⟨b,w⟩ := o.good a m
  obtain ⟨d,u,_⟩ := o.mark m w
  exact ⟨d,u⟩
theorem Opt.displace (o : r.Best M Y) (m : a ∈ M) (s : r.Mark b a) :
    ∃ N, M = N + {a} ∧ N.card = 2 ∧ ∀ c ∈ N, ¬ r.Mark b c := by
  obtain ⟨N,Z,l⟩ := r.optimize {b} r.Loser (Pair.one s.2.fit)
  have nm : N ≤ M := by
    rw [Multiset.le_iff_count]
    intro x
    by_contra! more
    have nx := extra more
    have xx : x ≠ b := by rintro rfl; exact s.1.2 (l.good _ nx)
    have diff : M.count x < (N+{b}).count x := by rw [Multiset.count_add]; omega
    rcases exchange l.fit o.base diff with aug|⟨z,A,B,U,V,neg,pa,pb,u,v,_,win⟩
    · have bound := o.length (M+{x}) (by
        intro j hj
        rcases Multiset.mem_add.mp hj with h|h
        · exact o.good _ h
        · rw [Multiset.mem_singleton.mp h]; exact l.good _ nx) (by simpa using aug)
      simp at bound
    have zM := extra neg
    rcases win with w|w
    · obtain ⟨K,ek⟩ := peel nx
      have eq : A = K+{b} := add_right_cancel (pa.symm.trans (by rw [ek,add_right_comm]))
      rw [eq,add_right_comm] at u
      exact l.block ek u w (o.good z zM)
    · exact o.block pb (by simpa using v : r.Fit (B+{x}+0) V) w (l.good _ nx)
  have gone : ∀ c ∈ N, ¬r.Mark b c := by
    intro c mc t
    obtain ⟨A,e⟩ := peel mc
    have f := l.fit
    rw [e,add_right_comm] at f
    obtain ⟨d,U,q,dU,_,w⟩ := (s.1.win t.2.flip).swap f
    have ad := q.resolve_left fun v => v.2 (by simp [v.1])
    rw [add_right_comm] at dU
    have live := t.2.flip.live ad (dU.incl ((Multiset.le_add_left _ _).trans (Multiset.le_add_right ..)))
    have top : r.Top d := ⟨live,l.block e dU w⟩
    obtain ⟨X,i,k,ci,_,_⟩ := t.2.fit.free (by simp)
    exact disjoint_left.mp ad.2.2 (s.1.fav ci) (top.fav ci)
  have an : a ∉ N := fun e => gone _ e s
  obtain ⟨K,e⟩ := peel m
  have sub : N ≤ K := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases eq : z = a
    · subst z; rw [Multiset.count_eq_zero_of_notMem an]; omega
    · have q := Multiset.le_iff_count.mp nm z; simpa only [e,Multiset.count_add,
        Multiset.count_singleton,if_neg eq,add_zero] using q
  have le := o.base.bound
  rw [e,Multiset.card_add,Multiset.card_singleton] at le
  have ke := l.length K (fun z hz => o.good _ (by rw [e]; simp [hz]))
    (s.1.insert (o.base.incl (by rw [e]; exact Multiset.le_add_right ..)) (by omega))
  have kn := Multiset.eq_of_le_of_card_le sub ke
  subst K
  refine ⟨N,e,?_,gone⟩
  by_contra bad
  have sm : M.card < 3 := by rw [e,Multiset.card_add,Multiset.card_singleton]; omega
  have := l.length M o.good (s.1.insert ⟨_,o.base⟩ sm)
  rw [e,Multiset.card_add,Multiset.card_singleton] at this
  omega

end Board
end EFX
