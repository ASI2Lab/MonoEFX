import EFX.Color
import EFX.Intersection
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX.Board
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {r : Board n G} {a b c d e t : Finset G}

-- Every feasible two-entry list admits an entire star of third entries.
theorem Pair.starExtension (p : r.Pair a b) :
    ∃ h ∈ r.O, ∀ e, r.Edge e → h ∈ e → r.Feas ({a}+{b}+{e}) := by
  obtain ⟨Y,i,k,hi,fr,_⟩ := Feas.free p (by simp)
  exact ⟨_,r.favMem i,fun _ he h => ⟨_,k.take hi fr he h⟩⟩

-- A singleton can take one of the entries of any feasible pair.
theorem Single.addEither (s : r.Single a) (p : r.Pair b c) : r.Pair a b ∨ r.Pair a c := by
  obtain ⟨Y,k⟩ := s
  obtain ⟨Z,l⟩ := p
  obtain ⟨v,U,hv,w⟩ := extend k l (by simp)
  rcases Multiset.mem_add.mp (extra hv) with hv|hv
  · obtain rfl := Multiset.mem_singleton.mp hv
    exact .inl ⟨U,w⟩
  · obtain rfl := Multiset.mem_singleton.mp hv
    exact .inr ⟨U,w⟩

-- Cancel a common entry. At least one of the two remaining copies augments the pair.
theorem Pair.addEither (p : r.Pair a b) (q : r.Feas ({a}+{c}+{d})) :
    r.Feas ({a}+{b}+{c}) ∨ r.Feas ({a}+{b}+{d}) := by
  obtain ⟨Y,k⟩ := p
  obtain ⟨Z,l⟩ := q
  obtain ⟨e,U,more,w⟩ := extend k l (by simp)
  have h : e = c ∨ e = d := by
    by_contra! bad
    simp only [Multiset.count_add,Multiset.count_singleton,if_neg bad.1,if_neg bad.2] at more
    omega
  rcases h with rfl | rfl
  · exact .inl ⟨U,w⟩
  · exact .inr ⟨U,w⟩

-- If c were dead, at least one old entry would be incompatible with it.
theorem blockedSide (m : r.Mate a b) (q : r.Away a b c) (no : ¬r.Live c)
    {h : G} (ho : h ∈ r.O) (ha : h ∉ a)
    (star : ∀ e, r.Edge e → h ∈ e → r.Feas ({a}+{b}+{e})) : ¬r.Pair a c := by
  intro ac
  have hc : h ∉ c := fun h => no ⟨a,b,(show r.Pack a b c from
    ⟨m.edge,m.flip.edge,m.dis,q,star c q.1 h⟩).back.flip⟩
  obtain ⟨e,w,he⟩ := through m.edge q.1 q.2.1 ho ha hc
  rcases ac.addEither (star e w.1 he) with ab|ae
  · exact no ⟨a,b,(show r.Pack a c b from
      ⟨m.edge,q.1,q.2.1,⟨m.flip.edge,m.dis,q.2.2.symm⟩,ab⟩).flip⟩
  · exact no ⟨a,e,(show r.Pack a c e from ⟨m.edge,q.1,q.2.1,w,ae⟩).flip⟩

-- An intersecting family containing an entire star is that star.
theorem starHits (ec : r.Edge c) (no : ¬r.Live c) (once : ¬r.Pair c c)
    {h : G} (ho : h ∈ r.O) (hc : h ∉ c)
    (star : ∀ e, r.Edge e → h ∈ e → r.Pair c e)
    (ed : r.Edge d) (cd : Disjoint c d) (p : r.Pair c d) : h ∈ d := by
  by_contra hd
  obtain ⟨e,w,he⟩ := through ec ed cd ho hc hd
  apply companionsMeet (O := r.O) (u := c) (d := d) (e := e) (by rw [r.seven]; decide)
    ec ed w.1 (r.Pair c) (fun x y => r.Feas ({c}+{x}+{y})) once
    _ _ _ _ cd w.2.1 p (star e w.1 he) w.2.2
  · exact fun f => f.sub (by rw [add_right_comm]; exact Multiset.le_add_right ..)
  · exact fun f ef cf df fit => no ⟨d,f,ec,ed,cd,⟨ef,cf,df⟩,fit⟩
  · exact fun fit => fit.starExtension
  · intro ce twice
    rw [add_right_comm]
    exact (ce.addEither twice).elim id id

theorem impossibleSide (pack : r.Pack a b t) (q : r.Away a b c) (single : r.Single c)
    (no : ¬r.Live c) (inc : ¬r.Pair a c) : False := by
  have m : r.Mate a b := ⟨t,pack⟩
  have mt : r.Mate a t := ⟨b,pack.back⟩
  have transfer : ∀ {e}, r.Pair a e → r.Pair c e :=
    fun z => (single.addEither z).resolve_left (fun h => inc h.rev)
  have once : ¬r.Pair c c := fun p => inc (((Pair.one m.fit).addEither p).elim id id)
  obtain ⟨h,ho,star⟩ := Pair.starExtension mt.fit
  have take : ∀ e, r.Edge e → h ∈ e → r.Pair a e := by
    intro e he v
    exact (star e he v).sub (by rw [add_right_comm]; exact Multiset.le_add_right ..)
  have hc : h ∉ c := fun w => inc (take c q.1 w)
  have hits {d} (ed : r.Edge d) (cd : Disjoint c d) (p : r.Pair c d) :=
    starHits q.1 no once ho hc (fun e he v => transfer (take e he v)) ed cd p
  have hb := hits m.flip.edge q.2.2.symm (transfer m.fit)
  -- The three residual vertices are t and the spare g.
  obtain ⟨T,len,total,iff⟩ := space m
  have ct := ((iff c).mp q).2
  have tt := ((iff t).mp pack.2.2.2.1).2
  obtain ⟨g,gg⟩ := card_eq_one.mp (show (T \ t).card = 1 by
    rw [card_sdiff_of_subset tt,len,mt.flip.edge.1])
  have ⟨inT,gt⟩ := mem_sdiff.mp (show g ∈ T \ t by rw [gg]; simp)
  have incl := le_of_eq total |>.trans (val_le_iff.mpr (subset_univ _))
  have go : g ∈ r.O := by
    change g ∈ r.O.val
    rw [← total]
    exact Multiset.mem_add.mpr (.inr inT)
  have ga : g ∉ a := fun h => sep incl (Multiset.mem_add.mpr (.inl h)) inT
  have gb : g ∉ b := fun h => sep incl (Multiset.mem_add.mpr (.inr h)) inT
  have ht := disjoint_left.mp pack.2.2.2.1.2.2 hb
  have ha := disjoint_left.mp m.dis.symm hb
  let u := ({h,g} : Finset G)
  have eu : r.Edge u := ⟨by simp [u,show h ≠ g from fun eq => gb (eq ▸ hb)],by
    intro z hz; simp [u] at hz; rcases hz with rfl|rfl; exact ho; exact go⟩
  have pk : r.Pack a t u := ⟨mt.edge,mt.flip.edge,mt.dis,
    ⟨eu,by simp [disjoint_left,u]; grind,by simp [disjoint_left,u]; grind⟩,star u eu (by simp [u])⟩
  obtain ⟨d,e,dx,ex,de⟩ := Mate.rest (show r.Mate t u from ⟨a,pk.flip.back⟩)
  -- Augment the single c by one of the residual pair. Either one misses h.
  have blocked (v) (w : r.Away t u v) : ¬r.Pair c v := by
    intro p
    have cv : Disjoint c v := by
      apply disjoint_left.mpr
      intro z zc zv
      have zz := mem_sdiff.mpr ⟨ct zc,disjoint_left.mp w.2.1.symm zv⟩
      rw [gg] at zz
      exact disjoint_left.mp w.2.2 (by simp [u,mem_singleton.mp zz]) zv
    exact disjoint_left.mp w.2.2 (by simp [u]) (hits w.1 cv p)
  exact (single.addEither de).elim (blocked _ dx) (blocked _ ex)

theorem Mate.live (m : r.Mate a b) (q : r.Away a b c) (single : r.Single c) : r.Live c := by
  by_contra no
  obtain ⟨h,ho,star⟩ := Pair.starExtension m.fit
  by_cases ha : h ∈ a
  · exact impossibleSide m.flip.choose_spec q.flip single no
      (blockedSide m.flip q.flip no ho (disjoint_left.mp m.dis ha)
        (by rw [add_comm ({b} : Bags G)]; exact star))
  · exact impossibleSide m.choose_spec q single no (blockedSide m q no ho ha star)

end EFX.Board
