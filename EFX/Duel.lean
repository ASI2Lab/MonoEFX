import EFX.Pack
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
def Test (a b : Finset G) (Y : Alloc n G) :=
  (∃ t, r.Away a b t ∧ r.Fit ({a}+{b}+{t}) Y) ∨
  (∃ d e, r.Away a b d ∧ r.Away a b e ∧ r.Fit ({a}+{d}+{e}) Y) ∨
  (∃ d e, r.Away a b d ∧ r.Away a b e ∧ r.Fit ({b}+{d}+{e}) Y)
def Beats (b a : Finset G) :=
  r.Mate a b ∧ ∃ d e Y, r.Away a b d ∧ r.Away a b e ∧ r.Fit ({b}+{d}+{e}) Y ∧
    ∀ U, r.Test a b U → r.val U ≤ r.val Y
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}

theorem Test.flip (t : r.Test a b Y) : r.Test b a Y := by
  rcases t with ⟨c,ac,k⟩|⟨d,e,u,v,k⟩|⟨d,e,u,v,k⟩
  · exact .inl ⟨c,ac.flip,by rw [add_comm ({b} : Bags G)]; exact k⟩
  · exact .inr (.inr ⟨d,e,u.flip,v.flip,k⟩)
  · exact .inr (.inl ⟨d,e,u.flip,v.flip,k⟩)
theorem three (a b c : Finset G) : (({a} : Bags G)+{b}+{c}).card = 3 := by simp

theorem blocked (m : r.Mate a b) (t : r.Away a b c) (k : r.Fit ({a}+{b}+{c}) Y)
    (mx : ∀ U, r.Test a b U → r.val U ≤ r.val Y) : False := by
  obtain ⟨T,len,eq,iff⟩ := space m
  have cs := ((iff c).mp t).2
  have z := k.full (three ..)
  rw [← add_assoc, ← add_assoc] at z
  have nz (i) : Y i ≠ ∅ := by
    intro q
    have := k.size
    rw [three] at this
    have := card_pos.mpr (show (vacant Y).Nonempty from ⟨i,by simp [vacant,q]⟩)
    omega
  have bounds (i) : (∀ g ∈ r.O, r.p.u i {g} ≤ r.p.u i (Y i)) ∧
      (r.X i ∈ r.L → r.p.u i (r.X i) ≤ r.p.u i (Y i)) := by
    have ok := (k.1 i).resolve_left (nz i)
    exact ⟨ok.1,fun h => ok.2 (fun no => no h)⟩
  have plusG : goods r.L + a.val + b.val + T.val = univ.val := by
    rw [add_assoc,add_assoc,← add_assoc a.val,eq,r.cover]
  obtain ⟨j,hj⟩ := memS.mp (show c ∈ stock Y by rw [z]; simp)
  have unsafeT : ¬ Safe r.p Y T := by
    intro good
    let Z := Function.update Y j T
    have up (i) : r.p.u i (Y i) ≤ r.p.u i (Z i) := by
      by_cases e : i = j
      · subst i; simpa [Z,hj] using r.p.mono j cs
      · simp [Z,e]
    have st : stock Z = r.L + {a} + {b} + {T} := by
      have q := upd Y j T
      rw [hj,z,add_right_comm _ ({c} : Bags G)] at q
      exact add_right_cancel q
    apply r.fail
    -- Case (i). Only the holder of the third pair changes her bundle.
    have nonempty (i) : Z i ≠ ∅ := by
      by_cases e : i = j
      · subst i; simpa [Z] using (nonempty_iff_ne_empty.mp (card_pos.mp (show 0 < T.card by omega)))
      · simpa [Z,e] using nz i
    refine ⟨Z,?_,fun i => ⟨fun g hg => ((bounds i).1 g hg).trans (up i),
        fun h => ((bounds i).2 h).trans (up i)⟩,nonempty,
        fun b hb => by rw [st]; simp [hb],
        .inl (by rw [st,gadd,gadd,gadd,gone,gone,gone]; exact plusG)⟩
    intro l hl
    rw [st] at hl
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hl
    rcases hl with ((hl|rfl)|rfl)|rfl
    · exact small _ _ (r.single _ hl).le
    · exact (k.free (three ..) m.edge).up up
    · exact (k.free (three ..) m.flip.edge).up up
    · exact good.up up
  unfold Safe at unsafeT
  push Not at unsafeT
  obtain ⟨i,d,hd,want⟩ := unsafeT
  have ds : d.card = 2 := by
    have := card_lt_card hd
    rw [len] at this
    by_contra l
    have ne : d ≠ ∅ := by intro q; rw [q] at want; exact want.not_ge (r.p.empty ..)
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show d.card = 1 by omega)
    have sub : T ⊆ r.O := val_le_iff.mp (by rw [← eq]; exact Multiset.le_add_left ..)
    exact want.not_ge (k.safe1 (three ..) i x (sub (singleton_subset_iff.mp hd.1)))
  have ad := (iff d).mpr ⟨ds,hd.1⟩
  obtain ⟨s,hs,way⟩ := source r.p.u Y (fun U e up => mx U (.inl ⟨c,t,k.raise (three ..) e up⟩)) i
  have ys := has Y s
  rw [z] at ys
  simp only [Multiset.mem_add,Multiset.mem_singleton] at ys
  by_cases out : Y s ∈ r.L
  · obtain ⟨g,hg⟩ := card_eq_one.mp (show (T \ c).card = 1 by
      rw [card_sdiff_of_subset cs,len,t.1.1])
    have rem : c.val + {g} = T.val := by
      have pr := plus (show Disjoint c (T \ c) from disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx)
      rw [union_sdiff_of_subset cs,hg] at pr
      exact pr.symm
    have ge : goods (stock Y) + {g} = univ.val := by
      rw [z,gadd,gadd,gadd,gone,gone,gone,add_assoc,rem]; exact plusG
    have go : g ∈ r.O := by
      have l : T.val ≤ r.O.val := by rw [← eq]; exact Multiset.le_add_left ..
      apply subm l; rw [← rem]; simp
    -- Case (ii). Keep the unenvied singleton intact until the final insertion.
    apply r.fail
    refine ⟨Y,?_,bounds,nz,fun b hb => by rw [z]; simp [hb],
      .inr ⟨g,s,go,ge,out,r.single _ out,fun i => le_of_not_gt (hs i),
        a,b,c,m.edge.1,m.flip.edge.1,t.1.1,by rw [add_assoc,rem,eq],z⟩⟩
    intro l hl
    rw [z] at hl
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hl
    rcases hl with ((hl|rfl)|rfl)|rfl
    · exact small _ _ (r.single _ hl).le
    · exact k.free (three ..) m.edge
    · exact k.free (three ..) m.flip.edge
    · exact k.free (three ..) t.1
  obtain ⟨U,u,up,win⟩ := move r.p.u Y way want
  apply (ahead r.p.u Y win fun j _ => up j).not_ge
  apply mx
  rw [z] at u
  have hu := k.okUp up nz
  have aux (x y z : Finset G) (hx : r.Edge x) (hy : r.Edge y) (hz : r.Edge z)
      (q : stock U = r.L + ({x}+{y}+{z})) : r.Fit ({x}+{y}+{z}) U := by
    apply Fit.ofFull hu q
    intro l hl
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hl
    rcases hl with (rfl|rfl)|rfl
    · exact hx.ne
    · exact hy.ne
    · exact hz.ne
  rcases ys with ((h|h)|h)|h
  · contradiction
  · rw [h] at u
    exact .inr (.inr ⟨c,d,t,ad,aux _ _ _ m.flip.edge t.1 ad.1
      (add_right_cancel (u.trans (by ac_rfl)))⟩)
  · rw [h] at u
    exact .inr (.inl ⟨c,d,t,ad,aux _ _ _ m.edge t.1 ad.1
      (add_right_cancel (u.trans (by ac_rfl)))⟩)
  · rw [h] at u
    exact .inl ⟨d,ad,aux _ _ _ m.edge m.flip.edge ad.1
      (add_right_cancel (u.trans (by ac_rfl)))⟩

theorem Mate.compare (m : r.Mate a b) : r.Beats a b ∨ r.Beats b a := by
  obtain ⟨c,hc⟩ := m
  obtain ⟨Z,f⟩ := hc.2.2.2.2
  obtain ⟨Y,q,mx⟩ := best (r.Test a b) r.val ⟨Z,.inl ⟨c,hc.2.2.2.1,f⟩⟩
  rcases q with ⟨t,u,k⟩|⟨d,e,u,v,k⟩|⟨d,e,u,v,k⟩
  · exact (blocked ⟨c,hc⟩ u k mx).elim
  · exact .inl ⟨⟨c,hc.flip⟩,d,e,Y,u.flip,v.flip,k,fun U t => mx U t.flip⟩
  · exact .inr ⟨⟨c,hc⟩,d,e,Y,u,v,k,mx⟩
end Board
end EFX
