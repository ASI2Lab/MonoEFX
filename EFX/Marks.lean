import EFX.Choose
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}

theorem selected (r : Board n G) : ∃ M Y, r.Best M Y ∧ M.card = 3 := by
  obtain ⟨Z,k,_⟩ := blank r
  obtain ⟨M,Y,o⟩ := r.optimize 0 r.Loser ⟨_,k⟩
  obtain ⟨a,b,m⟩ := Mate.start r
  have ex : ∃ x, r.Loser x ∧ r.Single x := by
    rcases m.compare with t|t
    · exact ⟨_,⟨_,t⟩,Pair.one m.flip.fit⟩
    · exact ⟨_,⟨_,t⟩,Pair.one m.fit⟩
  obtain ⟨x,lx,sx⟩ := ex
  have len := o.length {x} (fun z h => (Multiset.mem_singleton.mp h).symm ▸ lx) (by simpa [Single] using sx)
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < M.card by simp at len; omega)
  obtain ⟨b,t⟩ := o.marked hz
  obtain ⟨_,e,q,_⟩ := o.displace hz t
  exact ⟨_,_,o,by rw [e,Multiset.card_add,q,Multiset.card_singleton]⟩
theorem Opt.uniq (o : r.Best M Y) (ma : a ∈ M) (mk : r.Mark b a) (mc : c ∈ M)
    (q : r.Mark b c) : c = a := by
  obtain ⟨N,e,_,h⟩ := o.displace ma mk
  rw [e] at mc
  exact Multiset.mem_singleton.mp ((Multiset.mem_add.mp mc).resolve_left fun u => h c u q)
theorem Opt.once (o : r.Best M Y) (ma : a ∈ M) : M.count a = 1 := by
  obtain ⟨b,t⟩ := o.marked ma
  obtain ⟨N,e,_,h⟩ := o.displace ma t
  rw [e,Multiset.count_add,Multiset.count_eq_zero_of_notMem (show a ∉ N from fun u => h a u t)]
  simp
theorem Opt.apart (o : r.Best M Y) (ma : a ∈ M) (mb : b ∈ M)
    (ab : a ≠ b) : ¬r.Mate a b := by
  have no (x y) (hx : x ∈ M) (hy : y ∈ M) (ne : x ≠ y) (w : r.Beats y x) : False := by
    obtain ⟨d,u,e⟩ := o.mark hx w
    rcases e with rfl|k
    · exact u.1.2 (o.good _ hy)
    · exact ne (o.uniq hy k hx u)
  intro m
  rcases m.compare with w|w
  · exact no _ _ mb ma ab.symm w
  · exact no _ _ ma mb ab w
theorem Opt.both (o : r.Best M Y) (ma : a ∈ M) (mb : b ∈ M) (ne : a ≠ b) : r.Pair a b := by
  obtain ⟨N,e⟩ := peel ma
  rw [e] at mb
  have q : b ∈ N := (Multiset.mem_add.mp mb).resolve_right fun h => ne (Multiset.mem_singleton.mp h).symm
  exact Pair.rev (o.base.incl (by rw [e]; exact add_le_add_left (Multiset.singleton_le.mpr q) _))
theorem Opt.miss (o : r.Best M Y) (ma : a ∈ M) {i} (hi : r.Core i) : r.fav i ∉ a := by
  obtain ⟨b,t⟩ := o.marked ma
  exact disjoint_left.mp t.2.dis (t.1.fav hi)
theorem Opt.meet (o : r.Best M Y) (ma : a ∈ M) (mb : b ∈ M) (ne : a ≠ b) :
    ¬Disjoint a b := by
  intro d
  obtain ⟨Z,i,k,hi,fr,_⟩ := (o.both ma mb ne).free (by simp)
  have x := loserEdge (o.good a ma)
  have y := loserEdge (o.good b mb)
  obtain ⟨t,h,u⟩ := through x y d (r.favMem i) (o.miss ma hi) (o.miss mb hi)
  exact o.apart ma mb ne ⟨t,x,y,d,h,_,k.take hi fr h.1 u⟩

structure Center (r : Board n G) (w : G) : Prop where
  mem : w ∈ r.O
  core : ∀ i, r.Core i → r.fav i = w
  existsCore : ∃ i, r.Core i
theorem center {w : G} (ca : r.Top a) (cb : r.Top b) (ne : a ≠ b)
    {i} (hi : r.Core i) (e : r.fav i = w) : r.Center w := by
  subst w
  refine ⟨r.favMem _,fun j hj => ?_,i,hi⟩
  by_contra diff
  have eq (d) (l : r.Top d) : ({r.fav j,r.fav i} : Finset G) = d := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (l.fav hj) (singleton_subset_iff.mpr (l.fav hi))
    · rw [l.edge.1]; simp [diff]
  exact ne ((eq _ ca).symm.trans (eq _ cb))
variable {w : G}
theorem Center.hits (h : r.Center w) (u : r.Top a) : w ∈ a := by
  obtain ⟨i,k⟩ := h.existsCore
  rw [← h.core i k]; exact u.fav k
theorem Center.fill (h : r.Center w) (s : r.Edge a) (wa : w ∈ a)
    (pair : r.Pair b c) : r.Feas ({b}+{c}+{a}) := by
  obtain ⟨Z,i,k,hi,fr,_⟩ := pair.free (by simp)
  exact ⟨_,k.take hi fr s (by rw [h.core i hi]; exact wa)⟩
theorem Center.pack (h : r.Center w) (s : r.Edge a) (wa : w ∈ a)
    (eb : r.Edge b) (ec : r.Edge c) (ab : Disjoint a b) (ac : Disjoint a c)
    (bc : Disjoint b c) (pair : r.Pair b c) : r.Pack a b c :=
  ⟨s,eb,ab,⟨ec,ac,bc⟩,by rw [show ({a}:Bags G)+{b}+{c} = {b}+{c}+{a} by ac_rfl]
                         exact h.fill s wa pair⟩

end Board
end EFX
