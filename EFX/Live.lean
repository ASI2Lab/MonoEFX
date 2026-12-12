import EFX.Insert
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}

theorem firstColor (m : r.Mate a b) (away : r.Away a b c)
    (no : ¬ r.Live c) (k : r.Fit ({a}+{b}) Y) {i} (hi : r.Core i) (fr : Y i = ∅)
    (avoidA : r.fav i ∉ a) : ¬r.Pair a c := by
  intro ac
  have miss : r.fav i ∉ c := by
    intro h
    have q : r.Pack a b c := ⟨m.edge,m.flip.edge,m.dis,away,_,k.take hi fr away.1 h⟩
    exact no ⟨_,_,q.back.flip⟩
  obtain ⟨Z,l⟩ := ac
  have e : (({a} : Bags G)+{b}).count c < (({a} : Bags G)+{c}).count c := by
    simp only [Multiset.count_add,Multiset.count_singleton,if_neg (away.1.not away.2.2.symm),if_pos rfl,if_true]; omega
  rcases insertOrSwap l k e with u|⟨d,P,Q,U,V,neg,_,q,_,v,keep,_⟩
  · have p : r.Pack a b c := ⟨m.edge,m.flip.edge,m.dis,away,u⟩
    exact no ⟨_,_,p.back.flip⟩
  have eq : d = b := by
    by_contra ne; simp only [Multiset.count_add,Multiset.count_singleton,if_neg ne] at neg; omega
  subst d
  rw [← add_right_cancel q] at v
  rw [add_comm] at v
  exact no (close v hi (keep i fr) away.1 m.edge away.2.1.symm miss avoidA)

theorem bottleneck (ea : r.Edge a) (ec : r.Edge c) (ac : Disjoint a c)
    (one : r.Single a) (other : r.Single c) (inc : ¬r.Pair a c) (no : ¬r.Live c) :
    ∃ h ∈ r.O, h ∉ c ∧ ∀ d, r.Edge d → Disjoint c d → r.Pair a d → h ∈ d := by
  obtain ⟨Y,i,f,hi,fr,all⟩ := one.free (by simp)
  have miss (j) (q : Y j = ∅) : r.fav j ∉ c :=
    fun l => inc ⟨_,f.take (all j q) q ec l⟩
  have same (j) (q : Y j = ∅) : r.fav j = r.fav i := by
    by_contra diff
    have ij : j ≠ i := by rintro rfl; contradiction
    have size : (insert (r.fav i) (insert (r.fav j) c)).card ≤ 4 := by
      have := card_insert_le (r.fav j) c
      have := card_insert_le (r.fav i) (insert (r.fav j) c)
      have := ec.1
      omega
    obtain ⟨g,hg,gg⟩ : ∃ g ∈ r.O, g ∉ insert (r.fav i) (insert (r.fav j) c) := by
      by_contra! q
      have := card_le_card q; rw [r.seven] at this; omega
    simp only [mem_insert,not_or] at gg
    let d := ({g,r.fav i} : Finset G)
    have ed : r.Edge d := ⟨by simp [d,gg.1],by
      intro x hx; simp [d] at hx; rcases hx with rfl|rfl; exact hg; exact r.favMem _⟩
    have dc : Disjoint c d := by
      have hh := miss i fr
      simp only [disjoint_left,d,mem_insert,mem_singleton]; grind
    obtain ⟨e,ae,je⟩ := through ec ed dc (r.favMem j) (miss _ q) (by simp [d,diff,Ne.symm gg.2.1])
    have k := (f.take hi fr ed (by simp [d])).take (all j q)
      (by rw [Function.update_of_ne ij]; exact q) ae.1 je
    have ex : r.Feas ({d}+{e}+{a}) := ⟨_,by rw [show ({d} : Bags G)+{e}+{a} = {a}+{d}+{e} by ac_rfl]; exact k⟩
    have l := replaceOne (ea.not ac) inc other ex
    rw [add_comm _ ({c} : Bags G),← add_assoc] at l
    exact no ⟨d,e,ec,ed,dc,ae,l⟩
  refine ⟨_,r.favMem i,miss i fr,fun d ed cd pair => ?_⟩
  obtain ⟨Z,z,sub⟩ := grow f pair
  obtain ⟨j,m⟩ := card_pos.mp (show 0 < (vacant Z).card by have t := z.size; simp at t; omega)
  have q := (mem_filter.mp (sub m)).2
  by_contra bad
  obtain ⟨e,ae,je⟩ := through ec ed cd (r.favMem j) (miss j q) (by rwa [same j q])
  have k := z.take (all j q) (mem_filter.mp m).2 ae.1 je
  have ex : r.Feas ({d}+{e}+{a}) := ⟨_,by rw [show ({d} : Bags G)+{e}+{a} = {a}+{d}+{e} by ac_rfl]; exact k⟩
  have l := replaceOne (ea.not ac) inc other ex
  rw [add_comm _ ({c} : Bags G),← add_assoc] at l
  exact no ⟨d,e,ec,ed,cd,ae,l⟩

theorem liveIf (pack : r.Pack a b d) (q : r.Away a b c) (single : r.Single c)
    (no : ¬r.Live c) (inc : ¬r.Pair a c) : False := by
  have m : r.Mate a b := ⟨d,pack⟩
  have mt : r.Mate a d := ⟨b,pack.back⟩
  obtain ⟨h,ho,hc,rule⟩ := bottleneck m.edge q.1 q.2.1 (Pair.one m.fit) single inc no
  have hb := rule b m.flip.edge q.2.2.symm m.fit
  obtain ⟨T,len,eq,iff⟩ := space m
  have ct := ((iff c).mp q).2
  have dt := ((iff d).mp pack.2.2.2.1).2
  obtain ⟨g,gg⟩ := card_eq_one.mp (show (T \ d).card = 1 by
    rw [card_sdiff_of_subset dt,len,mt.flip.edge.1])
  have gc : g ∈ c := by
    by_contra neg
    have sub : c ⊆ d := by
      intro x hx; by_contra bad
      have hh := mem_sdiff.mpr ⟨ct hx,bad⟩
      rw [gg] at hh; exact neg (mem_singleton.mp hh ▸ hx)
    have e := eq_of_subset_of_card_le sub (by rw [q.1.1,mt.flip.edge.1])
    subst c
    exact no ⟨_,mt.flip⟩
  have gd : g ∉ d := (mem_sdiff.mp (show g ∈ T \ d by rw [gg]; simp)).2
  have hd : h ∉ d := fun l => disjoint_left.mp pack.2.2.2.1.2.2 hb l
  have ha : h ∉ a := fun l => disjoint_left.mp m.dis l hb
  have ga : g ∉ a := fun l => disjoint_left.mp q.2.1 l gc
  let u : Finset G := {h,g}
  have eu : r.Edge u := ⟨by simp [u,show h ≠ g by rintro rfl; contradiction],by
    intro x hx; simp [u] at hx; rcases hx with rfl|rfl; exact ho; exact q.1.2 gc⟩
  have au : Disjoint a u := by simp [disjoint_left,u]; grind
  have du : Disjoint d u := by simp [disjoint_left,u]; grind
  have pair := substPair (m.edge.not q.2.1) inc single mt.fit
  obtain ⟨Y,i,k,hi,fr,_⟩ := mt.fit.free (by simp)
  have take : r.fav i = h := by
    have out : r.fav i ∉ c := by
      intro z
      have z' := k.take hi fr q.1 z
      exact incompatible inc (M := {d}+{c}) (Y := Function.update Y i c)
        (by rw [show ({d} : Bags G)+{c}+{a} = {a}+{d}+{c} by ac_rfl]; exact z') (by simp)
    by_contra diff
    have le : (insert h (insert (r.fav i) c)).card ≤ 4 := by
      have := card_insert_le (r.fav i) c; have := card_insert_le h (insert (r.fav i) c)
      have := q.1.1; omega
    obtain ⟨x,hx,nx⟩ : ∃ x ∈ r.O, x ∉ insert h (insert (r.fav i) c) := by
      by_contra! l; have := card_le_card l; rw [r.seven] at this; omega
    simp only [mem_insert,not_or] at nx
    have ex : r.Edge {x,r.fav i} := ⟨by simp [nx.2.1],by
      intro v hv; simp at hv; rcases hv with rfl|rfl; exact hx; exact r.favMem _⟩
    have rr := rule _ ex (by simp [disjoint_left]; grind) (Feas.sub
      (show r.Feas ({a}+{d}+{({x,r.fav i} : Finset G)}) from ⟨_,k.take hi fr ex (by simp)⟩)
      (by rw [add_right_comm]; exact Multiset.le_add_right ..))
    simp [Ne.symm nx.1,Ne.symm diff] at rr
  have pk : r.Pack a d u := ⟨mt.edge,mt.flip.edge,mt.dis,⟨eu,au,du⟩,_,k.take hi fr eu (by simp [u,take])⟩
  obtain ⟨x,y,lx,ly,xy⟩ := Mate.rest (show r.Mate d u from ⟨a,pk.flip.back⟩)
  have aux (v) (av : r.Away d u v) : ¬r.Pair a v := by
    intro w
    have dc : Disjoint c v := by
      refine disjoint_left.mpr fun x xc xv => ?_
      by_cases xd : x ∈ d
      · exact disjoint_left.mp av.2.1 xd xv
      have xx := mem_sdiff.mpr ⟨ct xc,xd⟩
      rw [gg] at xx
      exact disjoint_left.mp av.2.2 (by simp [u,mem_singleton.mp xx]) xv
    exact disjoint_left.mp av.2.2 (by simp [u]) (rule v av.1 dc w)
  have xa : x ≠ a := by
    rintro rfl
    exact aux y ly xy
  exact aux y ly (substPair xa (fun l => aux x lx l.rev) (Pair.one m.fit) xy)

theorem Mate.live (m : r.Mate a b) (q : r.Away a b c) (single : r.Single c) : r.Live c := by
  by_contra no
  obtain ⟨Y,i,k,hi,fr,_⟩ := m.fit.free (by simp)
  by_cases h : r.fav i ∈ a
  · rw [add_comm] at k
    exact liveIf m.flip.choose_spec q.flip single no
      (firstColor m.flip q.flip no k hi fr (disjoint_left.mp m.dis h))
  · exact liveIf m.choose_spec q single no (firstColor m q no k hi fr h)

end Board
end EFX
