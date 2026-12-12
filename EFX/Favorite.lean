import EFX.Win
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
theorem existsFav (i : Fin n) : ∃ g ∈ r.O, ∀ d ∈ r.O, r.p.u i {d} ≤ r.p.u i {g} :=
  r.O.exists_max_image (fun g => r.p.u i {g}) (card_pos.mp (by rw [r.seven]; decide))
noncomputable def fav (i) := (r.existsFav i).choose
theorem favMem (i) : r.fav i ∈ r.O := (r.existsFav i).choose_spec.1
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}

theorem Fit.take (k : r.Fit M Y) {i} (hi : r.Core i) (fr : Y i = ∅)
    (ea : r.Edge a) (q : r.fav i ∈ a) : r.Fit (M+{a}) (Function.update Y i a) :=
  k.add fr ea.ne ⟨fun g hg => ((r.existsFav i).choose_spec.2 g hg).trans
    (r.p.mono _ (singleton_subset_iff.mpr q)),fun h => False.elim (h hi)⟩
theorem Feas.free (k : r.Feas M) (m : M.card < 3) :
    ∃ Y i, r.Fit M Y ∧ r.Core i ∧ Y i = ∅ ∧ ∀ j, Y j = ∅ → r.Core j := by
  obtain ⟨Y,f⟩ := k
  obtain ⟨Z,h,z⟩ := f.restore
  obtain ⟨i,q⟩ := card_pos.mp (show 0 < (vacant Z).card by have := h.size; omega)
  have e := (mem_filter.mp q).2
  exact ⟨Z,i,h,z _ e,e,z⟩
theorem through (ea : r.Edge a) (eb : r.Edge b) (d : Disjoint a b)
    {x} (hx : x ∈ r.O) (xa : x ∉ a) (xb : x ∉ b) :
    ∃ c, r.Away a b c ∧ x ∈ c := by
  have len : (insert x (a ∪ b)).card = 5 := by
    rw [card_insert_of_notMem (by simp [xa,xb]),card_union_of_disjoint d,ea.1,eb.1]
  obtain ⟨y,hy,n⟩ : ∃ y ∈ r.O, y ∉ insert x (a ∪ b) := by
    by_contra! q; have := card_le_card q; rw [r.seven,len] at this; omega
  simp only [mem_insert,mem_union,not_or] at n
  refine ⟨{x,y},⟨⟨by simp [Ne.symm n.1],by intro v hv; simp at hv; rcases hv with rfl|rfl <;> assumption⟩,?_,?_⟩,by simp⟩ <;>
    simp [disjoint_left] <;> grind

theorem Top.freeFav (u : r.Top a) (f : r.Fit {a} Y) {i} (hi : r.Core i) (fr : Y i = ∅) :
    r.fav i ∈ a := by
  by_contra miss
  let P (U : Alloc n G) := U i = ∅ ∧ ∃ b, r.Mate a b ∧ r.Fit ({a}+{b}) U
  have ex : ∃ U, P U := by
    obtain ⟨b,c,m⟩ := u.1
    obtain ⟨V,k⟩ := m.2.2.2.2
    obtain ⟨d,U,h,l,q⟩ := avoid f k fr
    refine ⟨U,q,d,?_,l⟩
    rcases h with rfl|rfl
    · exact ⟨_,m⟩
    · exact ⟨_,m.back⟩
  obtain ⟨U,⟨q,b,m,k⟩,mx⟩ := best P r.val ex
  obtain ⟨d,V,s,l,keep,better⟩ := (u.win m.flip).swap k
  have ad := (s.resolve_left (fun h => h.2 (by simp [h.1]))).flip
  apply better.not_ge
  refine mx V ⟨keep i q,d,?_,l⟩
  by_cases hd : r.fav i ∈ d
  · have pk : r.Pack a b d := ⟨m.edge,m.flip.edge,m.dis,ad,_,k.take hi q ad.1 hd⟩
    exact ⟨b,pk.back⟩
  obtain ⟨c,ac,hc⟩ := through m.edge ad.1 ad.2.1 (r.favMem i) miss hd
  exact ⟨c,m.edge,ad.1,ad.2.1,ac,_,l.take hi (keep i q) ac.1 hc⟩

theorem blank (r : Board n G) : ∃ Y, r.Fit 0 Y ∧ ∀ i, r.Core i → Y i = ∅ := by
  let f (a : Finset G) := if a ∈ r.L then a else ∅
  let Y i := f (r.X i)
  refine ⟨Y,⟨?_,?_⟩,fun i hi => if_neg hi⟩
  · intro i
    by_cases h : r.X i ∈ r.L
    · rw [show Y i = r.X i from if_pos h]; exact Or.inr ⟨r.floor _,fun _ => le_rfl⟩
    · exact Or.inl (if_neg h)
  · obtain ⟨x,y,z,sx,sy,sz,_,e⟩ := r.initial
    have k : stock Y = Multiset.map f (stock r.X) := by rw [stock,stock,Multiset.map_map]; rfl
    have l : Multiset.map f r.L = r.L := by
      exact (Multiset.map_congr rfl (show ∀ a ∈ r.L, f a = id a from fun _ h => if_pos h)).trans
        (Multiset.map_id _)
    have q (a : Finset G) (s : a.card = 2) : f a = ∅ :=
      if_neg fun h => by have := r.single _ h; omega
    have m : r.L.filter (· ≠ (∅ : Finset G)) = r.L :=
      Multiset.filter_eq_self.mpr fun a ha e => by have := r.single _ ha; simp [e] at this
    rw [used,k,e]
    simp only [Multiset.map_add,Multiset.map_singleton,l,q x sx,q y sy,q z sz,
      Multiset.filter_add,m,Multiset.filter_singleton]
    simp

theorem Top.fav (u : r.Top a) {i} (hi : r.Core i) : r.fav i ∈ a := by
  obtain ⟨b,m⟩ := u.1
  obtain ⟨Y,j,h,hj,fr,all⟩ := (m.fit.sub (Multiset.le_add_right ..)).free (by simp)
  obtain ⟨k,hk,ne⟩ : ∃ k ∈ vacant Y, k ≠ i := by
    by_contra! bad
    have s : vacant Y ⊆ {i} := fun _ l => mem_singleton.mpr (bad _ l)
    have := card_le_card s
    have t := h.size
    simp at this t
    omega
  have fk := (mem_filter.mp hk).2
  have fav := u.freeFav h (all _ fk) fk
  obtain ⟨Z,z,free⟩ := blank r
  have t := z.take (all _ fk) (free _ (all _ fk)) m.edge fav
  rw [zero_add] at t
  exact u.freeFav t hi (by rw [Function.update_of_ne ne.symm]; exact free _ hi)
theorem Top.edge (u : r.Top a) : r.Edge a := u.1.choose_spec.edge
theorem Top.insert (u : r.Top a) (k : r.Feas M) (q : M.card < 3) : r.Feas (M+{a}) := by
  obtain ⟨Y,i,h,c,f,_⟩ := k.free q
  exact ⟨_,h.take c f u.edge (u.fav c)⟩
end Board
end EFX
