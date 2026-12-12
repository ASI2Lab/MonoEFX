import EFX.Trade
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
def Away (a b c : Finset G) := r.Edge c ∧ Disjoint a c ∧ Disjoint b c
def Pack (a b c : Finset G) := r.Edge a ∧ r.Edge b ∧ Disjoint a b ∧ r.Away a b c ∧ r.Feas ({a}+{b}+{c})
def Mate (a b : Finset G) := ∃ c, r.Pack a b c
def Live (a) := ∃ b, r.Mate a b
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}

theorem Edge.ne (h : r.Edge a) : a ≠ ∅ := by intro l; have := h.1; simp [l] at this
theorem Edge.not (h : r.Edge a) (d : Disjoint a b) : a ≠ b := by
  intro e; subst b; exact h.ne (by simpa using d)
theorem Edge.out (h : r.Edge a) : a ∉ r.L := fun u => by have := r.single _ u; have := h.1; omega
theorem Away.flip (h : r.Away a b c) : r.Away b a c := ⟨h.1,h.2.2,h.2.1⟩
theorem Pack.flip (h : r.Pack a b c) : r.Pack b a c :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.1.flip,by rw [add_comm ({b} : Bags G)]; exact h.2.2.2.2⟩
theorem Pack.back (h : r.Pack a b c) : r.Pack a c b :=
  ⟨h.1,h.2.2.2.1.1,h.2.2.2.1.2.1,⟨h.2.1,h.2.2.1,h.2.2.2.1.2.2.symm⟩,
    by rw [add_right_comm]; exact h.2.2.2.2⟩
theorem Mate.flip (h : r.Mate a b) : r.Mate b a := by obtain ⟨t,h⟩ := h; exact ⟨t,h.flip⟩
theorem Mate.edge (h : r.Mate a b) : r.Edge a := h.choose_spec.1
theorem Mate.dis (h : r.Mate a b) : Disjoint a b := h.choose_spec.2.2.1
theorem Mate.ne (h : r.Mate a b) : a ≠ b := h.edge.not h.dis
theorem Mate.fit (h : r.Mate a b) : r.Feas ({a}+{b}) :=
  h.choose_spec.2.2.2.2.sub (Multiset.le_add_right ..)
theorem Mate.start (r : Board n G) : ∃ a b, r.Mate a b := by
  obtain ⟨a,b,c,sa,sb,sc,sub,eq⟩ := r.initial
  have ab := (Multiset.le_add_right _ _).trans sub
  have ca := (Multiset.le_add_right _ _).trans ab
  have cb := (Multiset.le_add_left _ _).trans ab
  have cc := (Multiset.le_add_left _ _).trans sub
  have ok : r.Ok r.X := fun i => .inr ⟨r.floor _,fun _ => le_rfl⟩
  have u := sub.trans (val_le_iff.mpr (subset_univ _))
  have t := ab.trans (val_le_iff.mpr (subset_univ _))
  have e : stock r.X = r.L + ({a}+{b}+{c}) := by rw [eq]; ac_rfl
  refine ⟨a,b,c,⟨sa,val_le_iff.mp ca⟩,⟨sb,val_le_iff.mp cb⟩,disjoint_left.mpr fun _ x y => sep t x y,
     ⟨⟨sc,val_le_iff.mp cc⟩,disjoint_left.mpr fun _ x y => sep u (Multiset.mem_add.mpr (.inl x)) y,
     disjoint_left.mpr fun _ x y => sep u (Multiset.mem_add.mpr (.inr x)) y⟩,r.X, Fit.ofFull ok e ?_⟩
  intro l hl
  simp only [Multiset.mem_add,Multiset.mem_singleton] at hl
  rcases hl with (rfl|rfl)|rfl <;> intro k <;> simp_all
theorem space (p : r.Mate a b) :
    ∃ T : Finset G, T.card = 3 ∧ a.val + b.val + T.val = r.O.val ∧
      ∀ d, r.Away a b d ↔ d.card = 2 ∧ d ⊆ T := by
  let T := r.O \ (a ∪ b)
  have u := union_subset p.edge.2 p.flip.edge.2
  have s : (a ∪ b).card = 4 := by rw [card_union_of_disjoint p.dis,p.edge.1,p.flip.edge.1]
  refine ⟨T,by rw [show T = _ from rfl,card_sdiff_of_subset u,r.seven,s],?_,?_⟩
  · rw [← plus p.dis,← plus (show Disjoint (a ∪ b) T from disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 x),
      union_sdiff_of_subset u]
  · intro d
    simp only [Away,Edge,subset_iff,disjoint_left,T,mem_sdiff,mem_union]
    grind

theorem Fit.safe1 (k : r.Fit M Y) (m : M.card = 3) (i) (x) (hx : x ∈ r.O) :
    r.p.u i {x} ≤ r.p.u i (Y i) := by
  have e : Y i ≠ ∅ := by
    intro bad
    have := k.size
    have := card_pos.mpr (show (vacant Y).Nonempty from ⟨i,by simp [vacant,bad]⟩)
    omega
  exact ((k.1 i).resolve_left e).1 _ hx

theorem Fit.free (k : r.Fit M Y) (m : M.card = 3) {x} (e : r.Edge x) : Safe r.p Y x := by
  intro i l h
  have := card_lt_card h
  rw [e.1] at this
  rcases eq_or_ne l ∅ with rfl|ne
  · exact r.p.empty ..
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
  obtain ⟨d,rfl⟩ := card_eq_one.mp (show l.card = 1 by omega)
  exact k.safe1 m i d ((singleton_subset_iff.mp h.1) |> e.2)

theorem Fit.raise (k : r.Fit M Y) (m : M.card = 3)
    (eq : stock Z = stock Y) (h : ∀ i, r.p.u i (Y i) ≤ r.p.u i (Z i)) : r.Fit M Z :=
  ⟨fun i => .inr ⟨fun g hg => (k.safe1 m i g hg).trans (h i),fun l => by
    rcases k.1 i with d|q
    · have := k.size
      have := card_pos.mpr (show (vacant Y).Nonempty from ⟨i,by simp [vacant,d]⟩)
      omega
    · exact (q.2 l).trans (h i)⟩,by unfold used; rw [eq]; exact k.2⟩

theorem Fit.okUp (k : r.Fit M Y) (h : ∀ i, r.p.u i (Y i) ≤ r.p.u i (Z i))
    (nz : ∀ i, Y i ≠ ∅) : r.Ok Z :=
  fun i => .inr ⟨fun x hx => (((k.1 i).resolve_left (nz i)).1 x hx).trans (h i),
    fun e => (((k.1 i).resolve_left (nz i)).2 e).trans (h i)⟩

end Board
end EFX
