import EFX.Cuts
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
structure R (M : Bags G) (e s d a f b : Finset G) : Prop where
  sel : e ∈ M
  mark : r.Mark s e
  fst : r.Cut M s e d a
  snd : r.Cut M s e f b
  loop1 : ¬r.Pair d d
  loop2 : ¬r.Pair f f
  diff : r.Pair d f
  ca : r.hue a = r.hue d
  cb : r.hue b = r.hue f
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}
variable {s : Finset G} {w : G}
theorem rows (h : r.Center w) (o : r.Best M Y) (me : e ∈ M)
    (mark : r.Mark s e) : ∃ d a f b, r.R M e s d a f b := by
  obtain ⟨N,Z,l⟩ := r.optimize {s} (r.Mate s) (Pair.one mark.2.fit)
  obtain ⟨t,u⟩ := mark.2
  have size := l.length ({e}+{t}) (by
    intro x hx
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mark.2
    · exact ⟨_,u.back⟩) (by rw [show ({e}:Bags G)+{t}+{s} = {s}+{e}+{t} by ac_rfl]; exact u.2.2.2.2)
  have le := l.fit.bound
  simp only [Multiset.card_add,Multiset.card_singleton] at size le
  obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < N.card by omega)
  obtain ⟨L,q⟩ := peel ha
  subst N
  rw [Multiset.card_add,Multiset.card_singleton] at size le
  obtain ⟨b,rfl⟩ := Multiset.card_eq_one.mp (show L.card = 1 by omega)
  obtain ⟨f,x,hb,nb⟩ := getCut h o me mark l
  have l' := l
  rw [add_comm ({b} : Bags G)] at l'
  obtain ⟨d,y,ha,na⟩ := getCut h o me mark l'
  have ab : r.hue a b := l'.fit.incl (Multiset.le_add_right ..)
  rw [ha] at ab
  have bd : r.hue b d := Pair.rev ab
  rw [hb] at bd
  exact ⟨d,a,f,b,me,mark,y,x,na,nb,Pair.rev bd,ha,hb⟩
theorem Center.eq {v} (h : r.Center w) (j : r.Center v) : w = v := by
  obtain ⟨i,q⟩ := h.existsCore
  exact (h.core i q).symm.trans (j.core i q)
def Vertex (r : Board n G) (a : Finset G) := r.Edge a ∧ r.Single a ∧ ∀ w, r.Center w → w ∉ a
theorem Cut.nearV (m : r.Mark s e) (q : r.Cut M s e d a) : r.Vertex d :=
  ⟨q.near,q.other.rev.one,fun _ h => disjoint_left.mp q.opposite (h.hits m.1)⟩
theorem Cut.farV (m : r.Mark s e) (q : r.Cut M s e d a) (eq : r.hue a = r.hue d) :
    r.Vertex a := by
  have p : r.hue d e := q.other.rev
  rw [← eq] at p
  exact ⟨q.far,Pair.one p,fun _ h => disjoint_left.mp q.across (h.hits m.1)⟩
theorem Mark.v (m : r.Mark s e) : r.Vertex e :=
  ⟨m.2.flip.edge,Pair.one m.2.flip.fit, fun _ h => disjoint_left.mp m.2.dis (h.hits m.1)⟩
theorem Mark.remove (m : r.Mark s e) (h : r.Center w) :
    ∃ x ∈ r.O, x ≠ w ∧ s = {w,x} := by
  obtain ⟨x,q⟩ := card_eq_one.mp (show (s.erase w).card = 1 by
    rw [card_erase_of_mem (h.hits m.1),m.1.edge.1])
  have hx : x ∈ s.erase w := by rw [q]; simp
  exact ⟨x,m.1.edge.2 (mem_erase.mp hx).2,(mem_erase.mp hx).1,by
    rw [← q,insert_erase (h.hits m.1)]⟩

end Board
end EFX
