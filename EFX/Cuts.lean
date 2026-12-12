import EFX.Marks
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
def hue (x : Finset G) := r.Pair x
structure Cut (M : Bags G) (s e d a : Finset G) : Prop where
  near : r.Edge d
  far : r.Edge a
  absent : a ∉ M
  opposite : Disjoint s d
  across : Disjoint s a
  apart : Disjoint d a
  other : r.Pair e d
  color : ∀ x, r.Edge x → r.Single x → (∀ v, r.Center v → v ∉ x) → (x ⊆ s ∪ d ∨ (Disjoint s x ∧ Disjoint d x)) →
    r.hue x = r.hue d

variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}
variable {w : G} {s x y z : Finset G}
theorem hue_eq (ea : r.Single a) (eb : r.Single b) (no : ¬r.Pair a b) : r.hue a = r.hue b := by
  by_cases h : a = b
  · rw [h]
  funext d
  exact propext ⟨substPair h no eb,substPair (Ne.symm h) (fun q => no q.rev) ea⟩

theorem monoFar (h : r.Center w) (top : r.Top s) (ed : r.Edge d)
    (sd : Disjoint s d) (bad : ¬ r.Mate s d)
    (ex : r.Edge x) (sx : Disjoint s x) (dx : Disjoint d x) : ¬r.Pair d x :=
  fun p => bad ⟨_,h.pack top.edge (h.hits top) ed ex sd sx dx p⟩

theorem monoNear (h : r.Center w) (top : r.Top s) (ed : r.Edge d)
    (sd : Disjoint s d) (bad : ¬r.Mate s d) (one : r.Single d)
    (ex : r.Edge x) (xs : x ⊆ s ∪ d) (miss : w ∉ x)
    (ea : r.Edge a) (ad : Disjoint a d) (sa : Disjoint s a) (pa : r.Single a) :
    ¬ r.Pair d x := by
  intro p
  have no := monoFar h top ed sd bad ea sa ad.symm
  have xa : Disjoint x a := Disjoint.mono_left xs (disjoint_union_left.mpr ⟨sa,ad.symm⟩)
  have ax := substPair (ed.not ad.symm) no pa p
  let D := s ∪ d
  have le : x ⊆ D := xs
  have len : (D \ x).card = 2 := by
    rw [card_sdiff_of_subset le,show D = s ∪ d from rfl,card_union_of_disjoint sd,top.edge.1,ed.1,ex.1]
  have k : r.Edge (D \ x) := ⟨len,sdiff_subset.trans (union_subset top.edge.2 ed.2)⟩
  have dis : Disjoint (D \ x) x := disjoint_left.mpr fun _ l => (mem_sdiff.mp l).2
  have da : Disjoint (D \ x) a :=
    Disjoint.mono_left sdiff_subset (disjoint_union_left.mpr ⟨sa,ad.symm⟩)
  have pk := h.pack k (mem_sdiff.mpr ⟨mem_union_left _ (h.hits top),miss⟩) ex ea dis da xa ax.rev
  obtain ⟨u,v,au,av,pair⟩ := Mate.rest (show r.Mate (D \ x) x from ⟨_,pk⟩)
  have mk {z} (q : r.Away (D \ x) x z) (sg : r.Single z) : r.hue z = r.hue d := by
    have disj : Disjoint (s ∪ d) z := by
      change Disjoint D z
      rw [← sdiff_union_of_subset le]
      exact disjoint_union_left.mpr q.2
    have no' := monoFar h top ed sd bad q.1 (disjoint_union_left.mp disj).1
      (disjoint_union_left.mp disj).2
    exact (hue_eq one sg no').symm
  have loop : r.Pair d d := by
    have u' := mk au pair.one
    have v' := mk av pair.rev.one
    have l : r.hue u v := pair
    rw [u'] at l
    have y' : r.hue v d := Pair.rev l
    rw [v'] at y'; exact y'
  exact noRepeat (ed.not ad.symm) no pa loop

theorem getCut (h : r.Center w) (o : r.Best M Y) (me : e ∈ M)
    (mark : r.Mark s e) (l : r.Opt {s} (r.Mate s) ({a}+{b}) Z) :
    ∃ d, r.Cut M s e d a ∧ r.hue a = r.hue d ∧ ¬ r.Pair d d := by
  have ma := l.good a (by simp)
  have mb := l.good b (by simp)
  have k := l.fit
  rw [add_comm ({a} : Bags G),add_right_comm] at k
  obtain ⟨d,U,q,f,_,win⟩ := (mark.1.win ma.flip).swap k
  have ad := q.resolve_left fun v => v.2 (by simp [v.1])
  have ed := ad.1
  have sd := ad.2.2
  have da := ad.2.1.symm
  have ff := f
  rw [add_right_comm] at ff
  have bad := l.block (show ({a} : Bags G)+{b} = {b}+{a} by ac_rfl) ff win
  have one : r.Single d := f.incl (Multiset.le_add_left ..)
  have na := monoFar h mark.1 ed sd bad ma.flip.edge ma.dis da
  have pa := Pair.one ma.flip.fit
  have eq := hue_eq pa one (fun t => na t.rev)
  have other : r.Pair e d := by
    by_contra neg
    have ne : e ≠ d := by rintro rfl; exact bad mark.2
    obtain ⟨P,pe⟩ := peel me
    have f0 := o.base
    rw [pe] at f0
    obtain ⟨V,W,fV,fW,better⟩ := forced ne neg f0 f
    rcases better with v|v
    · have live := ma.flip.live ad one
      have top : r.Top d := ⟨live,o.block pe (by simpa using fV : r.Fit (P+{d}+0) V) v⟩
      exact disjoint_left.mp sd (h.hits mark.1) (h.hits top)
    · rw [add_right_comm] at fW
      apply (win.trans v).not_ge
      refine l.rank ({b}+{e}) ?_ _ fW (by simp)
      intro x hx
      simp only [Multiset.mem_add,Multiset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact mb
      · exact mark.2
  have absent : a ∉ M := by
    intro m
    have ae := o.uniq me mark m ⟨mark.1,ma⟩
    exact na (ae ▸ other.rev)
  refine ⟨d,⟨ed,ma.flip.edge,absent,sd,ma.dis,da,other,?_⟩,eq,noRepeat (ed.not da) na pa⟩
  intro x ex px away sub
  apply Eq.symm
  apply hue_eq one px
  rcases sub with ss|⟨sx,dx⟩
  · exact monoNear h mark.1 ed sd bad one ex ss (away _ h) ma.flip.edge da.symm ma.dis pa
  · exact monoFar h mark.1 ed sd bad ex sx dx

end Board
end EFX
