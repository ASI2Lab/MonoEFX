import EFX.Rows
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
abbrev Paint (G : Type) := Finset G → Prop
def Inside (P x : Finset G) := x ⊆ P ∨ Disjoint P x
structure Panel (V P : Finset G) (i : Paint G) : Prop where
  proper : ∃ d, r.hue d = i ∧ ¬r.Pair d d
  len : P.card = 3
  sub : P ⊆ V
  near : ∃ x, r.Vertex x ∧ x ⊆ P
  far : ∃ x, r.Vertex x ∧ x ⊆ V \ P
  rule : ∀ x, r.Vertex x → Inside P x → r.hue x = i
structure AtZ (M : Bags G) (V : Finset G) (z : G) (e : Finset G) (P : Finset G) (i : Paint G) : Prop where
  panel : r.Panel V P i
  mem : z ∈ P
  opp : r.Vertex (P.erase z)
  low : ∃ x, r.Vertex x ∧ x ⊆ V \ P ∧ x ∉ M
  diff : r.hue e ≠ i
def Flag (r : Board n G) (M : Bags G) (V : Finset G) (z : G) (e : Finset G) :=
  e ∈ M ∧ z ∈ V ∧ z ∉ e ∧ ∃ P Q i j, r.AtZ M V z e P i ∧ r.AtZ M V z e Q j ∧ i ≠ j

variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}
variable {w z : G} {V P Q s : Finset G} {i j : Paint G}
theorem Vertex.sub (h : r.Center w) (q : r.Vertex a) : a ⊆ r.O.erase w :=
  fun _ hx => mem_erase.mpr ⟨fun e => q.2.2 _ h (e ▸ hx), q.1.2 hx⟩
theorem Cut.toZ (h : r.Center w) (m : r.Mark s e) (eq : s = {w,z}) (q : r.Cut M s e d a)
    (col : r.hue a = r.hue d) (no : ¬r.Pair d d) :
    r.AtZ M (r.O.erase w) z e (insert z d) (r.hue d) := by
  subst s
  have hz : z ∈ ({w,z} : Finset G) := by simp
  have zd := disjoint_left.mp q.opposite hz
  have za := disjoint_left.mp q.across hz
  have zv : z ∈ r.O.erase w := by
    refine mem_erase.mpr ⟨?_,m.1.edge.2 hz⟩
    rintro rfl; have := m.1.edge.1; simp at this
  have vd := q.nearV m
  have va := q.farV m col
  have su : a ⊆ r.O.erase w \ insert z d := by
    intro x hx
    exact mem_sdiff.mpr ⟨va.sub h hx,fun k => (mem_insert.mp k).elim (fun e => za (e ▸ hx))
      fun k' => disjoint_left.mp q.apart k' hx⟩
  refine ⟨⟨⟨d,rfl,no⟩,by rw [card_insert_of_notMem zd,q.near.1],insert_subset zv (vd.sub h),
    ⟨d,vd,subset_insert ..⟩,⟨a,va,su⟩,?_⟩,mem_insert_self ..,by rwa [erase_insert zd],⟨a,va,su,q.absent⟩,?_⟩
  · intro x vx l
    apply q.color x vx.1 vx.2.1 vx.2.2
    have := vx.2.2 _ h
    simp only [Inside,subset_iff,disjoint_left,mem_union,mem_insert,mem_singleton] at *
    grind
  · intro t
    have p : r.hue e d := q.other
    rw [t] at p
    exact no p
theorem makeFlag (h : r.Center w) (o : r.Best M Y) (me : e ∈ M) (m : r.Mark s e)
    (eq : s = {w,z}) (zv : z ∈ r.O.erase w) : r.Flag M (r.O.erase w) z e := by
  obtain ⟨d,a,f,b,t⟩ := rows h o me m
  refine ⟨me,zv,disjoint_left.mp m.2.dis (by simp [eq]),_,_,_,_,
    t.fst.toZ h m eq t.ca t.loop1,t.snd.toZ h m eq t.cb t.loop2,?_⟩
  intro k
  have p : r.hue d f := t.diff
  rw [k] at p
  exact t.loop2 p

theorem Panel.flip (l : r.Panel V P i) (len : V.card = 6)
    (sub : ∀ x, r.Vertex x → x ⊆ V) : r.Panel V (V \ P) i := by
  have eq : V \ (V \ P) = P := by ext x; simp; have := l.sub; grind
  refine ⟨l.proper,by rw [card_sdiff_of_subset l.sub,len,l.len],sdiff_subset,l.far,by rw [eq]; exact l.near,?_⟩
  intro a va ha
  apply l.rule a va
  have ss := sub _ va
  simp only [Inside,subset_iff,disjoint_left,mem_sdiff] at *
  grind

theorem Panel.orient (l : r.Panel V P i) (len : V.card = 6)
    (sub : ∀ x, r.Vertex x → x ⊆ V) {z} (hz : z ∈ V) :
    ∃ Q, r.Panel V Q i ∧ z ∈ Q := by
  by_cases h : z ∈ P
  · exact ⟨P,l,h⟩
  · exact ⟨_,l.flip len sub,mem_sdiff.mpr ⟨hz,h⟩⟩
theorem Panel.cross (l : r.Panel V P i) (v : r.Vertex a) (diff : r.hue a ≠ i)
    {x y} (e : a = {x,y}) : x ∈ P ↔ y ∉ P := by
  have t : ¬Inside P a := fun h => diff (l.rule _ v h)
  subst a
  simp only [Inside,subset_iff,disjoint_left,mem_insert,mem_singleton] at t
  grind

theorem triples {x y z : G} (s : P.card = 3) (a : x ∈ P) (b : y ∈ P) (c : z ∈ P)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : P = {x,y,z} :=
  (eq_of_subset_of_card_le (insert_subset a (insert_subset b (singleton_subset_iff.mpr c)))
    (by rw [s]; simp [xy,xz,yz])).symm
theorem meetPoint {X Y : Finset G} (h : ¬Disjoint X Y) : ∃ v ∈ X, v ∈ Y :=
  not_disjoint_iff.mp h

theorem shared {A B : Finset G} (ha : A.card = 2) (hb : B.card = 2)
    (ne : A ≠ B) (meet : ¬Disjoint A B) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ A = {x,y} ∧ B = {x,z} := by
  obtain ⟨x,xA,xB⟩ := meetPoint meet
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (A.erase x).card = 1 by rw [card_erase_of_mem xA,ha])
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (B.erase x).card = 1 by rw [card_erase_of_mem xB,hb])
  have a : A = {x,y} := by rw [← hy,insert_erase xA]
  have b : B = {x,z} := by rw [← hz,insert_erase xB]
  refine ⟨x,y,z,?_,?_,?_,a,b⟩ <;> rintro rfl <;> simp_all

end Board
end EFX
