import EFX.Third
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
structure Tri (V H T : Finset G) (C : G → Paint G) : Prop where
  six : V.card = 6
  two : H.card = 2
  three : T.card = 3
  vh : H ⊆ V
  vt : T ⊆ V
  dis : Disjoint H T
  sub : ∀ a, r.Vertex a → a ⊆ V
  inj : Set.InjOn C T
  panels : ∀ u ∈ T, r.Panel V (insert u H) (C u)

variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}
variable {V P Q T : Finset G} {i j k : Paint G} {x y z w : G}
variable {H : Finset G} {C : G → Paint G}
theorem trim (l : r.Panel V P i) (xP : x ∈ P) (yP : y ∈ P) (xy : x ≠ y) :
    ∃ a, a ∈ V ∧ a ∉ ({x,y} : Finset G) ∧ P = insert a {x,y} := by
  have sub : ({x,y} : Finset G) ⊆ P := insert_subset xP (singleton_subset_iff.mpr yP)
  obtain ⟨a,e⟩ := card_eq_one.mp (show (P \ {x,y}).card = 1 by rw [card_sdiff_of_subset sub,l.len]; simp [xy])
  obtain ⟨ap,n⟩ := mem_sdiff.mp (show a ∈ P \ {x,y} by rw [e]; simp)
  exact ⟨a,l.sub ap,n,by have t := sdiff_union_of_subset sub; rw [e,singleton_union] at t; exact t.symm⟩

theorem triangle (len : V.card = 6) (sub : ∀ a, r.Vertex a → a ⊆ V)
    (o : r.Best M Y) (size : M.card = 3) (ex : ∀ a ∈ M, ∃ z, r.Flag M V z a)
    (l : r.AtZ M V z e P i) (m : r.AtZ M V z e Q j) (ij : i ≠ j) :
    ∃ H T C, r.Tri V H T C := by
  obtain ⟨D,k,u,ik,jk⟩ := third len sub o size ex l.panel m.panel ij
  obtain ⟨x,y,A,B,F,xy,p,q,t,xa,ya,xb,yb,xf,yf⟩ := together len sub l m u ij ik jk
  obtain ⟨a,av,an,hA⟩ := trim p xa ya xy
  obtain ⟨b,bv,bn,hB⟩ := trim q xb yb xy
  obtain ⟨c,cv,cn,hF⟩ := trim t xf yf xy
  subst A; subst B; subst F
  have ab : a ≠ b := by rintro rfl; exact ij (p.eqColor q)
  have ac : a ≠ c := by rintro rfl; exact ik (p.eqColor t)
  have bc : b ≠ c := by rintro rfl; exact jk (q.eqColor t)
  let C : G → Paint G := fun w => if w = a then i else if w = b then j else k
  refine ⟨{x,y},{a,b,c},C,len,by simp [xy],by simp [ab,ac,bc],
    insert_subset (p.sub xa) (singleton_subset_iff.mpr (p.sub ya)),
    insert_subset av (insert_subset bv (singleton_subset_iff.mpr cv)),?_,sub,?_,?_⟩
  · simp only [disjoint_left,mem_insert,mem_singleton] at *; grind
  · intro u hu v hv eq
    simp only [Finset.mem_coe,mem_insert,mem_singleton] at hu hv
    unfold C at eq
    split_ifs at eq <;> grind
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · simpa [C] using p
    · simpa [C,Ne.symm ab] using q
    · simpa [C,Ne.symm ac,Ne.symm bc] using t

namespace Tri
variable (h : r.Tri V H T C)
include h
theorem another (x : G) : ∃ y ∈ T, y ≠ x := by
  by_contra! bad
  have le := card_le_card (show T ⊆ {x} from fun _ k => mem_singleton.mpr (bad _ k))
  rw [h.three,card_singleton] at le; omega
theorem farUnique (xt : x ∈ T) (vb : r.Vertex b) (bh : Disjoint H b) (bx : x ∉ b) :
    b = T.erase x := by
  have col : ∀ y ∈ T, y ∉ b → r.hue b = C y := fun y yt by' =>
    (h.panels _ yt).rule _ vb (.inr (disjoint_insert_left.mpr ⟨by',bh⟩))
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨ne,yt⟩ := mem_erase.mp hy
    exact by_contra fun bad => ne (h.inj yt xt ((col _ yt bad).symm.trans (col _ xt bx)))
  · rw [vb.1.1,card_erase_of_mem xt,h.three]
theorem rim (xt : x ∈ T) : r.Vertex (T.erase x) ∧ r.hue (T.erase x) = C x := by
  obtain ⟨a,va,sub⟩ := (h.panels _ xt).far
  have d : Disjoint (insert x H) a := disjoint_left.mpr fun _ l k => (mem_sdiff.mp (sub k)).2 l
  obtain ⟨b,c⟩ := disjoint_insert_left.mp d
  rw [← h.farUnique xt va c b]
  exact ⟨va,(h.panels _ xt).rule _ va (.inr d)⟩
theorem impossible : ¬r.Vertex H := by
  intro v
  obtain ⟨x,xt⟩ := card_pos.mp (show T.card > 0 by rw [h.three]; decide)
  obtain ⟨y,yt,ne⟩ := h.another x
  have c (u) (ut : u ∈ T) := (h.panels _ ut).rule _ v (.inl (subset_insert ..))
  exact ne (h.inj yt xt ((c _ yt).symm.trans (c _ xt)))
theorem outer (vb : r.Vertex b) (no : ¬ b ⊆ T) (xt : x ∈ T) (xb : x ∈ b) :
    b ⊆ insert x H ∧ r.hue b = C x := by
  by_cases d : Disjoint H b
  · have miss : ∃ y ∈ T, y ∉ b := by
      by_contra! bad
      have := card_le_card bad; rw [h.three,vb.1.1] at this; omega
    obtain ⟨y,yt,yn⟩ := miss
    exact (no ((h.farUnique yt vb d yn).symm ▸ (erase_subset _ _))).elim
  obtain ⟨y,yh,yb⟩ := meetPoint d
  have xy : y ≠ x := fun e => disjoint_left.mp h.dis yh (e.symm ▸ xt)
  have eq : b = {y,x} := (eq_of_subset_of_card_le (insert_subset yb (singleton_subset_iff.mpr xb))
    (by rw [vb.1.1]; simp [xy])).symm
  have sub : b ⊆ insert x H := by rw [eq]; exact insert_subset (mem_insert_of_mem yh) (singleton_subset_iff.mpr (mem_insert_self ..))
  exact ⟨sub,(h.panels _ xt).rule _ vb (.inl sub)⟩

theorem neighbor (xt : x ∈ T) : ∃ y ∈ H, r.Vertex {x,y} := by
  obtain ⟨a,v,sub⟩ := (h.panels _ xt).near
  have xa : x ∈ a := by
    by_contra d
    have eq : a = H := eq_of_subset_of_card_le
      (fun z hz => (mem_insert.mp (sub hz)).resolve_left (fun e => d (e ▸ hz))) (by rw [h.two,v.1.1])
    exact h.impossible (eq ▸ v)
  obtain ⟨y,e⟩ := card_eq_one.mp (show (a.erase x).card = 1 by rw [card_erase_of_mem xa,v.1.1])
  obtain ⟨ne,ya⟩ := mem_erase.mp (show y ∈ a.erase x by rw [e]; simp)
  exact ⟨y,(mem_insert.mp (sub ya)).resolve_left ne,by rw [← e,insert_erase xa]; exact v⟩
end Tri

end Board
end EFX
