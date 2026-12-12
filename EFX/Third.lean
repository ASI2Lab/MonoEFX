import EFX.Panel
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}
variable {V P Q T : Finset G} {i j k : Paint G} {x y z w : G}
theorem Panel.eqColor (l : r.Panel V P i) (m : r.Panel V P j) : i = j := by
  obtain ⟨x,v,h⟩ := l.near
  exact (l.rule _ v (.inl h)).symm.trans (m.rule _ v (.inl h))

theorem star (p : r.Panel V P i) (q : r.Panel V Q j) (len : V.card = 6)
    (sub : ∀ a, r.Vertex a → a ⊆ V)
    (va : r.Vertex a) (vb : r.Vertex b) (vc : r.Vertex c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (mab : ¬Disjoint a b) (mac : ¬Disjoint a c) (mbc : ¬Disjoint b c)
    (da : r.hue a ≠ i) (db : r.hue b ≠ i) (dc : r.hue c ≠ i)
    (ea : r.hue a ≠ j) (eb : r.hue b ≠ j) (ec : r.hue c ≠ j) : i = j := by
  obtain ⟨x,y,z,xy,xz,yz,rfl,rfl⟩ := shared va.1.1 vb.1.1 ab mab
  have xc : x ∈ c := by
    by_contra no
    obtain ⟨s,hs,sc⟩ := meetPoint mac
    obtain ⟨t,ht,tc⟩ := meetPoint mbc
    have sy : s = y := (mem_singleton.mp ((mem_insert.mp hs).resolve_left fun e => no (e ▸ sc)))
    have tz : t = z := (mem_singleton.mp ((mem_insert.mp ht).resolve_left fun e => no (e ▸ tc)))
    subst s; subst t
    have eq : c = {y,z} := (eq_of_subset_of_card_le (insert_subset sc (singleton_subset_iff.mpr tc))
      (by rw [vc.1.1]; simp [yz])).symm
    have := p.cross va da rfl
    have := p.cross vb db rfl
    have := p.cross vc dc eq
    grind
  obtain ⟨t,te⟩ := card_eq_one.mp (show (c.erase x).card = 1 by rw [card_erase_of_mem xc,vc.1.1])
  have eq : c = {x,t} := by rw [← te,insert_erase xc]
  have yt : y ≠ t := by rintro rfl; exact ac eq.symm
  have zt : z ≠ t := by rintro rfl; exact bc eq.symm
  have yv := sub _ va (show y ∈ ({x,y} : Finset G) by simp)
  have force (l : Paint G) (R) (h : r.Panel V R l) (u : r.hue {x,y} ≠ l)
      (v : r.hue {x,z} ≠ l) (w : r.hue c ≠ l) : r.Panel V {y,z,t} l := by
    obtain ⟨S,m,hS⟩ := h.orient len sub yv
    have a := m.cross va u rfl
    have b := m.cross vb v rfl
    have c' := m.cross vc w eq
    have zs : z ∈ S := by tauto
    have ts : t ∈ S := by tauto
    rwa [← triples m.len hS zs ts yz yt zt]
  exact (force i P p da db dc).eqColor (force j Q q ea eb ec)

theorem third (len : V.card = 6) (sub : ∀ a, r.Vertex a → a ⊆ V)
    (o : r.Best M Y) (size : M.card = 3) (ex : ∀ a ∈ M, ∃ z, r.Flag M V z a)
    (p : r.Panel V P i) (q : r.Panel V Q j) (ne : i ≠ j) :
    ∃ T k, r.Panel V T k ∧ i ≠ k ∧ j ≠ k := by
  by_contra! none
  have cross (a) (m : a ∈ M) : r.hue a ≠ i ∧ r.hue a ≠ j := by
    obtain ⟨z,_,_,_,A,B,s,t,l,h,st⟩ := ex _ m
    have ha := none A s l.panel
    have hb := none B t h.panel
    have := l.diff
    have := h.diff
    grind
  obtain ⟨a,b,c,e⟩ := split3 size
  have ma : a ∈ M := by simp [e]
  have mb : b ∈ M := by simp [e]
  have mc : c ∈ M := by simp [e]
  have ab : a ≠ b := by
    intro w; have z := o.once ma
    rw [e,w,Multiset.count_add,Multiset.count_add] at z
    simp only [Multiset.count_singleton, if_true, if_pos rfl] at z; omega
  have ac : a ≠ c := by
    intro w; have z := o.once ma
    rw [e,w,Multiset.count_add,Multiset.count_add] at z
    simp only [Multiset.count_singleton, if_true, if_pos rfl] at z; omega
  have bc : b ≠ c := by
    intro w; have z := o.once mb
    rw [e,w,Multiset.count_add,Multiset.count_add] at z
    simp only [Multiset.count_singleton, if_true, if_pos rfl] at z; omega
  exact ne (star p q len sub (o.marked ma).choose_spec.v (o.marked mb).choose_spec.v
    (o.marked mc).choose_spec.v ab ac bc (o.meet ma mb ab) (o.meet ma mc ac) (o.meet mb mc bc)
    (cross _ ma).1 (cross _ mb).1 (cross _ mc).1 (cross _ ma).2 (cross _ mb).2 (cross _ mc).2)

theorem together (len : V.card = 6) (sub : ∀ a, r.Vertex a → a ⊆ V)
    (l : r.AtZ M V z e P i) (m : r.AtZ M V z e Q j) (u : r.Panel V T k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ x y A B C, x ≠ y ∧ r.Panel V A i ∧ r.Panel V B j ∧ r.Panel V C k ∧
      x ∈ A ∧ y ∈ A ∧ x ∈ B ∧ y ∈ B ∧ x ∈ C ∧ y ∈ C := by
  have pi := l.panel
  have pj := m.panel
  have ei := pi.rule _ l.opp (.inl (erase_subset ..))
  have ej := pj.rule _ m.opp (.inl (erase_subset ..))
  have ne : P.erase z ≠ Q.erase z := fun h => ij (ei.symm.trans (by rw [h,ej]))
  have meet : ¬Disjoint (P.erase z) (Q.erase z) := by
    intro d
    have e : Disjoint P (Q.erase z) := by
      rw [← insert_erase l.mem]
      exact disjoint_insert_left.mpr ⟨notMem_erase _ _,d⟩
    exact ij ((pi.rule _ m.opp (.inr e)).symm.trans ej)
  obtain ⟨v,a,b,va,vb,ab,ha,hb⟩ := shared l.opp.1.1 m.opp.1.1 ne meet
  have vp : v ∈ P.erase z := by rw [ha]; simp
  have vq : v ∈ Q.erase z := by rw [hb]; simp
  have vz := (mem_erase.mp vp).1
  have xa := (mem_erase.mp (show a ∈ P.erase z by rw [ha]; simp)).1
  have xb := (mem_erase.mp (show b ∈ Q.erase z by rw [hb]; simp)).1
  obtain ⟨R,t,hr⟩ := u.orient len sub (pi.sub l.mem)
  by_cases h : v ∈ R
  · exact ⟨v,z,P,Q,R,vz,pi,pj,t,(mem_erase.mp vp).2,l.mem,(mem_erase.mp vq).2,m.mem,h,hr⟩
  have ar : a ∈ R := by have := t.cross l.opp (ei.trans_ne ik) ha; tauto
  have br : b ∈ R := by have := t.cross m.opp (ej.trans_ne jk) hb; tauto
  have pp : P = {z,v,a} := by rw [← insert_erase l.mem,ha]
  have qq : Q = {z,v,b} := by rw [← insert_erase m.mem,hb]
  have rr := triples t.len hr ar br (Ne.symm xa) (Ne.symm xb) ab
  have card : (V \ insert b P).card = 2 := by
    rw [card_sdiff_of_subset (insert_subset (t.sub br) pi.sub),
      card_insert_of_notMem (by simp [pp,xb,Ne.symm vb,Ne.symm ab]),pi.len,len]
  obtain ⟨x,y,xy,ee⟩ := card_eq_two.mp card
  have mm (d) (hd : d ∈ V \ insert b P) : d ∈ V \ P ∧ d ∈ V \ Q ∧ d ∈ V \ R := by
    simp only [pp,qq,rr,mem_sdiff,mem_insert,mem_singleton] at *
    grind
  obtain ⟨xa',xb',xc'⟩ := mm x (by rw [ee]; simp)
  obtain ⟨ya',yb',yc'⟩ := mm y (by rw [ee]; simp)
  exact ⟨x,y,_,_,_,xy,pi.flip len sub,pj.flip len sub,t.flip len sub,xa',ya',xb',yb',xc',yc'⟩
end Board
end EFX
