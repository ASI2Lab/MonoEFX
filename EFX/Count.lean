import EFX.Triangle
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
variable {H : Finset G} {C : G → Paint G}
namespace Tri
variable (h : r.Tri V H T C)
include h

theorem threeWay {x y z : G} (eq : T = {x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (l : r.Panel V P i) :
    ∃ a ∈ T, ∃ R, (R = P ∨ R = V \ P) ∧ T.erase a ⊆ R := by
  have vx := h.vt
  rw [eq] at vx ⊢
  have pr (u v t : G) (e : ({x,y,z} : Finset G) = {u,v,t}) (same : v ∈ P ↔ t ∈ P) :
      ∃ a ∈ ({x,y,z} : Finset G), ∃ R, (R = P ∨ R = V \ P) ∧ ({x,y,z} : Finset G).erase a ⊆ R := by
    rw [e] at vx ⊢
    refine ⟨u,mem_insert_self ..,?_⟩
    by_cases b : v ∈ P
    · exact ⟨P,.inl rfl,by simp only [subset_iff,mem_erase,mem_insert,mem_singleton]; grind⟩
    · refine ⟨V \ P,.inr rfl, fun a ha => mem_sdiff.mpr ⟨vx (mem_erase.mp ha).2,?_⟩⟩
      simp only [mem_erase,mem_insert,mem_singleton] at ha; grind
  by_cases k : y ∈ P ↔ z ∈ P
  · exact pr x y z rfl k
  by_cases m : x ∈ P ↔ z ∈ P
  · exact pr y x z (by ext; simp; tauto) m
  exact pr z x y (by ext; simp; tauto) (by tauto)

theorem side (l : r.Panel V P i) :
    ∃ a ∈ T, i = C a ∧ ∃ R, (R = P ∨ R = V \ P) ∧ T.erase a ⊆ R ∧
      ∀ b, r.Vertex b → b ⊆ R → b = T.erase a := by
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp h.three
  obtain ⟨a,at',R,pr,sub⟩ := h.threeWay eq xy xz yz l
  have u : r.Panel V R i := pr.elim (fun e => e.symm ▸ l) fun e => e.symm ▸ l.flip h.six h.sub
  have v := h.rim at'
  have col := (u.rule _ v.1 (.inl sub)).symm.trans v.2
  refine ⟨a,at',col,R,pr,sub,fun b vb br => ?_⟩
  have meet : ¬Disjoint (T.erase a) b := by
    intro d
    have q := card_le_card (union_subset sub br)
    rw [card_union_of_disjoint d,card_erase_of_mem at',h.three,vb.1.1,u.len] at q
    omega
  obtain ⟨t,ta,bt⟩ := meetPoint meet
  obtain ⟨ne,tt⟩ := mem_erase.mp ta
  have cb := (u.rule _ vb (.inl br)).trans col
  by_cases bT : b ⊆ T
  · exact h.farUnique at' vb (Disjoint.mono_right bT h.dis)
      (fun ab => by
        have tr : T ⊆ R := by
          intro g hg
          by_cases e : g = a
          · subst g; exact br ab
          · exact sub (mem_erase.mpr ⟨e,hg⟩)
        have c' := (u.rule _ (h.rim tt).1 (.inl ((erase_subset ..).trans tr))).symm.trans (h.rim tt).2
        exact ne (h.inj tt at' (c'.symm.trans col)))
  exact (ne (h.inj tt at' ((h.outer vb bT tt bt).2.symm.trans cb))).elim

theorem markOut (fl : r.Flag M V z e) : z ∉ T := by
  intro zt
  have rule (A : Finset G) (l : Paint G) (q : r.AtZ M V z e A l) : l = C z := by
    obtain ⟨a,at',eq,R,rr,sub,un⟩ := h.side q.panel
    by_cases ne : z = a
    · rwa [ne]
    have zr := sub (mem_erase.mpr ⟨ne,zt⟩)
    rcases rr with rfl|rr
    · have be := un _ q.opp (erase_subset ..)
      exact (notMem_erase _ _ (be.symm ▸ mem_erase.mpr ⟨ne,zt⟩)).elim
    · rw [rr] at zr
      exact ((mem_sdiff.mp zr).2 q.mem).elim
  obtain ⟨_,_,_,_,_,_,_,l,m,ne⟩ := fl
  exact ne ((rule _ _ l).trans (rule _ _ m).symm)

theorem heavy :
    ∃ z ∈ H, ∀ a ∈ T, ∃ x ∈ T.erase a, r.Vertex {x,z} := by
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp h.three
  have xt : x ∈ T := by simp [eq]
  have yt : y ∈ T := by simp [eq]
  have zt : z ∈ T := by simp [eq]
  obtain ⟨a,ah,va⟩ := h.neighbor xt
  obtain ⟨b,bh,vb⟩ := h.neighbor yt
  obtain ⟨c,ch,vc⟩ := h.neighbor zt
  have pair (d : G) (dh : d ∈ H) (u v) (ut : u ∈ T) (vt : v ∈ T) (uv : u ≠ v)
      (vu : r.Vertex {u,d}) (vv : r.Vertex {v,d}) :
      ∃ z ∈ H, ∀ a ∈ T, ∃ x ∈ T.erase a, r.Vertex {x,z} := by
    refine ⟨d,dh,fun t _ => ?_⟩
    by_cases e : v = t
    · subst t; exact ⟨u,mem_erase.mpr ⟨uv,ut⟩,vu⟩
    · exact ⟨v,mem_erase.mpr ⟨e,vt⟩,vv⟩
  by_cases ab : a = b
  · subst b; exact pair a ah _ _ xt yt xy va vb
  have e : H = {a,b} := (eq_of_subset_of_card_le (insert_subset ah (singleton_subset_iff.mpr bh))
    (by rw [h.two]; simp [ab])).symm
  rw [e,mem_insert,mem_singleton] at ch
  rcases ch with rfl|rfl
  · exact pair _ ah _ _ xt zt xz va vc
  · exact pair _ bh _ _ yt zt yz vb vc

theorem one (all : ∀ z ∈ H, ∃ e, r.Flag M V z e) (vb : r.Vertex b) (vc : r.Vertex c)
    (bm : b ∈ M) (cm : c ∈ M) (bt : b ⊆ T) (ct : c ⊆ T) : b = c := by
  obtain ⟨z,zh,many⟩ := h.heavy
  obtain ⟨e,_,_,_,P,Q,i,j,l,m,ij⟩ := all z zh
  have zn := disjoint_left.mp h.dis zh
  have exclude (A : Finset G) (k : Paint G) (q : r.AtZ M V z e A k) :
      ∃ a ∈ T, k = C a ∧ T.erase a ∉ M := by
    obtain ⟨a,at',eq,R,pr,sub,un⟩ := h.side q.panel
    refine ⟨a,at',eq,?_⟩
    rcases pr with rfl|rfl
    · obtain ⟨d,da,v⟩ := many _ at'
      have r' := un _ v (insert_subset (sub da) (singleton_subset_iff.mpr q.mem))
      exact (zn (mem_erase.mp (r' ▸ (show z ∈ ({d,z}:Finset G) by simp))).2).elim
    · obtain ⟨f,vf,ss,notm⟩ := q.low
      rwa [← un f vf ss]
  obtain ⟨a,at',ia,na⟩ := exclude _ _ l
  obtain ⟨d,dt,jd,nd⟩ := exclude _ _ m
  have ad : a ≠ d := by rintro rfl; exact ij (ia.trans jd.symm)
  have both (u : Finset G) (vu : r.Vertex u) (um : u ∈ M) (ut : u ⊆ T) : u = {a,d} := by
    have mem (t) (tt : t ∈ T) (nt : T.erase t ∉ M) : t ∈ u := by
      by_contra k
      exact nt (h.farUnique tt vu (Disjoint.mono_right ut h.dis) k ▸ um)
    exact (eq_of_subset_of_card_le (insert_subset (mem _ at' na) (singleton_subset_iff.mpr (mem _ dt nd)))
      (by rw [vu.1.1]; simp [ad])).symm
  exact (both _ vb bm bt).trans (both _ vc cm ct).symm
end Tri

end Board
end EFX
