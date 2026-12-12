import EFX.Count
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

theorem fork (zh : z ∈ H) (m : r.Mark {w,z} e) : e ⊆ T ∨ Disjoint T e := by
  by_cases no : e ⊆ T
  · exact .inl no
  right
  by_contra meet
  obtain ⟨x,xt,xe⟩ := meetPoint meet
  obtain ⟨su,col⟩ := h.outer m.v no xt xe
  have zs : z ∈ ({w,z} : Finset G) := by simp
  have ze := disjoint_left.mp m.2.dis zs
  have eq : insert z e = insert x H := eq_of_subset_of_card_le
    (insert_subset (mem_insert_of_mem zh) su)
    (by rw [card_insert_of_notMem ze,m.v.1.1,(h.panels x xt).len])
  obtain ⟨d,pk⟩ := m.2
  have da := pk.2.2.2.1
  have dp : r.Mate e d := ⟨_,pk.flip.back⟩
  have vd : r.Vertex d := ⟨da.1,Pair.one dp.flip.fit,
    fun _ hu => disjoint_left.mp da.2.1 (hu.hits m.1)⟩
  have dis : Disjoint (insert x H) d := by
    rw [← eq]; exact disjoint_insert_left.mpr ⟨disjoint_left.mp da.2.1 zs,da.2.2⟩
  have cd := (h.panels _ xt).rule _ vd (.inr dis)
  obtain ⟨t,et,loop⟩ := (h.panels _ xt).proper
  have ed : r.hue e d := dp.fit
  rw [col,← et] at ed
  have dt : r.hue d t := Pair.rev ed
  rw [cd,← et] at dt
  exact loop dt

theorem finish (o : r.Best M Y) (owner : G → Finset G)
    (info : ∀ z ∈ V \ T, r.Flag M V z (owner z) ∧ r.Mark {w,z} (owner z))
    (inj : ∀ x ∈ V \ T, ∀ y ∈ V \ T, x ≠ y → owner x ≠ owner y) : False := by
  have subH : H ⊆ V \ T := fun _ k => mem_sdiff.mpr ⟨h.vh k,disjoint_left.mp h.dis k⟩
  obtain ⟨x,y,xy,eq⟩ := card_eq_two.mp h.two
  have hx : x ∈ H := by simp [eq]
  have hy : y ∈ H := by simp [eq]
  obtain ⟨f,tail⟩ := card_eq_one.mp (show ((V \ T) \ H).card = 1 by
    rw [card_sdiff_of_subset subH,card_sdiff_of_subset h.vt,h.two,h.three,h.six])
  have cover : V \ T = {f,x,y} := by
    have u := sdiff_union_of_subset subH
    rw [tail,eq,singleton_union] at u
    exact u.symm
  have hf : f ∈ V \ T := by simp [cover]
  have nf := (mem_sdiff.mp (show f ∈ (V \ T) \ H by simp [tail])).2
  have fx : f ≠ x := fun k => nf (k.symm ▸ hx)
  have fy : f ≠ y := fun k => nf (k.symm ▸ hy)
  have all (z) (zh : z ∈ H) : ∃ e, r.Flag M V z e := ⟨_,(info _ (subH zh)).1⟩
  obtain ⟨ax,mx⟩ := info x (subH hx)
  obtain ⟨ay,my⟩ := info y (subH hy)
  obtain ⟨af,mf⟩ := info f hf
  have ne := inj _ (subH hx) _ (subH hy) xy
  have meet := o.meet ax.1 ay.1 ne
  have out : Disjoint T (owner x) ∧ Disjoint T (owner y) := by
    rcases h.fork hx mx with a|a <;> rcases h.fork hy my with b|b
    · exact (ne (h.one all mx.v my.v ax.1 ay.1 a b)).elim
    · exact (meet (Disjoint.mono_left a b)).elim
    · exact (meet (Disjoint.mono_right b a.symm)).elim
    · exact ⟨a,b⟩
  have locate (z) (k : z ∈ V \ T) (dis : Disjoint T (owner z)) :
      owner z ⊆ V \ T := fun _ l =>
    mem_sdiff.mpr ⟨h.sub _ (info _ k).2.v l,disjoint_right.mp dis l⟩
  have ex := locate x (subH hx) out.1
  have ey := locate y (subH hy) out.2
  rw [cover] at ex ey
  have xf : x ∈ owner f := by
    obtain ⟨u,uy,uf⟩ := meetPoint (o.meet ay.1 af.1 (inj _ (subH hy) _ hf fy.symm))
    have hu := ey uy
    have un : u ≠ f := fun k => af.2.2.1 (k ▸ uf)
    have vn : u ≠ y := fun k => ay.2.2.1 (k ▸ uy)
    have ux : u = x := by simp only [mem_insert,mem_singleton] at hu; tauto
    exact ux ▸ uf
  have yf : y ∈ owner f := by
    obtain ⟨u,ux,uf⟩ := meetPoint (o.meet ax.1 af.1 (inj _ (subH hx) _ hf fx.symm))
    have hu := ex ux
    have un : u ≠ f := fun k => af.2.2.1 (k ▸ uf)
    have vn : u ≠ x := fun k => ax.2.2.1 (k ▸ ux)
    have uy : u = y := by simp only [mem_insert,mem_singleton] at hu; tauto
    exact uy ▸ uf
  have same : H = owner f := eq_of_subset_of_card_le
    (by rw [eq]; exact insert_subset xf (singleton_subset_iff.mpr yf))
    (by rw [h.two,mf.v.1.1])
  exact h.impossible (same.symm ▸ mf.v)
end Tri

end Board
end EFX
