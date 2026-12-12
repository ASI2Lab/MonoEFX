import EFX.Finish
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)

/-- The seven-good configuration forced by a failed instance cannot exist. -/
theorem absurdBoard (r : Board n G) : False := by
  obtain ⟨M,Y,o,size⟩ := selected r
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
  obtain ⟨s,sa⟩ := o.marked ma
  obtain ⟨d,db⟩ := o.marked mb
  have sd : s ≠ d := by rintro rfl; exact ab (o.uniq mb db ma sa)
  obtain ⟨_,i,_,ci,_⟩ := sa.2.fit.free (by simp)
  let w := r.fav i
  have cent : r.Center w := center sa.1 db.1 sd ci rfl
  let V := r.O.erase w
  have len : V.card = 6 := by unfold V; rw [card_erase_of_mem cent.mem,r.seven]
  have sub : ∀ x, r.Vertex x → x ⊆ V := fun _ k => k.sub cent
  have pick (x) (mx : x ∈ M) : ∃ z, r.Flag M V z x ∧ r.Mark {w,z} x := by
    obtain ⟨q,m⟩ := o.marked mx
    obtain ⟨z,zo,ne,eq⟩ := m.remove cent
    exact ⟨z,makeFlag cent o mx m eq (mem_erase.mpr ⟨ne,zo⟩),eq ▸ m⟩
  obtain ⟨u,fa,ua⟩ := pick a ma
  obtain ⟨v,fb,vb⟩ := pick b mb
  obtain ⟨t,fc,tc⟩ := pick c mc
  have ex (x) (mx : x ∈ M) : ∃ z, r.Flag M V z x := ⟨_,(pick x mx).choose_spec.1⟩
  obtain ⟨P,Q,l,k,p,q,lk⟩ := fa.2.2.2
  obtain ⟨H,T,C,tr⟩ := triangle len sub o size ex p q lk
  have uv : u ≠ v := by rintro rfl; exact ab (o.uniq mb vb ma ua)
  have ut : u ≠ t := by rintro rfl; exact ac (o.uniq mc tc ma ua)
  have vt : v ≠ t := by rintro rfl; exact bc (o.uniq mc tc mb vb)
  have cv : V \ T = {u,v,t} := triples
    (by rw [card_sdiff_of_subset tr.vt,len,tr.three])
    (mem_sdiff.mpr ⟨fa.2.1,tr.markOut fa⟩) (mem_sdiff.mpr ⟨fb.2.1,tr.markOut fb⟩)
    (mem_sdiff.mpr ⟨fc.2.1,tr.markOut fc⟩) uv ut vt
  let owner (x : G) := if x = u then a else if x = v then b else c
  apply tr.finish (w := w) o owner
  · intro x hx
    simp only [cv,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · simpa [owner] using And.intro fa ua
    · simpa [owner,uv.symm] using And.intro fb vb
    · simpa [owner,ut.symm,vt.symm] using And.intro fc tc
  · intro x hx y hy ne
    simp only [cv,mem_insert,mem_singleton] at hx hy
    unfold owner
    split_ifs <;> grind

end Board
end EFX
