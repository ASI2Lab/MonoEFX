import EFX.Base
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 1400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {p : Pref n G} {X : Alloc n G}

theorem changed {B : Type} {U V : Multiset B} {x y : B}
    (h : V + {x} = U + {y}) {b : B} (hb : b ∈ V) : b ∈ U ∨ b = y := by
  have q : b ∈ V + {x} := Multiset.mem_add.mpr (.inl hb)
  simpa [h] using q

theorem ins {a : Finset G} {g} (hg : g ∉ a) : (insert g a).val = a.val + {g} := by
  rw [add_comm, Multiset.singleton_add, ← cons_val hg, cons_eq_insert]

theorem addSafe (p : Pref n G) (X : Alloc n G) {a : Finset G} {g} (hg : g ∉ a)
    (bound : ∀ i, p.u i a ≤ p.u i (X i)) (single : ∀ i, p.u i {g} ≤ p.u i (X i))
    (sz : a.card ≤ 1) : Safe p X (insert g a) := by
  intro i b hb
  by_cases h : g ∈ b
  · have k := card_lt_card hb
    rw [card_insert_of_notMem hg] at k
    have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr h) (by simp; omega)
    rw [← eq]; exact single i
  · exact (p.mono _ (show b ⊆ a from fun z hz =>
      (mem_insert.mp (hb.1 hz)).resolve_left fun e => h (e ▸ hz))).trans (bound i)

structure Hard (p : Pref n G) (X : Alloc n G) (g : G) : Prop where
  fair : Fair p X
  room : goods (stock X) + {g} ≤ univ.val
  opt : ∀ Y, Legal p Y → score p.u Y ≤ score p.u X
  fail : ¬Done p
  bound : Fintype.card G ≤ n+4

variable {g : G} (h : Hard p X g)
namespace Hard
include h
theorem out (a) (ha : a ∈ stock X) : g ∉ a := fun e =>
  sep h.room (subm (part ha) e) (by simp)
theorem block (i) {b : Finset G} (sub : b ⊆ insert g (X i))
    (safe : Safe p X b) : p.u i b ≤ p.u i (X i) := by
  apply le_of_not_gt
  intro hi
  let Y := Function.update X i b
  have u : ∀ j, p.u j (X j) ≤ p.u j (Y j) := by
    intro j; by_cases e : j = i
    · subst j; simpa [Y] using hi.le
    · simp [Y,e]
  have eq := upd X i b
  apply (improve p X hi).not_ge
  apply h.opt
  constructor
  · have l := val_le_iff.mpr sub
    rw [ins (h.out _ (has X i))] at l
    have r := congrArg goods eq
    simp only [gadd,gone] at r
    apply le_of_add_le_add_right (a := (X i).val)
    rw [r]
    exact le_trans (add_le_add_right l _) (by rw [← add_assoc,add_right_comm]; exact add_le_add_left h.room _)
  · intro a ha
    rcases changed eq ha with e|rfl
    · exact (h.fair _ e).up u
    · exact safe.up u
theorem floor (i) : p.u i {g} ≤ p.u i (X i) :=
  h.block i (by simp) (small p X (by simp))
theorem nonempty (i) : (X i).Nonempty := by
  by_contra! bad
  have k := h.floor i
  rw [bad] at k
  exact (p.strict i (empty_ssubset.mpr (singleton_nonempty g))).not_ge k
theorem large {s} (hs : src p.u X s) : 2 ≤ (X s).card := by
  by_contra! k
  have og := h.out _ (has X s)
  have a := addSafe p X og (fun i => le_of_not_gt (hs i)) h.floor (by omega)
  exact (p.strict s (ssubset_insert og)).not_ge (h.block s (Subset.refl _) a)

theorem fromSource (t) : ∃ s, src p.u X s ∧ reaches p.u X s t := by
  apply source
  intro Y eq up
  apply h.opt
  refine ⟨by rw [eq]; exact (Multiset.le_add_right ..).trans h.room,fun b hb =>
    (h.fair b (by rwa [← eq])).up up⟩

theorem other {s} (hs : src p.u X s) :
    ∃ Z i, Z ⊂ insert g (X s) ∧ g ∈ Z ∧ Safe p X Z ∧
      p.u i (X i) < p.u i Z ∧ ¬ reaches p.u X s i ∧ p.u s Z ≤ p.u s (X s) := by
  have og := h.out _ (has X s)
  obtain ⟨Z,sub,safe,i,hi⟩ := minimal p X ⟨s,p.strict s (ssubset_insert og)⟩
  have k := h.block s sub safe
  have zg : g ∈ Z := by
    by_contra e
    exact hs i (hi.trans_le (p.mono i (show Z ⊆ X s from
      fun a ha => (mem_insert.mp (sub ha)).resolve_left fun q => e (q ▸ ha))))
  refine ⟨Z,i,⟨sub,fun t => (p.strict s (ssubset_insert og)).not_ge ((p.mono s t).trans k)⟩,
    zg,safe,hi,?_,k⟩
  intro path
  obtain ⟨Y,eq,u,imp⟩ := move p.u X path hi
  apply (ahead p.u X imp (fun j _ => u j)).not_ge
  apply h.opt
  constructor
  · have l := val_le_iff.mpr sub
    rw [ins og] at l
    have r := congrArg goods eq
    simp only [gadd,gone] at r
    apply le_of_add_le_add_right (a := (X s).val)
    rw [r]
    exact le_trans (add_le_add_right l _) (by rw [← add_assoc,add_right_comm]; exact add_le_add_left h.room _)
  · intro a ha
    rcases changed eq ha with e|rfl
    · exact (h.fair _ e).up u
    · exact safe.up u

theorem separate {i j} (ne : i ≠ j) : Disjoint (X i) (X j) := by
  have q : {X i} + ({X j} : Bags G) ≤ stock X := by
    have r : ({i} : Multiset (Fin n)) + {j} ≤ univ.val := by
      rw [Multiset.le_iff_count]
      intro z
      simp only [Multiset.count_add,Multiset.count_univ,Multiset.count_singleton]
      split_ifs <;> grind
    have r' : Multiset.map X ({i} + ({j} : Multiset (Fin n))) ≤ stock X := Multiset.map_le_map r
    simpa using r'
  have r := (gmono q).trans ((Multiset.le_add_right ..).trans h.room)
  rw [gadd,gone,gone] at r
  exact disjoint_left.mpr fun _ i j => sep r i j
end Hard
end EFX
