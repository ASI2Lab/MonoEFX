import Mathlib
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 1000000
namespace EFX
variable {n : ℕ} {B : Type} [Fintype B]
abbrev Row (n : ℕ) (B : Type) := Fin n → B
def stock (X : Row n B) := univ.val.map X
@[simp] theorem memS {X : Row n B} {b : B} : b ∈ stock X ↔ ∃ i, X i = b := by
  simp [stock]
theorem has (X : Row n B) (i) : X i ∈ stock X := memS.mpr ⟨i,rfl⟩
@[simp] theorem sizeS (X : Row n B) : (stock X).card = n := by simp [stock]
theorem upd (X : Row n B) (i) (b) :
    stock (Function.update X i b) + {X i} = stock X + {b} := by
  have h : (univ.erase i).val.map (Function.update X i b) = (univ.erase i).val.map X :=
    Multiset.map_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp (mem_val.mp hj)).1 _ _
  unfold stock
  have eq : (univ : Finset (Fin n)).val = {i} + (univ.erase i).val := by
    rw [Multiset.singleton_add, ← Finset.cons_val (notMem_erase _ _)]
    simp
  rw [eq, Multiset.map_add, h, Multiset.map_add, Multiset.map_singleton,
      Multiset.map_singleton, Function.update_self]
  ac_rfl

theorem best {α β : Type} [Finite α] [LinearOrder β] (P : α → Prop) (s : α → β)
    (h : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → s y ≤ s x := by
  letI := Fintype.ofFinite α
  obtain ⟨x,hx,hm⟩ := (univ.filter P).exists_max_image s (by simpa [Finset.Nonempty] using h)
  exact ⟨x,(mem_filter.mp hx).2,fun y hy => hm y (by simp [hy])⟩

variable {D : Type} [LinearOrder D] (w : Fin n → B → D) (X : Row n B)
def score (X : Row n B) := toLex (fun i => w i (X i))
theorem ahead {Y : Row n B} {i} (hi : w i (X i) < w i (Y i))
    (h : ∀ j, j < i → w j (X j) ≤ w j (Y j)) : score w X < score w Y := by
  obtain ⟨a,ha,hm⟩ := (univ.filter (fun j => w j (X j) < w j (Y j))).exists_min_image id
    ⟨i,by simp [hi]⟩
  refine ⟨a,fun j hj => le_antisymm (h j (lt_of_lt_of_le hj (hm i (by simp [hi])))) ?_,
    (mem_filter.mp ha).2⟩
  exact le_of_not_gt fun h' => hj.not_ge (hm j (mem_filter.mpr ⟨mem_univ _,h'⟩))

def env (i j : Fin n) := w i (X i) < w i (X j)
abbrev reaches := Relation.ReflTransGen (env w X)
def src (s) := ∀ i, ¬ env w X i s

theorem move {s t} (ht : reaches w X s t) {b} (hb : w t (X t) < w t b) :
    ∃ Y, stock Y + {X s} = stock X + {b} ∧
      (∀ i, w i (X i) ≤ w i (Y i)) ∧ w s (X s) < w s (Y s) := by
  let P (T : Finset (Fin n)) := s ∈ T ∧ ∀ j ∈ T, ∀ a, w j (X j) < w j a →
    ∃ Y, stock Y + {X s} = stock X + {a} ∧ (∀ i, w i (X i) ≤ w i (Y i)) ∧
      w s (X s) < w s (Y s) ∧ ∀ i ∉ T, Y i = X i
  have init : P {s} := by
    refine ⟨by simp, ?_⟩
    intro j hj a ha
    obtain rfl := mem_singleton.mp hj
    refine ⟨_,upd X j a,?_,by simpa, ?_⟩
    · intro i
      by_cases e : i = j
      · subst i; simpa using ha.le
      · simp [e]
    · simp_all
  obtain ⟨T,⟨hs,hT⟩,maxT⟩ := best P Finset.card ⟨_,init⟩
  have mem : t ∈ T := by
    clear hb
    induction ht with
    | refl => exact hs
    | @tail j k _ hjk hj =>
      by_contra hk
      suffices P (insert k T) from (card_lt_card (ssubset_insert hk)).not_ge (maxT _ this)
      refine ⟨mem_insert_of_mem hs,?_⟩
      intro l hl a ha
      rcases mem_insert.mp hl with rfl | hl
      · obtain ⟨Y,he,hy,hi,ho⟩ := hT j hj (X l) hjk
        refine ⟨Function.update Y l a,?_,?_,?_,?_⟩
        · have q := upd Y l a
          rw [ho l hk] at q
          calc
            _ = stock (Function.update Y l a) + {X l} + {X s} - {X l} := by
              rw [add_right_comm, add_tsub_cancel_right]
            _ = _ := by rw [q,add_right_comm,he,add_right_comm,add_tsub_cancel_right]
        · intro i
          by_cases e : i = l
          · subst i; simpa using ha.le
          · simpa [e] using hy i
        · rwa [Function.update_of_ne (show s ≠ l by rintro rfl; contradiction)]
        · intro i h
          simp only [mem_insert,not_or] at h
          rw [Function.update_of_ne h.1,ho i h.2]
      · obtain ⟨Y,he,hy,hi,ho⟩ := hT l hl a ha
        exact ⟨Y,he,hy,hi,fun i h => ho i fun hh => h (mem_insert_of_mem hh)⟩
  obtain ⟨Y,he,hy,hi,_⟩ := hT t mem b hb
  exact ⟨Y,he,hy,hi⟩

theorem source (opt : ∀ Y, stock Y = stock X → (∀ i, w i (X i) ≤ w i (Y i)) →
    score w Y ≤ score w X) (t) : ∃ s, src w X s ∧ reaches w X s t := by
  let pred (j) := univ.filter (fun i => reaches w X i j)
  have m {i j} : i ∈ pred j ↔ reaches w X i j := by simp [pred]
  obtain ⟨s,hs,hm⟩ := (pred t).exists_min_image (fun j => (pred j).card) ⟨t,m.mpr .refl⟩
  refine ⟨s,fun i hi => ?_, m.mp hs⟩
  have sub : pred i ⊆ pred s := fun _ h => m.mpr ((m.mp h).tail hi)
  have e := eq_of_subset_of_card_le sub (hm i (m.mpr ((m.mp hs).head hi)))
  have path : reaches w X s i := m.mp (by rw [e]; exact m.mpr .refl)
  obtain ⟨Y,he,hy,h⟩ := move w X path hi
  exact (ahead w X h fun j _ => hy j).not_ge (opt Y (add_right_cancel he) hy)
end EFX
