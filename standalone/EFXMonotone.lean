import Mathlib

-- Complete EFX for monotone valuations, m ≤ n + 4.
-- Generated from the modular proof by flatten.py. Load this file alone.

-- EFX/Spec.lean
namespace EFX

def Statement : Prop :=
  ∀ (n m : ℕ), 0 < n → m ≤ n + 4 →
  ∀ v : Fin n → Finset (Fin m) → ℝ,
  (∀ i S, 0 ≤ v i S) → (∀ i, Monotone (v i)) →
  ∃ X : Fin n → Finset (Fin m),
    (∀ g, ∃! i, g ∈ X i) ∧
    ∀ i j, ∀ g ∈ X j, v i ((X j).erase g) ≤ v i (X i)

end EFX

-- EFX/Move.lean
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

-- EFX/Switch.lean
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 1500000
namespace EFX
variable {n : ℕ} {B D : Type} [Fintype B] [DecidableEq B] [LinearOrder D]
variable (w : Fin n → B → D) (X Y : Row n B)

theorem cut {T : Finset B} {x : B} (hx : x ∈ T)
    (pos : (stock Y).count x < (stock X).count x)
    (ge : ∀ a ∈ T, (stock Y).count a ≤ (stock X).count a) :
    ∃ i, X i ∈ T ∧ Y i ∉ T := by
  have count (Z : Row n B) : ∑ b ∈ T, (stock Z).count b = #(univ.filter fun i => Z i ∈ T) := by
    have one (b : B) : (stock Z).count b = #(univ.filter fun i => b = Z i) := by
      rw [stock, Multiset.count_map]; rfl
    simp_rw [one, Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  have h := Finset.sum_lt_sum ge ⟨x,hx,pos⟩
  rw [count,count] at h
  by_contra! bad
  exact h.not_ge (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,bad i (mem_filter.mp hi).2⟩)

theorem switch (inj : ∀ i, Function.Injective (w i)) {x : B}
    (pos : (stock Y).count x < (stock X).count x) :
    ∃ y U V, (stock X).count y < (stock Y).count y ∧
    stock U + {x} = stock X + {y} ∧ stock V + {y} = stock Y + {x} ∧
    (∀ i, (U i = X i ∧ V i = Y i) ∨ (U i = Y i ∧ V i = X i ∧
        (stock Y).count (X i) ≤ (stock X).count (X i) ∧ Y i ≠ x)) ∧
    (score w X < score w U ∨ score w Y < score w V) := by
  let R (T : Finset B) (b : B) := ∃ U V : Row n B,
    stock U + {x} = stock X + {b} ∧ stock V + {b} = stock Y + {x} ∧
    ∀ i, (U i = X i ∧ V i = Y i) ∨ (U i = Y i ∧ V i = X i ∧
        (stock Y).count (X i) ≤ (stock X).count (X i) ∧ Y i ≠ x ∧ Y i ∈ T)
  have h : ∃ b, (stock X).count b < (stock Y).count b ∧ R univ b := by
    let P (T : Finset B) := x ∈ T ∧ ∀ b ∈ T, R T b
    obtain ⟨T,⟨hx,hT⟩,mx⟩ := best P Finset.card ⟨{x},by
      refine ⟨by simp,?_⟩
      intro b hb
      rw [mem_singleton.mp hb]
      exact ⟨X,Y,rfl,rfl,fun i => Or.inl ⟨rfl,rfl⟩⟩⟩
    have mono {a} {L : Finset B} (hl : T ⊆ L) (p : R T a) : R L a := by
      obtain ⟨U,V,u,v,d⟩ := p
      exact ⟨U,V,u,v,fun i => (d i).imp_right fun ⟨s,t,r,e,l⟩ => ⟨s,t,r,e,hl l⟩⟩
    by_contra! bad
    have ge : ∀ a ∈ T, (stock Y).count a ≤ (stock X).count a :=
      fun a ha => le_of_not_gt fun e => bad a e (mono (subset_univ _) (hT a ha))
    obtain ⟨i,hi,ho⟩ := cut X Y hx pos ge
    obtain ⟨U,V,u,v,d⟩ := hT _ hi
    obtain ⟨ui,vi⟩ := (d i).resolve_right fun h => ho h.2.2.2.2
    apply (card_lt_card (ssubset_insert ho)).not_ge
    apply mx
    refine ⟨mem_insert_of_mem hx,fun b hb => ?_⟩
    rcases mem_insert.mp hb with rfl | hh
    · refine ⟨Function.update U i (Y i),Function.update V i (X i),?_,?_,?_⟩
      · have q := upd U i (Y i)
        rw [ui] at q
        apply add_right_cancel (b := {X i})
        rw [add_right_comm, q, add_right_comm, u, add_right_comm]
      · have q := upd V i (X i)
        rw [vi] at q
        rw [q,v]
      · intro j
        by_cases e : j = i
        · subst j
          exact Or.inr ⟨Function.update_self .., Function.update_self .., ge _ hi,
            fun h => ho (h.symm ▸ hx),mem_insert_self ..⟩
        · rw [Function.update_of_ne e, Function.update_of_ne e]
          exact (d j).imp_right fun ⟨s,t,r,e,l⟩ => ⟨s,t,r,e,mem_insert_of_mem l⟩
    · exact mono (subset_insert ..) (hT _ hh)
  obtain ⟨b,neg,U,V,u,v,d⟩ := h
  refine ⟨b,U,V,neg,u,v,fun i => (d i).imp_right fun ⟨s,t,r,e,_⟩ => ⟨s,t,r,e⟩,?_⟩
  have ex : ∃ i, X i ≠ U i := by
    by_contra! same
    rw [← funext same] at u
    have e : x = b := by simpa using add_left_cancel u
    subst b; exact pos.not_ge neg.le
  obtain ⟨i,hi,hm⟩ := (univ.filter fun j => X j ≠ U j).exists_min_image id (by simpa [Finset.Nonempty] using ex)
  have ne := (mem_filter.mp hi).2
  have old : ∀ j, j < i → U j = X j ∧ V j = Y j := by
    intro j hj
    rcases d j with h'|⟨s,t,_⟩
    · exact h'
    have e : X j = U j := by_contra fun h => hj.not_ge (hm j (by simp [h]))
    exact ⟨e.symm, t.trans (e.trans s)⟩
  obtain ⟨s,t,_⟩ := (d i).resolve_left fun hh => ne hh.1.symm
  rcases lt_or_gt_of_ne (show w i (X i) ≠ w i (U i) from fun e => ne (inj i e)) with p|p
  · exact Or.inl (ahead w X p fun j h => by rw [(old j h).1])
  · refine Or.inr (ahead w Y (i := i) ?_ fun j h => by rw [(old j h).2])
    rwa [t, ← s]
end EFX

-- EFX/Base.lean
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 1200000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
abbrev Bags (G : Type) := Multiset (Finset G)
abbrev Alloc (n : ℕ) (G : Type) := Row n (Finset G)
def goods (L : Bags G) := L.bind Finset.val
@[simp] theorem gadd (P Q : Bags G) : goods (P+Q) = goods P + goods Q := Multiset.add_bind ..
@[simp] theorem gone (a : Finset G) : goods {a} = a.val := Multiset.singleton_bind ..
@[simp] theorem gzero : goods (0 : Bags G) = 0 := by simp [goods]
theorem gmono {P Q : Bags G} (h : P ≤ Q) : goods P ≤ goods Q := by
  obtain ⟨R,rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [gadd]; exact Multiset.le_add_right ..
theorem part {b : Finset G} {L : Bags G} (h : b ∈ L) : b.val ≤ goods L := by
  simpa using gmono (Multiset.singleton_le.mpr h)
theorem plus {a b : Finset G} (h : Disjoint a b) : (a ∪ b).val = a.val + b.val :=
  by rw [← disjUnion_eq_union _ _ h]; rfl
theorem sep {a b : Multiset G} (h : a + b ≤ univ.val) {g} (ha : g ∈ a) (hb : g ∈ b) : False := by
  have k := Multiset.le_iff_count.mp h g
  rw [Multiset.count_add,Multiset.count_univ] at k
  have := Multiset.count_pos.mpr ha
  have := Multiset.count_pos.mpr hb
  omega
theorem subm {B : Type} {a b : Multiset B} (h : a ≤ b) {x} (hx : x ∈ a) : x ∈ b :=
  Multiset.mem_of_le h hx
theorem unique (X : Alloc n G) (e : goods (stock X) = univ.val) :
    ∀ g, ∃! i, g ∈ X i := by
  intro g
  have hm : g ∈ goods (stock X) := e.symm ▸ mem_val.mpr (mem_univ g)
  obtain ⟨a,ha,hg⟩ := Multiset.mem_bind.mp hm
  obtain ⟨i,rfl⟩ := memS.mp ha
  refine ⟨i,hg, fun j hj => ?_⟩
  by_contra ne
  have k : {X i} + ({X j} : Bags G) ≤ stock X := by
    have q : ({i} : Multiset (Fin n)) + {j} ≤ univ.val := by
      rw [Multiset.le_iff_count]
      intro z
      simp only [Multiset.count_add,Multiset.count_univ,Multiset.count_singleton]
      split_ifs <;> grind
    have qq : Multiset.map X ({i} + ({j} : Multiset (Fin n))) ≤ stock X := Multiset.map_le_map q
    simpa using qq
  have q := gmono k
  rw [gadd,gone,gone,e] at q
  exact sep q hg hj

structure Pref (n : ℕ) (G : Type) where
  u : Fin n → Finset G → ℕ
  inj : ∀ i, Function.Injective (u i)
  strict : ∀ i, StrictMono (u i)
variable (p : Pref n G) (X : Alloc n G)
theorem Pref.mono (i) {a b : Finset G} (h : a ⊆ b) : p.u i a ≤ p.u i b :=
  (p.strict i).monotone h
theorem Pref.empty (i) (a : Finset G) : p.u i ∅ ≤ p.u i a := p.mono i (empty_subset _)
def Safe (b : Finset G) := ∀ i, ∀ a, a ⊂ b → p.u i a ≤ p.u i (X i)
def Fair := ∀ b ∈ stock X, Safe p X b
def Legal := goods (stock X) ≤ univ.val ∧ Fair p X
def Done := ∃ Y, goods (stock Y) = univ.val ∧ Fair p Y
theorem Safe.up {p : Pref n G} {X Y : Alloc n G} {b} (h : Safe p X b)
    (q : ∀ i, p.u i (X i) ≤ p.u i (Y i)) : Safe p Y b :=
  fun i a e => (h i a e).trans (q i)
theorem small {b : Finset G} (h : b.card ≤ 1) : Safe p X b := by
  intro i a ha
  have := card_lt_card ha
  rw [show a = ∅ from card_eq_zero.mp (by omega)]
  exact p.empty ..
theorem improve {i b} (h : p.u i (X i) < p.u i b) :
    score p.u X < score p.u (Function.update X i b) :=
  ahead p.u X (i := i) (by simpa using h) fun j hj => by simp [hj.ne]
theorem minimal {T : Finset G} (ex : ∃ i, p.u i (X i) < p.u i T) :
    ∃ b, b ⊆ T ∧ Safe p X b ∧ ∃ i, p.u i (X i) < p.u i b := by
  let F := T.powerset.filter fun b => ∃ i, p.u i (X i) < p.u i b
  obtain ⟨b,hb,minb⟩ := F.exists_min_image Finset.card ⟨T,by simp [F,ex]⟩
  obtain ⟨h,q⟩ := mem_filter.mp hb
  have sub := mem_powerset.mp h
  refine ⟨b,sub,fun i a ha => le_of_not_gt fun hi => ?_,q⟩
  exact (card_lt_card ha).not_ge (minb a (mem_filter.mpr
    ⟨mem_powerset.mpr (ha.1.trans sub),i,hi⟩))
theorem existsOpt : ∃ X, Legal p X ∧ ∀ Y, Legal p Y → score p.u Y ≤ score p.u X := by
  apply best
  refine ⟨fun _ => ∅,?_,?_⟩
  · suffices goods (stock (fun _ : Fin n => (∅ : Finset G))) = 0 by simp [this]
    by_contra h
    obtain ⟨g,hg⟩ := Multiset.exists_mem_of_ne_zero h
    obtain ⟨a,ha,q⟩ := Multiset.mem_bind.mp hg
    obtain ⟨i,rfl⟩ := memS.mp ha
    exact notMem_empty g q
  · intro b hb
    obtain ⟨i,rfl⟩ := memS.mp hb
    exact small _ _ (by simp)
theorem reduce (h : ∀ (p : Pref n G), Done p) (v : Fin n → Finset G → ℝ)
    (mon : ∀ i, Monotone (v i)) :
    ∃ X : Alloc n G, (∀ g, ∃! i, g ∈ X i) ∧ ∀ i j, ∀ g ∈ X j, v i ((X j).erase g) ≤ v i (X i) := by
  let tag := Fintype.equivFin (Finset G)
  let f (i) (a : Finset G) := toLex (v i a,toLex (a.card,tag a))
  let u (i) (a) := (univ.filter fun b => f i b < f i a).card
  have rise (i) {a b} (ab : f i a < f i b) : u i a < u i b := by
    apply card_lt_card
    refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hx).2 ab⟩,fun h' => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (h' (mem_filter.mpr ⟨mem_univ a,ab⟩))).2
  have inj (i) : Function.Injective (u i) := by
    intro a b e
    rcases lt_trichotomy (f i a) (f i b) with l|q|l
    · exact ((rise i l).ne e).elim
    · exact tag.injective (congrArg (fun z => (ofLex (ofLex z).2).2) q)
    · exact ((rise i l).ne e.symm).elim
  have st (i) : StrictMono (u i) := by
    intro a b hab
    apply rise
    rcases (mon i hab.le).eq_or_lt with e|l
    · unfold f; rw [e]; exact Prod.Lex.right _ (Prod.Lex.left _ _ (card_lt_card hab))
    · exact Prod.Lex.left _ _ l
  obtain ⟨X,hx,hf⟩ := h ⟨u,inj,st⟩
  refine ⟨X,unique X hx,fun i j g hg => le_of_not_gt fun l => ?_⟩
  exact (rise i (a := X i) (b := (X j).erase g) (Prod.Lex.left _ _ l)).not_ge
    (hf _ (has X j) i _ (erase_ssubset hg))
end EFX

-- EFX/Global.lean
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

-- EFX/Two.lean
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 1800000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {p : Pref n G} {X : Alloc n G} {g : G}
theorem rewind {w : Fin n → Finset G → ℕ} {B A t : Fin n} {Z}
    (hb : src w X B) (ne : A ≠ B) (r : reaches w X A t) :
    t ≠ B ∧ reaches w (Function.update X B Z) A t := by
  induction r with
  | refl => exact ⟨ne,.refl⟩
  | @tail i j _ e ih =>
    have k : j ≠ B := by rintro rfl; exact hb i e
    exact ⟨k,ih.2.tail (by simpa [env,ih.1,k] using e)⟩

theorem two (h : Hard p X g) {A B : Fin n} (lt : A < B) (a : src p.u X A)
    (b : src p.u X B) (smallAll : ∀ i, i ≠ A → i ≠ B → (X i).card ≤ 1) : False := by
  have split (t) : reaches p.u X A t ∨ reaches p.u X B t := by
    obtain ⟨s,hs,path⟩ := h.fromSource t
    have := h.large hs
    by_cases e : s = A
    · exact Or.inl (e ▸ path)
    by_cases f : s = B
    · exact Or.inr (f ▸ path)
    have := smallAll s e f
    omega
  obtain ⟨Z,i,sub,zg,safe,hi,hn,zle⟩ := h.other b
  let Y := Function.update X B Z
  have ya : Y A = X A := Function.update_of_ne lt.ne _ _
  have yb : Y B = Z := Function.update_self ..
  have lo (j) : p.u j (Y j) ≤ p.u j (X j) := by
    by_cases e : j = B
    · subst j; rwa [yb]
    · simp [Y,e]
  have ri := rewind (Z := Z) b lt.ne ((split i).resolve_right hn)
  have rb : reaches p.u Y A B :=
    ri.2.tail (by simpa [env,Y,ri.1] using hi)
  have all (t) : reaches p.u Y A t := by
    rcases split t with r|r
    · exact (rewind b lt.ne r).2
    · induction r with
      | refl => exact rb
      | @tail j k _ e ih =>
        have ne : k ≠ B := by rintro rfl; exact b j e
        exact ih.tail ((lo j).trans_lt (by simpa [Y,ne] using (show p.u j (X j) < p.u j (X k) from e)))
  let R := insert g (X B) \ Z
  have Rn : R.Nonempty := sdiff_nonempty.mpr sub.2
  have d : Disjoint (X A) R := by
    apply Disjoint.mono_right (show R ⊆ insert g (X B) from sdiff_subset)
    exact disjoint_insert_right.mpr ⟨h.out _ (has X A),h.separate lt.ne⟩
  have strict : X A ⊂ X A ∪ R := by
    obtain ⟨x,hx⟩ := Rn
    exact ⟨subset_union_left,fun q => disjoint_left.mp d (q (mem_union_right _ hx)) hx⟩
  obtain ⟨W,ws,sw,j,hj⟩ := minimal p Y ⟨A,by rw [ya]; exact p.strict A strict⟩
  obtain ⟨U,eq,up,win⟩ := move p.u Y (all j) hj
  rw [ya] at win eq
  have prior (k) (ne : k ≠ B) : p.u k (X k) ≤ p.u k (U k) := by
    simpa [Y,ne] using up k
  apply (ahead p.u X win fun k e => prior k (e.trans lt).ne).not_ge
  apply h.opt
  have e : stock U + {X A} + {X B} = stock X + {Z} + {W} := by
    rw [eq,add_right_comm,show stock Y + {X B} = _ from upd X B Z]
  constructor
  · have r := congrArg goods e
    simp only [gadd,gone] at r
    have ss := val_le_iff.mpr ws
    rw [plus d] at ss
    have merge : R.val + Z.val = (X B).val + {g} := by
      rw [← plus (show Disjoint R Z from disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2),sdiff_union_of_subset sub.1,
        ins (h.out _ (has X B))]
    apply le_of_add_le_add_right (a := (X B).val)
    apply le_of_add_le_add_right (a := (X A).val)
    rw [add_right_comm,r]
    calc
      _ ≤ goods (stock X) + Z.val + ((X A).val + R.val) := add_le_add_right ss _
      _ = goods (stock X) + (R.val + Z.val) + (X A).val := by ac_rfl
      _ = goods (stock X) + {g} + (X B).val + (X A).val := by rw [merge]; ac_rfl
      _ ≤ _ := add_le_add_left (add_le_add_left h.room _) _
  · intro D hd
    rcases changed eq hd with m|rfl
    · obtain ⟨k,rfl⟩ := memS.mp m
      by_cases ka : k = A
      · subst k
        rw [ya] at hd ⊢
        by_cases z : W = X A
        · rw [← z]; exact sw.up up
        · exfalso
          have m' := hd
          have l := Multiset.le_iff_count.mp (show ({X A} : Bags G) ≤ stock U from Multiset.singleton_le.mpr m') (X A)
          have q := congrArg (Multiset.count (X A)) e
          have dif : X A ≠ Z := fun k => h.out _ (has X A) (k.symm ▸ zg)
          have one : (stock X).count (X A) = 1 := by
            have k : ∀ j, X A = X j ↔ j = A := by
              intro j
              refine ⟨fun eq' => ?_,by rintro rfl; rfl⟩
              by_contra ne
              obtain ⟨x,hx⟩ := h.nonempty j
              exact disjoint_left.mp (h.separate ne) hx (eq'.symm ▸ hx)
            rw [stock,Multiset.count_map, ← Finset.filter_val]
            change (univ.filter (fun j => X A = X j)).card = 1
            rw [show (univ.filter (fun j => X A = X j)) = {A} by ext; simp [k]]; simp
          simp only [Multiset.count_add, Multiset.count_singleton,one,if_true,if_pos rfl,if_neg dif,if_neg (Ne.symm z)] at q l
          omega
      by_cases kb : k = B
      · subst k
        rw [yb]
        intro l d' hd'
        by_cases lB : l = B
        · subst l; apply le_trans _ (up B); rw [yb]; exact p.mono _ hd'.1
        · exact (safe _ _ hd').trans (prior l lB)
      · rw [show Y k = X k from Function.update_of_ne kb _ _]
        exact small p U (smallAll k ka kb)
    · exact sw.up up
end EFX

-- EFX/Arena.lean
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 1800000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]

/-- A seven-good instance has two acceptable outcomes before the last insertion.
The multiset equations track the goods themselves, including those valued at zero. -/
def SevenResult (p : Pref n G) (O : Finset G) (L : Bags G) (X : Alloc n G) : Prop :=
  ∃ Y : Alloc n G, Fair p Y ∧
    (∀ i, (∀ g ∈ O, p.u i {g} ≤ p.u i (Y i)) ∧
      (X i ∈ L → p.u i (X i) ≤ p.u i (Y i))) ∧
    (∀ i, Y i ≠ ∅) ∧ (∀ b ∈ L, b ∈ stock Y) ∧
    (goods (stock Y) = univ.val ∨
     ∃ (g : G) (s : Fin n), g ∈ O ∧ goods (stock Y) + {g} = univ.val ∧
       Y s ∈ L ∧ (Y s).card = 1 ∧ (∀ i, p.u i (Y s) ≤ p.u i (Y i)) ∧
       ∃ a b c : Finset G, a.card = 2 ∧ b.card = 2 ∧ c.card = 2 ∧
         a.val + b.val + c.val + {g} = O.val ∧ stock Y = L + {a} + {b} + {c})

/-- The global proof only needs an unrestricted complete allocation. -/
theorem SevenResult.toDone {p : Pref n G} {O : Finset G} {L : Bags G} {X : Alloc n G}
    (h : SevenResult p O L X) : Done p := by
  obtain ⟨Y,f,bounds,_,_,full|⟨g,s,go,ge,_,len,hs,_⟩⟩ := h
  · exact ⟨Y,full,f⟩
  · have og : g ∉ Y s := fun k => sep ge.le (subm (part (has Y s)) k) (by simp)
    have safe := addSafe p Y og hs (fun i => (bounds i).1 g go) len.le
    let U := Function.update Y s (insert g (Y s))
    have up (i) : p.u i (Y i) ≤ p.u i (U i) := by
      by_cases e : i = s
      · subst i; simpa [U] using p.mono s (subset_insert g (Y s))
      · simp [U,e]
    refine ⟨U,?_,?_⟩
    · have q := congrArg goods (upd Y s (insert g (Y s)))
      rw [gadd,gone,gadd,gone,ins og,← add_assoc,add_right_comm _ (Y s).val,ge] at q
      exact add_right_cancel q
    · intro l hl
      rcases changed (upd Y s (insert g (Y s))) hl with h|rfl
      · exact (f _ h).up up
      · exact safe.up up

structure Board (n : ℕ) (G : Type) [Fintype G] [DecidableEq G] where
  p : Pref n G
  O : Finset G
  L : Bags G
  X : Alloc n G
  seven : O.card = 7
  size : L.card + 3 = n
  single : ∀ b ∈ L, Finset.card b = 1
  cover : goods L + O.val = univ.val
  initial : ∃ x y z : Finset G, x.card = 2 ∧ y.card = 2 ∧ z.card = 2 ∧
    x.val + y.val + z.val ≤ O.val ∧ stock X = L + {x} + {y} + {z}
  floor : ∀ i, ∀ g ∈ O, p.u i {g} ≤ p.u i (X i)
  fail : ¬ SevenResult p O L X
theorem split3 {B : Type} {P : Multiset B} (h : P.card = 3) :
    ∃ x y z, P = {x} + {y} + {z} := by
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < P.card by omega)
  obtain ⟨A,e⟩ := Multiset.exists_cons_of_mem hx
  rw [← Multiset.singleton_add] at e
  subst P
  simp only [Multiset.card_add,Multiset.card_singleton] at h
  obtain ⟨y,hy⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < A.card by omega)
  obtain ⟨B,e⟩ := Multiset.exists_cons_of_mem hy
  rw [← Multiset.singleton_add] at e
  subst A
  simp only [Multiset.card_add,Multiset.card_singleton] at h
  obtain ⟨z,rfl⟩ := Multiset.card_eq_one.mp (show B.card = 1 by omega)
  exact ⟨x,y,z,(add_assoc ..).symm⟩

theorem board {p : Pref n G} (hn : 0 < n) (hm : Fintype.card G ≤ n+4)
    (fail : ¬Done p) : Nonempty (Board n G) := by
  obtain ⟨X,⟨leg,f⟩,opt⟩ := existsOpt p
  have m : ¬univ.val ≤ goods (stock X) := fun k => fail ⟨X,le_antisymm leg k,f⟩
  rw [Multiset.le_iff_count] at m
  push Not at m
  obtain ⟨g,hg⟩ := m
  have h : Hard p X g := by
    refine ⟨f,Multiset.le_iff_count.mpr fun a => ?_,opt,fail,hm⟩
    rw [Multiset.count_add,Multiset.count_singleton]
    split
    · subst a; exact hg
    · simpa using Multiset.le_iff_count.mp leg a
  obtain ⟨a,ha,_⟩ := h.fromSource ⟨0,hn⟩
  obtain ⟨_,i,_,_,_,_,bad,_⟩ := h.other ha
  obtain ⟨b,hb,path⟩ := h.fromSource i
  have ne : a ≠ b := by rintro rfl; contradiction
  have ex : ∃ c, c ≠ a ∧ c ≠ b ∧ 2 ≤ (X c).card := by
    by_contra! no
    rcases lt_or_gt_of_ne ne with l|l
    · exact two h l ha hb fun j x y => Nat.le_of_lt_succ (no j x y)
    · exact two h l hb ha fun j y x => Nat.le_of_lt_succ (no j x y)
  obtain ⟨c,ca,cb,hc⟩ := ex
  let L := (univ \ {a,b,c}).val.map X
  have dec : stock X = L + {X a} + {X b} + {X c} := by
    have de : (univ : Finset (Fin n)).val =
        (univ \ {a,b,c}).val + {a} + {b} + {c} := by
      let S : Finset (Fin n) := {a,b,c}
      have e := plus (show Disjoint (univ \ S) S from disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2)
      rw [sdiff_union_of_subset (subset_univ _)] at e
      have se : S.val = {c} + {b} + {a} := by
        unfold S
        rw [ins (by simp [ne,ca.symm] : a ∉ ({b,c} : Finset (Fin n))),ins (by simp [cb.symm] : b ∉ ({c} : Finset (Fin n)))]
        rfl
      rw [se] at e
      exact e.trans (by unfold S; ac_rfl)
    unfold stock; rw [de]; simp [L]
  have len := sizeS X
  rw [dec] at len
  simp only [Multiset.card_add,Multiset.card_singleton] at len
  have minL : ∀ b ∈ L, 0 < Finset.card b := by
    intro d hd
    obtain ⟨j,rfl⟩ := memS.mp (show d ∈ stock X by rw [dec]; simp [hd])
    exact card_pos.mpr (h.nonempty j)
  have count (P : Bags G) (u : ∀ d ∈ P, 0 < Finset.card d) :
      P.card ≤ (goods P).card ∧ (P.card = (goods P).card → ∀ d ∈ P, Finset.card d = 1) := by
    induction P using Multiset.induction_on with
    | empty => simp
    | @cons x s ih =>
      rw [← Multiset.singleton_add] at *
      have k := u x (by simp)
      obtain ⟨v,t⟩ := ih fun y hy => u y (by simp [hy])
      simp only [gadd,gone,Multiset.card_add,Multiset.card_singleton,Finset.card_val]
      refine ⟨by omega, fun e d hd => ?_⟩
      simp only [Multiset.mem_add,Multiset.mem_singleton] at hd
      rcases hd with rfl|hd
      · omega
      · exact t (by omega) _ hd
  obtain ⟨lb,sl⟩ := count L minL
  have room := h.room
  rw [dec] at room
  simp only [gadd,gone] at room
  have bound := Multiset.card_le_card room
  simp only [Multiset.card_add,Multiset.card_singleton,Finset.card_val,card_univ] at bound
  have la := h.large ha
  have lb' := h.large hb
  let M := (X a).val + (X b).val + (X c).val + {g}
  have me : goods L + M = univ.val := by
    apply Multiset.eq_of_le_of_card_le
    · simpa [M,add_assoc] using room
    · simp only [M,Multiset.card_add,Multiset.card_singleton,Finset.card_val,card_univ]; omega
  have nd : M.Nodup := (Multiset.nodup_add.mp (me.symm ▸ (univ : Finset G).nodup :
      (goods L + M).Nodup)).2.1
  let O : Finset G := ⟨M,nd⟩
  refine ⟨⟨p,O,L,X,?_,by omega,sl (by omega),me,
    ⟨X a,X b,X c,by omega,by omega,by omega,Multiset.le_add_right ..,dec⟩,?_,fun res => fail res.toDone⟩⟩
  · change M.card = 7
    simp only [M,Multiset.card_add,Multiset.card_singleton,Finset.card_val]; omega
  · intro j d hd
    have q (k) (hk : 2 ≤ (X k).card) (hd' : d ∈ X k) : p.u j {d} ≤ p.u j (X j) :=
      f _ (has X k) j _ ⟨singleton_subset_iff.mpr hd',fun e => by have := card_le_card e; simp at this; omega⟩
    change d ∈ M at hd
    simp only [M,Multiset.mem_add,mem_val,Multiset.mem_singleton] at hd
    rcases hd with ((x|x)|x)|rfl
    · exact q _ la x
    · exact q _ lb' x
    · exact q _ hc x
    · exact h.floor j
end EFX

-- EFX/Fit.lean
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
def Core (i) := r.X i ∉ r.L
def Edge (a : Finset G) := a.card = 2 ∧ a ⊆ r.O
def Ok (Y : Alloc n G) := ∀ i, Y i = ∅ ∨
    (∀ g ∈ r.O, r.p.u i {g} ≤ r.p.u i (Y i)) ∧
    (¬ r.Core i → r.p.u i (r.X i) ≤ r.p.u i (Y i))
def used (Y : Alloc n G) := (stock Y).filter (· ≠ ∅)
def Fit (M : Bags G) (Y : Alloc n G) := r.Ok Y ∧ used Y = r.L + M
def Feas (M : Bags G) := ∃ Y, r.Fit M Y
abbrev val := score r.p.u
def vacant (Y : Alloc n G) := univ.filter (fun i => Y i = ∅)
variable {r} {M N : Bags G} {Y Z : Alloc n G} {a b : Finset G}
@[simp] theorem usedCount (Y : Alloc n G) (a : Finset G) :
    (used Y).count a = if a ≠ ∅ then (stock Y).count a else 0 := by
  simp [used,Multiset.count_filter]
theorem num (Y : Alloc n G) : (stock Y).count ∅ = (vacant Y).card := by
  rw [stock,Multiset.count_map]
  simp only [vacant,filter_val,eq_comm]; rfl
theorem Fit.size (h : r.Fit M Y) : (vacant Y).card + M.card = 3 := by
  have e : (used Y).card + (vacant Y).card = n := by
    have d := Multiset.filter_add_not (· ≠ (∅ : Finset G)) (stock Y)
    have q := congrArg Multiset.card d
    simp only [Multiset.card_add, sizeS, not_not] at q
    have e' : ((stock Y).filter (· = ∅)).card = (stock Y).count ∅ := by
      rw [Multiset.count,Multiset.countP_eq_card_filter]; simp only [eq_comm]
    rw [e',num] at q
    exact q
  rw [h.2,Multiset.card_add] at e
  have := r.size
  omega
theorem Fit.bound (h : r.Fit M Y) : M.card ≤ 3 := by have := h.size; omega
theorem Fit.full (h : r.Fit M Y) (m : M.card = 3) : stock Y = r.L + M := by
  have q : r.L + M ≤ stock Y := h.2 ▸ (Multiset.filter_le _ _ : used Y ≤ stock Y)
  exact (Multiset.eq_of_le_of_card_le q (by rw [sizeS,Multiset.card_add,m,r.size])).symm
theorem Fit.no (h : r.Fit M Y) {b} (hb : b ∈ M) : b ≠ ∅ := by
  have d : b ∈ used Y := by rw [h.2]; simp [hb]
  exact (Multiset.mem_filter.mp d).2
theorem Fit.ofFull (h : r.Ok Y) (e : stock Y = r.L + M)
    (m : ∀ a ∈ M, a ≠ ∅) : r.Fit M Y := by
  refine ⟨h,?_⟩
  rw [used,e]
  apply Multiset.filter_eq_self.mpr
  intro b hb
  rcases Multiset.mem_add.mp hb with q|q
  · have := r.single _ q; rintro rfl; simp at this
  · exact m _ q
theorem Fit.incl (h : r.Fit M Y) (sub : N ≤ M) : r.Feas N := by
  suffices aux : ∀ K : Bags G, ∀ U, r.Fit (N + K) U → r.Feas N by
    obtain ⟨K,rfl⟩ := Multiset.le_iff_exists_add.mp sub
    exact aux K Y h
  intro K
  induction K using Multiset.induction_on with
  | empty => simp [Feas]; exact fun U q => ⟨U,q⟩
  | @cons b K ih =>
    intro U q
    rw [← Multiset.singleton_add,add_comm ({b} : Bags G),← add_assoc] at q
    have ne := q.no (show b ∈ N + K + {b} by simp)
    have mb : b ∈ used U := by rw [q.2]; simp
    obtain ⟨i,ei⟩ := memS.mp (Multiset.mem_filter.mp mb).1
    refine ih (Function.update U i ∅) ⟨?_,?_⟩
    · intro j
      by_cases e : j = i
      · subst j; simp
      · simpa [e] using q.1 j
    · have d := congrArg (Multiset.filter (· ≠ (∅ : Finset G))) (upd U i ∅)
      rw [ei,Multiset.filter_add,Multiset.filter_add] at d
      simp only [Multiset.filter_singleton,if_pos ne,ne_eq,not_true_eq_false,if_false,Multiset.empty_eq_zero,add_zero] at d
      change used _ + {b} = used U at d
      rw [q.2,← add_assoc] at d
      exact add_right_cancel d
theorem Feas.sub (h : r.Feas M) (sub : N ≤ M) : r.Feas N := by
  obtain ⟨_,q⟩ := h; exact q.incl sub
theorem Fit.add (h : r.Fit M Y) {i} (free : Y i = ∅) (ne : a ≠ ∅)
    (eligible : (∀ g ∈ r.O, r.p.u i {g} ≤ r.p.u i a) ∧ (¬ r.Core i → r.p.u i (r.X i) ≤ r.p.u i a)) :
    r.Fit (M + {a}) (Function.update Y i a) := by
  refine ⟨?_,?_⟩
  · intro j
    by_cases e : j = i
    · subst j; rw [Function.update_self]; exact Or.inr eligible
    · simpa [e] using h.1 j
  · have d := congrArg (Multiset.filter (· ≠ (∅ : Finset G))) (upd Y i a)
    rw [free,Multiset.filter_add,Multiset.filter_add] at d
    simp only [Multiset.filter_singleton,if_pos ne,ne_eq,not_true_eq_false,if_false,Multiset.empty_eq_zero,add_zero] at d
    change used _ = used Y + {a} at d
    rwa [h.2,add_assoc] at d
theorem Fit.restore (h : r.Fit M Y) :
    ∃ Z, r.Fit M Z ∧ ∀ i, Z i = ∅ → r.Core i := by
  obtain ⟨Z,f,maxz⟩ := best (r.Fit M) (fun Z =>
    (univ.filter fun i => Z i = r.X i).card) ⟨Y,h⟩
  refine ⟨Z,f,fun i fi bad => ?_⟩
  have mem : r.X i ∈ r.L := by simpa [Core] using bad
  have ne : r.X i ≠ ∅ := by have := r.single _ mem; intro e; simp [e] at this
  have m : r.X i ∈ used Z := by rw [f.2]; simp [mem]
  obtain ⟨j,ej⟩ := memS.mp (Multiset.mem_filter.mp m).1
  have ij : i ≠ j := by rintro rfl; exact ne (ej.symm.trans fi)
  have nj : Z j ≠ r.X j := by
    intro q
    have e := ej.symm.trans q
    obtain ⟨x,y,z,_,_,_,sub,d⟩ := r.initial
    have u : goods (stock r.X) ≤ univ.val := by
      rw [d,gadd,gadd,gadd,gone,gone,gone,← r.cover]
      simpa [add_assoc] using add_le_add_right sub (goods r.L)
    have two : ({i} : Multiset (Fin n)) + {j} ≤ univ.val := by
      rw [Multiset.le_iff_count]; intro k
      simp only [Multiset.count_add,Multiset.count_univ,Multiset.count_singleton]
      split_ifs <;> grind
    have l : Multiset.map r.X ({i} + ({j} : Multiset (Fin n))) ≤ stock r.X := Multiset.map_le_map two
    have k := (gmono l).trans u
    rw [Multiset.map_add,Multiset.map_singleton,Multiset.map_singleton,gadd,gone,gone,← e] at k
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr ne
    exact sep k ha ha
  let V := Function.update (Function.update Z j ∅) i (r.X i)
  have fit : r.Fit M V := by
    refine ⟨?_,?_⟩
    · intro k
      by_cases a : k = i
      · subst k; rw [show V i = r.X i by simp [V]]; exact .inr ⟨r.floor _,fun _ => le_rfl⟩
      by_cases b : k = j
      · subst k; simp [V,a]
      · simpa [V,a,b] using f.1 k
    · have d := upd (Function.update Z j ∅) i (r.X i)
      rw [Function.update_of_ne ij,fi,← ej,upd] at d
      rw [ej] at d
      unfold used; rw [show stock V = stock Z from add_right_cancel d]; exact f.2
  apply (maxz _ fit).not_gt
  apply card_lt_card
  constructor
  · intro k hk
    obtain ⟨_,hh⟩ := mem_filter.mp hk
    have b : k ≠ j := by rintro rfl; contradiction
    by_cases a : k = i <;> simp [V,a,b,hh]
  · intro d
    exact ne ((mem_filter.mp (d (show i ∈ univ.filter (fun k => V k = r.X k) by simp [V]))).2.symm.trans fi)
end Board
end EFX

-- EFX/Trade.lean
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}
theorem counts (h : r.Fit M Y) {a} (ne : a ≠ ∅) :
    (stock Y).count a = r.L.count a + M.count a := by
  have e := usedCount Y a
  rw [h.2,Multiset.count_add,if_pos ne] at e
  exact e.symm

theorem exchange (l : r.Fit M Y) (k : r.Fit N Z) (e : N.count a < M.count a) :
    r.Feas (N + {a}) ∨
    ∃ b P Q U V, M.count b < N.count b ∧ M = P + {a} ∧ N = Q + {b} ∧
     r.Fit (P + {b}) U ∧ r.Fit (Q + {a}) V ∧
     (N.card = 3 → ∀ i, Y i = ∅ → U i = ∅) ∧
     (r.val Y < r.val U ∨ r.val Z < r.val V) := by
  have ma := Multiset.count_pos.mp (Nat.zero_lt_of_lt e)
  have ne := l.no ma
  have pos : (stock Z).count a < (stock Y).count a := by
    rw [counts k ne,counts l ne]; omega
  obtain ⟨b,U,V,hb,u,v,s,t⟩ := switch r.p.u Y Z r.p.inj pos
  have uv : r.Ok U ∧ r.Ok V := by
    constructor <;> intro i <;> rcases s i with ⟨x,y⟩|⟨x,y,_⟩
    · rw [x]; exact l.1 i
    · rw [x]; exact k.1 i
    · rw [y]; exact k.1 i
    · rw [y]; exact l.1 i
  have eq := congrArg (Multiset.filter (· ≠ (∅ : Finset G))) v
  rw [Multiset.filter_add,Multiset.filter_add] at eq
  by_cases nb : b = ∅
  · left
    refine ⟨V,uv.2,?_⟩
    simp only [nb,Multiset.filter_singleton,if_pos ne,ne_eq,not_true_eq_false,if_false,Multiset.empty_eq_zero,add_zero] at eq
    change used V = used Z + {a} at eq
    rwa [k.2,add_assoc] at eq
  right
  rw [counts l nb,counts k nb] at hb
  have neg : M.count b < N.count b := by omega
  obtain ⟨P,hP⟩ := Multiset.exists_cons_of_mem ma
  obtain ⟨Q,hQ⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp (Nat.zero_lt_of_lt neg))
  rw [← Multiset.singleton_add,add_comm] at hP hQ
  have fu : r.Fit (P+{b}) U := by
    refine ⟨uv.1,?_⟩
    have z := congrArg (Multiset.filter (· ≠ (∅ : Finset G))) u
    simp only [Multiset.filter_add,Multiset.filter_singleton,if_pos ne,if_pos nb] at z
    change used U + {a} = used Y + {b} at z
    rw [l.2,hP,← add_assoc,add_right_comm,add_assoc r.L P] at z
    exact add_right_cancel z
  have fv : r.Fit (Q+{a}) V := by
    refine ⟨uv.2,?_⟩
    simp only [Multiset.filter_singleton,if_pos ne,if_pos nb] at eq
    change used V + {b} = used Z + {a} at eq
    rw [k.2,hQ,← add_assoc,add_right_comm,add_assoc r.L Q] at eq
    exact add_right_cancel eq
  refine ⟨b,P,Q,U,V,neg,hP,hQ,fu,fv,?_,t⟩
  intro full
  have sub : vacant U ⊆ vacant Y := by
    intro i hi
    have q := (mem_filter.mp hi).2
    rcases s i with ⟨x,_⟩|⟨x,_⟩
    · exact mem_filter.mpr ⟨mem_univ _,x.symm.trans q⟩
    · have m := k.size
      have p : i ∈ vacant Z := mem_filter.mpr ⟨mem_univ _,x.symm.trans q⟩
      have := card_pos.mpr (show (vacant Z).Nonempty from ⟨_,p⟩)
      omega
  have z := l.size
  have z' := fu.size
  rw [hP,Multiset.card_add,Multiset.card_singleton] at z
  rw [Multiset.card_add,Multiset.card_singleton] at z'
  have same := eq_of_subset_of_card_le sub (by omega)
  intro i hi
  exact (mem_filter.mp (show i ∈ vacant U by rw [same]; exact mem_filter.mpr ⟨mem_univ _,hi⟩)).2

theorem augment (l : r.Fit M Y) (ok : r.Ok Z)
    (more : (vacant Z).card < (vacant Y).card) :
    ∃ b U, (used Y).count b < (used Z).count b ∧ r.Fit (M+{b}) U ∧
      (∀ i, Y i = ∅ → (U i = ∅ ∨ Z i ≠ ∅)) ∧ vacant U ⊆ vacant Y := by
  rw [← num,← num] at more
  obtain ⟨b,U,V,neg,u,v,s,_⟩ := switch r.p.u Y Z r.p.inj more
  have ne : b ≠ ∅ := by rintro rfl; omega
  refine ⟨b,U,by simpa [ne] using (show (stock Y).count b < (stock Z).count b from neg),
    ⟨?_,?_⟩,?_,?_⟩
  · intro i
    rcases s i with ⟨x,_⟩|⟨x,_⟩
    · rw [x]; exact l.1 i
    · rw [x]; exact ok i
  · have d := congrArg (Multiset.filter (· ≠ (∅ : Finset G))) u
    simp only [Multiset.filter_add,Multiset.filter_singleton,if_pos ne,ne_eq,not_true_eq_false,if_false,Multiset.empty_eq_zero,add_zero] at d
    change used U = used Y + {b} at d
    rwa [l.2,add_assoc] at d
  · intro i h
    rcases s i with ⟨x,_⟩|⟨_,_,_,q⟩
    · exact .inl (x.trans h)
    · exact .inr q

  · intro i hi
    have e := (mem_filter.mp hi).2
    rcases s i with ⟨x,_⟩|⟨x,_,_,q⟩
    · exact mem_filter.mpr ⟨mem_univ _,x.symm.trans e⟩
    · exact (q (x.symm.trans e)).elim

theorem extend (l : r.Fit M Y) (k : r.Fit N Z) (less : M.card < N.card) :
    ∃ b U, M.count b < N.count b ∧ r.Fit (M+{b}) U := by
  obtain ⟨b,U,q,f,_⟩ := augment l k.1 (by have := k.size; have := l.size; omega)
  rw [l.2,k.2,Multiset.count_add,Multiset.count_add] at q
  exact ⟨b,U,by omega,f⟩

theorem avoid (l : r.Fit {a} Y) (k : r.Fit ({a}+{b}+{c}) Z) {i} (fr : Y i = ∅) :
    ∃ d U, (d = b ∨ d = c) ∧ r.Fit ({a}+{d}) U ∧ U i = ∅ := by
  let W := Function.update Z i ∅
  have ok : r.Ok W := by
    intro j; by_cases h : j = i
    · subst j; simp [W]
    · simpa [W,h] using k.1 j
  have mm : (vacant W).card < (vacant Y).card := by
    have le : vacant W ⊆ insert i (vacant Z) := by
      intro j hj
      by_cases h : j = i
      · simp [h]
      · simpa [vacant,W,h] using hj
    have := (card_le_card le).trans (card_insert_le ..)
    have z := k.size
    have y := l.size
    simp only [Multiset.card_add,Multiset.card_singleton] at z y
    omega
  obtain ⟨d,U,q,f,h,_⟩ := augment l ok mm
  refine ⟨d,U,?_,f,(h i fr).resolve_right (by simp [W])⟩
  have ne : d ≠ ∅ := f.no (by simp)
  have zz : (used W).count d ≤ (used Z).count d := by
    have e := congrArg (Multiset.count d) (upd Z i ∅)
    simp only [Multiset.count_add,Multiset.count_singleton,if_neg ne,add_zero] at e
    rw [usedCount,usedCount,if_pos ne,if_pos ne]
    unfold W; omega
  have qq := lt_of_lt_of_le q zz
  rw [l.2,k.2] at qq
  simp only [Multiset.count_add,Multiset.count_singleton] at qq
  split_ifs at qq <;> grind
end Board
end EFX

-- EFX/Pack.lean
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
def Away (a b c : Finset G) := r.Edge c ∧ Disjoint a c ∧ Disjoint b c
def Pack (a b c : Finset G) := r.Edge a ∧ r.Edge b ∧ Disjoint a b ∧ r.Away a b c ∧ r.Feas ({a}+{b}+{c})
def Mate (a b : Finset G) := ∃ c, r.Pack a b c
def Live (a) := ∃ b, r.Mate a b
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}

theorem Edge.ne (h : r.Edge a) : a ≠ ∅ := by intro l; have := h.1; simp [l] at this
theorem Edge.not (h : r.Edge a) (d : Disjoint a b) : a ≠ b := by
  intro e; subst b; exact h.ne (by simpa using d)
theorem Edge.out (h : r.Edge a) : a ∉ r.L := fun u => by have := r.single _ u; have := h.1; omega
theorem Away.flip (h : r.Away a b c) : r.Away b a c := ⟨h.1,h.2.2,h.2.1⟩
theorem Pack.flip (h : r.Pack a b c) : r.Pack b a c :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.1.flip,by rw [add_comm ({b} : Bags G)]; exact h.2.2.2.2⟩
theorem Pack.back (h : r.Pack a b c) : r.Pack a c b :=
  ⟨h.1,h.2.2.2.1.1,h.2.2.2.1.2.1,⟨h.2.1,h.2.2.1,h.2.2.2.1.2.2.symm⟩,
    by rw [add_right_comm]; exact h.2.2.2.2⟩
theorem Mate.flip (h : r.Mate a b) : r.Mate b a := by obtain ⟨t,h⟩ := h; exact ⟨t,h.flip⟩
theorem Mate.edge (h : r.Mate a b) : r.Edge a := h.choose_spec.1
theorem Mate.dis (h : r.Mate a b) : Disjoint a b := h.choose_spec.2.2.1
theorem Mate.ne (h : r.Mate a b) : a ≠ b := h.edge.not h.dis
theorem Mate.fit (h : r.Mate a b) : r.Feas ({a}+{b}) :=
  h.choose_spec.2.2.2.2.sub (Multiset.le_add_right ..)
theorem Mate.start (r : Board n G) : ∃ a b, r.Mate a b := by
  obtain ⟨a,b,c,sa,sb,sc,sub,eq⟩ := r.initial
  have ab := (Multiset.le_add_right _ _).trans sub
  have ca := (Multiset.le_add_right _ _).trans ab
  have cb := (Multiset.le_add_left _ _).trans ab
  have cc := (Multiset.le_add_left _ _).trans sub
  have ok : r.Ok r.X := fun i => .inr ⟨r.floor _,fun _ => le_rfl⟩
  have u := sub.trans (val_le_iff.mpr (subset_univ _))
  have t := ab.trans (val_le_iff.mpr (subset_univ _))
  have e : stock r.X = r.L + ({a}+{b}+{c}) := by rw [eq]; ac_rfl
  refine ⟨a,b,c,⟨sa,val_le_iff.mp ca⟩,⟨sb,val_le_iff.mp cb⟩,disjoint_left.mpr fun _ x y => sep t x y,
     ⟨⟨sc,val_le_iff.mp cc⟩,disjoint_left.mpr fun _ x y => sep u (Multiset.mem_add.mpr (.inl x)) y,
     disjoint_left.mpr fun _ x y => sep u (Multiset.mem_add.mpr (.inr x)) y⟩,r.X, Fit.ofFull ok e ?_⟩
  intro l hl
  simp only [Multiset.mem_add,Multiset.mem_singleton] at hl
  rcases hl with (rfl|rfl)|rfl <;> intro k <;> simp_all
theorem space (p : r.Mate a b) :
    ∃ T : Finset G, T.card = 3 ∧ a.val + b.val + T.val = r.O.val ∧
      ∀ d, r.Away a b d ↔ d.card = 2 ∧ d ⊆ T := by
  let T := r.O \ (a ∪ b)
  have u := union_subset p.edge.2 p.flip.edge.2
  have s : (a ∪ b).card = 4 := by rw [card_union_of_disjoint p.dis,p.edge.1,p.flip.edge.1]
  refine ⟨T,by rw [show T = _ from rfl,card_sdiff_of_subset u,r.seven,s],?_,?_⟩
  · rw [← plus p.dis,← plus (show Disjoint (a ∪ b) T from disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 x),
      union_sdiff_of_subset u]
  · intro d
    simp only [Away,Edge,subset_iff,disjoint_left,T,mem_sdiff,mem_union]
    grind

theorem Fit.safe1 (k : r.Fit M Y) (m : M.card = 3) (i) (x) (hx : x ∈ r.O) :
    r.p.u i {x} ≤ r.p.u i (Y i) := by
  have e : Y i ≠ ∅ := by
    intro bad
    have := k.size
    have := card_pos.mpr (show (vacant Y).Nonempty from ⟨i,by simp [vacant,bad]⟩)
    omega
  exact ((k.1 i).resolve_left e).1 _ hx

theorem Fit.free (k : r.Fit M Y) (m : M.card = 3) {x} (e : r.Edge x) : Safe r.p Y x := by
  intro i l h
  have := card_lt_card h
  rw [e.1] at this
  rcases eq_or_ne l ∅ with rfl|ne
  · exact r.p.empty ..
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
  obtain ⟨d,rfl⟩ := card_eq_one.mp (show l.card = 1 by omega)
  exact k.safe1 m i d ((singleton_subset_iff.mp h.1) |> e.2)

theorem Fit.raise (k : r.Fit M Y) (m : M.card = 3)
    (eq : stock Z = stock Y) (h : ∀ i, r.p.u i (Y i) ≤ r.p.u i (Z i)) : r.Fit M Z :=
  ⟨fun i => .inr ⟨fun g hg => (k.safe1 m i g hg).trans (h i),fun l => by
    rcases k.1 i with d|q
    · have := k.size
      have := card_pos.mpr (show (vacant Y).Nonempty from ⟨i,by simp [vacant,d]⟩)
      omega
    · exact (q.2 l).trans (h i)⟩,by unfold used; rw [eq]; exact k.2⟩

theorem Fit.okUp (k : r.Fit M Y) (h : ∀ i, r.p.u i (Y i) ≤ r.p.u i (Z i))
    (nz : ∀ i, Y i ≠ ∅) : r.Ok Z :=
  fun i => .inr ⟨fun x hx => (((k.1 i).resolve_left (nz i)).1 x hx).trans (h i),
    fun e => (((k.1 i).resolve_left (nz i)).2 e).trans (h i)⟩

end Board
end EFX

-- EFX/Duel.lean
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
def Test (a b : Finset G) (Y : Alloc n G) :=
  (∃ t, r.Away a b t ∧ r.Fit ({a}+{b}+{t}) Y) ∨
  (∃ d e, r.Away a b d ∧ r.Away a b e ∧ r.Fit ({a}+{d}+{e}) Y) ∨
  (∃ d e, r.Away a b d ∧ r.Away a b e ∧ r.Fit ({b}+{d}+{e}) Y)
def Beats (b a : Finset G) :=
  r.Mate a b ∧ ∃ d e Y, r.Away a b d ∧ r.Away a b e ∧ r.Fit ({b}+{d}+{e}) Y ∧
    ∀ U, r.Test a b U → r.val U ≤ r.val Y
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}

theorem Test.flip (t : r.Test a b Y) : r.Test b a Y := by
  rcases t with ⟨c,ac,k⟩|⟨d,e,u,v,k⟩|⟨d,e,u,v,k⟩
  · exact .inl ⟨c,ac.flip,by rw [add_comm ({b} : Bags G)]; exact k⟩
  · exact .inr (.inr ⟨d,e,u.flip,v.flip,k⟩)
  · exact .inr (.inl ⟨d,e,u.flip,v.flip,k⟩)
theorem three (a b c : Finset G) : (({a} : Bags G)+{b}+{c}).card = 3 := by simp

theorem blocked (m : r.Mate a b) (t : r.Away a b c) (k : r.Fit ({a}+{b}+{c}) Y)
    (mx : ∀ U, r.Test a b U → r.val U ≤ r.val Y) : False := by
  obtain ⟨T,len,eq,iff⟩ := space m
  have cs := ((iff c).mp t).2
  have z := k.full (three ..)
  rw [← add_assoc, ← add_assoc] at z
  have nz (i) : Y i ≠ ∅ := by
    intro q
    have := k.size
    rw [three] at this
    have := card_pos.mpr (show (vacant Y).Nonempty from ⟨i,by simp [vacant,q]⟩)
    omega
  have bounds (i) : (∀ g ∈ r.O, r.p.u i {g} ≤ r.p.u i (Y i)) ∧
      (r.X i ∈ r.L → r.p.u i (r.X i) ≤ r.p.u i (Y i)) := by
    have ok := (k.1 i).resolve_left (nz i)
    exact ⟨ok.1,fun h => ok.2 (fun no => no h)⟩
  have plusG : goods r.L + a.val + b.val + T.val = univ.val := by
    rw [add_assoc,add_assoc,← add_assoc a.val,eq,r.cover]
  obtain ⟨j,hj⟩ := memS.mp (show c ∈ stock Y by rw [z]; simp)
  have unsafeT : ¬ Safe r.p Y T := by
    intro good
    let Z := Function.update Y j T
    have up (i) : r.p.u i (Y i) ≤ r.p.u i (Z i) := by
      by_cases e : i = j
      · subst i; simpa [Z,hj] using r.p.mono j cs
      · simp [Z,e]
    have st : stock Z = r.L + {a} + {b} + {T} := by
      have q := upd Y j T
      rw [hj,z,add_right_comm _ ({c} : Bags G)] at q
      exact add_right_cancel q
    apply r.fail
    -- Case (i). Only the holder of the third pair changes her bundle.
    have nonempty (i) : Z i ≠ ∅ := by
      by_cases e : i = j
      · subst i; simpa [Z] using (nonempty_iff_ne_empty.mp (card_pos.mp (show 0 < T.card by omega)))
      · simpa [Z,e] using nz i
    refine ⟨Z,?_,fun i => ⟨fun g hg => ((bounds i).1 g hg).trans (up i),
        fun h => ((bounds i).2 h).trans (up i)⟩,nonempty,
        fun b hb => by rw [st]; simp [hb],
        .inl (by rw [st,gadd,gadd,gadd,gone,gone,gone]; exact plusG)⟩
    intro l hl
    rw [st] at hl
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hl
    rcases hl with ((hl|rfl)|rfl)|rfl
    · exact small _ _ (r.single _ hl).le
    · exact (k.free (three ..) m.edge).up up
    · exact (k.free (three ..) m.flip.edge).up up
    · exact good.up up
  unfold Safe at unsafeT
  push Not at unsafeT
  obtain ⟨i,d,hd,want⟩ := unsafeT
  have ds : d.card = 2 := by
    have := card_lt_card hd
    rw [len] at this
    by_contra l
    have ne : d ≠ ∅ := by intro q; rw [q] at want; exact want.not_ge (r.p.empty ..)
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show d.card = 1 by omega)
    have sub : T ⊆ r.O := val_le_iff.mp (by rw [← eq]; exact Multiset.le_add_left ..)
    exact want.not_ge (k.safe1 (three ..) i x (sub (singleton_subset_iff.mp hd.1)))
  have ad := (iff d).mpr ⟨ds,hd.1⟩
  obtain ⟨s,hs,way⟩ := source r.p.u Y (fun U e up => mx U (.inl ⟨c,t,k.raise (three ..) e up⟩)) i
  have ys := has Y s
  rw [z] at ys
  simp only [Multiset.mem_add,Multiset.mem_singleton] at ys
  by_cases out : Y s ∈ r.L
  · obtain ⟨g,hg⟩ := card_eq_one.mp (show (T \ c).card = 1 by
      rw [card_sdiff_of_subset cs,len,t.1.1])
    have rem : c.val + {g} = T.val := by
      have pr := plus (show Disjoint c (T \ c) from disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx)
      rw [union_sdiff_of_subset cs,hg] at pr
      exact pr.symm
    have ge : goods (stock Y) + {g} = univ.val := by
      rw [z,gadd,gadd,gadd,gone,gone,gone,add_assoc,rem]; exact plusG
    have go : g ∈ r.O := by
      have l : T.val ≤ r.O.val := by rw [← eq]; exact Multiset.le_add_left ..
      apply subm l; rw [← rem]; simp
    -- Case (ii). Keep the unenvied singleton intact until the final insertion.
    apply r.fail
    refine ⟨Y,?_,bounds,nz,fun b hb => by rw [z]; simp [hb],
      .inr ⟨g,s,go,ge,out,r.single _ out,fun i => le_of_not_gt (hs i),
        a,b,c,m.edge.1,m.flip.edge.1,t.1.1,by rw [add_assoc,rem,eq],z⟩⟩
    intro l hl
    rw [z] at hl
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hl
    rcases hl with ((hl|rfl)|rfl)|rfl
    · exact small _ _ (r.single _ hl).le
    · exact k.free (three ..) m.edge
    · exact k.free (three ..) m.flip.edge
    · exact k.free (three ..) t.1
  obtain ⟨U,u,up,win⟩ := move r.p.u Y way want
  apply (ahead r.p.u Y win fun j _ => up j).not_ge
  apply mx
  rw [z] at u
  have hu := k.okUp up nz
  have aux (x y z : Finset G) (hx : r.Edge x) (hy : r.Edge y) (hz : r.Edge z)
      (q : stock U = r.L + ({x}+{y}+{z})) : r.Fit ({x}+{y}+{z}) U := by
    apply Fit.ofFull hu q
    intro l hl
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hl
    rcases hl with (rfl|rfl)|rfl
    · exact hx.ne
    · exact hy.ne
    · exact hz.ne
  rcases ys with ((h|h)|h)|h
  · contradiction
  · rw [h] at u
    exact .inr (.inr ⟨c,d,t,ad,aux _ _ _ m.flip.edge t.1 ad.1
      (add_right_cancel (u.trans (by ac_rfl)))⟩)
  · rw [h] at u
    exact .inr (.inl ⟨c,d,t,ad,aux _ _ _ m.edge t.1 ad.1
      (add_right_cancel (u.trans (by ac_rfl)))⟩)
  · rw [h] at u
    exact .inl ⟨d,ad,aux _ _ _ m.edge m.flip.edge ad.1
      (add_right_cancel (u.trans (by ac_rfl)))⟩

theorem Mate.compare (m : r.Mate a b) : r.Beats a b ∨ r.Beats b a := by
  obtain ⟨c,hc⟩ := m
  obtain ⟨Z,f⟩ := hc.2.2.2.2
  obtain ⟨Y,q,mx⟩ := best (r.Test a b) r.val ⟨Z,.inl ⟨c,hc.2.2.2.1,f⟩⟩
  rcases q with ⟨t,u,k⟩|⟨d,e,u,v,k⟩|⟨d,e,u,v,k⟩
  · exact (blocked ⟨c,hc⟩ u k mx).elim
  · exact .inl ⟨⟨c,hc.flip⟩,d,e,Y,u.flip,v.flip,k,fun U t => mx U t.flip⟩
  · exact .inr ⟨⟨c,hc⟩,d,e,Y,u,v,k,mx⟩
end Board
end EFX

-- EFX/Win.lean
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
def Loser (a) := ∃ b, r.Beats b a
def Top (a) := r.Live a ∧ ¬ r.Loser a
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}
theorem Top.win (u : r.Top b) (m : r.Mate a b) : r.Beats b a :=
  m.compare.resolve_left fun q => u.2 ⟨a,q⟩

theorem tooMany (h : r.Feas (M+{a})) (q : M.card = 3) : False := by
  obtain ⟨_,f⟩ := h
  have := f.bound; simp [q] at this

theorem Beats.swap (h : r.Beats b a) (k : r.Fit (M+{a}) Y) :
    ∃ d Z, (d = b ∧ b ∉ M ∨ r.Away a b d) ∧ r.Fit (M+{d}) Z ∧
      (∀ i, Y i = ∅ → Z i = ∅) ∧ r.val Y < r.val Z := by
  obtain ⟨m,d,e,X,u,v,f,mx⟩ := h
  have less : (({b} : Bags G)+{d}+{e}).count a < (M+{a}).count a := by
    simp [Multiset.count_singleton,m.ne,m.edge.not u.2.1,m.edge.not v.2.1]
  rcases exchange k f less with aug|⟨z,P,Q,U,V,neg,hP,hQ,l,t,preserve,better⟩
  · exact (tooMany aug (three ..)).elim
  have y : z ∈ ({b} : Bags G)+{d}+{e} := Multiset.count_pos.mp (Nat.zero_lt_of_lt neg)
  simp only [Multiset.mem_add,Multiset.mem_singleton] at y
  have test : r.Test a b V := by
    rcases y with (rfl|rfl)|rfl
    · have qq : Q = {d}+{e} := add_right_cancel (hQ.symm.trans (by ac_rfl))
      rw [qq,add_comm] at t
      exact .inr (.inl ⟨d,e,u,v,by rw [add_assoc]; exact t⟩)
    · have qq : Q = {b}+{e} := add_right_cancel (hQ.symm.trans (by ac_rfl))
      rw [qq,add_comm] at t
      exact .inl ⟨e,v,by rw [add_assoc]; exact t⟩
    · rw [← add_right_cancel hQ,add_comm] at t
      exact .inl ⟨d,u,by rw [add_assoc]; exact t⟩
  have pp := add_right_cancel hP
  subst P
  have keep := preserve (three ..)
  refine ⟨z,U,?_,l,keep,better.resolve_right (mx V test).not_gt⟩
  rcases y with (rfl|rfl)|rfl
  · left; refine ⟨rfl,fun hz => ?_⟩
    have pos := Multiset.count_pos.mpr hz
    simp only [Multiset.count_add,Multiset.count_singleton,if_neg (m.flip.edge.not u.2.2),if_neg (m.flip.edge.not v.2.2),if_neg m.ne.symm,if_true,if_pos rfl] at neg
    omega
  · exact Or.inr u
  · exact Or.inr v
end Board
end EFX

-- EFX/Favorite.lean
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
theorem existsFav (i : Fin n) : ∃ g ∈ r.O, ∀ d ∈ r.O, r.p.u i {d} ≤ r.p.u i {g} :=
  r.O.exists_max_image (fun g => r.p.u i {g}) (card_pos.mp (by rw [r.seven]; decide))
noncomputable def fav (i) := (r.existsFav i).choose
theorem favMem (i) : r.fav i ∈ r.O := (r.existsFav i).choose_spec.1
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}

theorem Fit.take (k : r.Fit M Y) {i} (hi : r.Core i) (fr : Y i = ∅)
    (ea : r.Edge a) (q : r.fav i ∈ a) : r.Fit (M+{a}) (Function.update Y i a) :=
  k.add fr ea.ne ⟨fun g hg => ((r.existsFav i).choose_spec.2 g hg).trans
    (r.p.mono _ (singleton_subset_iff.mpr q)),fun h => False.elim (h hi)⟩
theorem Feas.free (k : r.Feas M) (m : M.card < 3) :
    ∃ Y i, r.Fit M Y ∧ r.Core i ∧ Y i = ∅ ∧ ∀ j, Y j = ∅ → r.Core j := by
  obtain ⟨Y,f⟩ := k
  obtain ⟨Z,h,z⟩ := f.restore
  obtain ⟨i,q⟩ := card_pos.mp (show 0 < (vacant Z).card by have := h.size; omega)
  have e := (mem_filter.mp q).2
  exact ⟨Z,i,h,z _ e,e,z⟩
theorem through (ea : r.Edge a) (eb : r.Edge b) (d : Disjoint a b)
    {x} (hx : x ∈ r.O) (xa : x ∉ a) (xb : x ∉ b) :
    ∃ c, r.Away a b c ∧ x ∈ c := by
  have len : (insert x (a ∪ b)).card = 5 := by
    rw [card_insert_of_notMem (by simp [xa,xb]),card_union_of_disjoint d,ea.1,eb.1]
  obtain ⟨y,hy,n⟩ : ∃ y ∈ r.O, y ∉ insert x (a ∪ b) := by
    by_contra! q; have := card_le_card q; rw [r.seven,len] at this; omega
  simp only [mem_insert,mem_union,not_or] at n
  refine ⟨{x,y},⟨⟨by simp [Ne.symm n.1],by intro v hv; simp at hv; rcases hv with rfl|rfl <;> assumption⟩,?_,?_⟩,by simp⟩ <;>
    simp [disjoint_left] <;> grind

theorem Top.freeFav (u : r.Top a) (f : r.Fit {a} Y) {i} (hi : r.Core i) (fr : Y i = ∅) :
    r.fav i ∈ a := by
  by_contra miss
  let P (U : Alloc n G) := U i = ∅ ∧ ∃ b, r.Mate a b ∧ r.Fit ({a}+{b}) U
  have ex : ∃ U, P U := by
    obtain ⟨b,c,m⟩ := u.1
    obtain ⟨V,k⟩ := m.2.2.2.2
    obtain ⟨d,U,h,l,q⟩ := avoid f k fr
    refine ⟨U,q,d,?_,l⟩
    rcases h with rfl|rfl
    · exact ⟨_,m⟩
    · exact ⟨_,m.back⟩
  obtain ⟨U,⟨q,b,m,k⟩,mx⟩ := best P r.val ex
  obtain ⟨d,V,s,l,keep,better⟩ := (u.win m.flip).swap k
  have ad := (s.resolve_left (fun h => h.2 (by simp [h.1]))).flip
  apply better.not_ge
  refine mx V ⟨keep i q,d,?_,l⟩
  by_cases hd : r.fav i ∈ d
  · have pk : r.Pack a b d := ⟨m.edge,m.flip.edge,m.dis,ad,_,k.take hi q ad.1 hd⟩
    exact ⟨b,pk.back⟩
  obtain ⟨c,ac,hc⟩ := through m.edge ad.1 ad.2.1 (r.favMem i) miss hd
  exact ⟨c,m.edge,ad.1,ad.2.1,ac,_,l.take hi (keep i q) ac.1 hc⟩

theorem blank (r : Board n G) : ∃ Y, r.Fit 0 Y ∧ ∀ i, r.Core i → Y i = ∅ := by
  let f (a : Finset G) := if a ∈ r.L then a else ∅
  let Y i := f (r.X i)
  refine ⟨Y,⟨?_,?_⟩,fun i hi => if_neg hi⟩
  · intro i
    by_cases h : r.X i ∈ r.L
    · rw [show Y i = r.X i from if_pos h]; exact Or.inr ⟨r.floor _,fun _ => le_rfl⟩
    · exact Or.inl (if_neg h)
  · obtain ⟨x,y,z,sx,sy,sz,_,e⟩ := r.initial
    have k : stock Y = Multiset.map f (stock r.X) := by rw [stock,stock,Multiset.map_map]; rfl
    have l : Multiset.map f r.L = r.L := by
      exact (Multiset.map_congr rfl (show ∀ a ∈ r.L, f a = id a from fun _ h => if_pos h)).trans
        (Multiset.map_id _)
    have q (a : Finset G) (s : a.card = 2) : f a = ∅ :=
      if_neg fun h => by have := r.single _ h; omega
    have m : r.L.filter (· ≠ (∅ : Finset G)) = r.L :=
      Multiset.filter_eq_self.mpr fun a ha e => by have := r.single _ ha; simp [e] at this
    rw [used,k,e]
    simp only [Multiset.map_add,Multiset.map_singleton,l,q x sx,q y sy,q z sz,
      Multiset.filter_add,m,Multiset.filter_singleton]
    simp

theorem Top.fav (u : r.Top a) {i} (hi : r.Core i) : r.fav i ∈ a := by
  obtain ⟨b,m⟩ := u.1
  obtain ⟨Y,j,h,hj,fr,all⟩ := (m.fit.sub (Multiset.le_add_right ..)).free (by simp)
  obtain ⟨k,hk,ne⟩ : ∃ k ∈ vacant Y, k ≠ i := by
    by_contra! bad
    have s : vacant Y ⊆ {i} := fun _ l => mem_singleton.mpr (bad _ l)
    have := card_le_card s
    have t := h.size
    simp at this t
    omega
  have fk := (mem_filter.mp hk).2
  have fav := u.freeFav h (all _ fk) fk
  obtain ⟨Z,z,free⟩ := blank r
  have t := z.take (all _ fk) (free _ (all _ fk)) m.edge fav
  rw [zero_add] at t
  exact u.freeFav t hi (by rw [Function.update_of_ne ne.symm]; exact free _ hi)
theorem Top.edge (u : r.Top a) : r.Edge a := u.1.choose_spec.edge
theorem Top.insert (u : r.Top a) (k : r.Feas M) (q : M.card < 3) : r.Feas (M+{a}) := by
  obtain ⟨Y,i,h,c,f,_⟩ := k.free q
  exact ⟨_,h.take c f u.edge (u.fav c)⟩
end Board
end EFX

-- EFX/Color.lean
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
def Pair (a b : Finset G) := r.Feas ({a}+{b})
def Single (a : Finset G) := r.Feas {a}
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}

theorem Pair.rev (h : r.Pair a b) : r.Pair b a := by unfold Pair; rw [add_comm]; exact h
theorem Pair.one (h : r.Pair a b) : r.Single a := h.sub (Multiset.le_add_right ..)
theorem extra {A B : Bags G} (k : A.count a < B.count a) : a ∈ B :=
  Multiset.count_pos.mp (Nat.zero_lt_of_lt k)
theorem carry {P : Bags G} (e : M + {a} = P + {c}) (ne : a ≠ c) : a ∈ P := by
  have h : a ∈ P + {c} := by rw [← e]; simp
  simpa [ne] using h
theorem incompatible (h : ¬r.Pair a b) (k : r.Fit (M+{a}) Y) : b ∉ M := by
  intro e
  exact h (by unfold Pair; rw [add_comm]; exact k.incl (add_le_add_left (Multiset.singleton_le.mpr e) _))
theorem forced (ne : a ≠ b) (h : ¬r.Pair a b) (k : r.Fit (M+{a}) Y)
    (l : r.Fit (N+{b}) Z) :
    ∃ U V, r.Fit (M+{b}) U ∧ r.Fit (N+{a}) V ∧
      (r.val Y < r.val U ∨ r.val Z < r.val V) := by
  have e : (N+{b}).count a < (M+{a}).count a := by
    have z := incompatible (a := b) (b := a) (fun q => h q.rev) l
    simp [Multiset.count_singleton,ne,Multiset.count_eq_zero_of_notMem z]
  rcases exchange k l e with q|⟨c,P,Q,U,V,_,p,q,u,v,_,t⟩
  · exact (h (by unfold Pair; rw [add_comm]; exact q.sub (add_le_add_left (Multiset.le_add_left ..) _))).elim
  have ec : b = c := by
    by_contra no; exact incompatible h v (carry q no)
  subst c
  have pp := add_right_cancel p
  have qq := add_right_cancel q
  subst P; subst Q
  exact ⟨_,_,u,v,t⟩
theorem replaceOne (ne : a ≠ b) (h : ¬r.Pair a b) (single : r.Single b)
    (l : r.Feas (M+{a})) : r.Feas (M+{b}) := by
  obtain ⟨X,f⟩ := l
  obtain ⟨Y,g⟩ := single
  obtain ⟨U,_,u,_⟩ := forced ne h f (M := M) (N := 0) (Z := Y) (by simpa using g)
  exact ⟨_,u⟩
theorem substPair (ne : a ≠ b) (h : ¬r.Pair a b) (single : r.Single b)
    (q : r.Pair a c) : r.Pair b c :=
  Pair.rev (replaceOne ne h single q.rev)
theorem noRepeat (ne : a ≠ b) (h : ¬r.Pair a b) (single : r.Single b) : ¬r.Pair a a :=
  fun q => h (substPair ne h single q).rev
theorem Mate.rest (m : r.Mate a b) : ∃ d e, r.Away a b d ∧ r.Away a b e ∧ r.Pair d e := by
  rcases m.compare with ⟨_,d,e,Y,u,v,k,_⟩|⟨_,d,e,Y,u,v,k,_⟩
  · rw [add_assoc] at k
    exact ⟨_,_,u.flip,v.flip,k.incl (Multiset.le_add_left ..)⟩
  · rw [add_assoc] at k
    exact ⟨_,_,u,v,k.incl (Multiset.le_add_left ..)⟩

end Board
end EFX

-- EFX/Intersection.lean
open Finset

namespace EFX

def EdgeIn {V : Type} (O x : Finset V) : Prop := x.card = 2 ∧ x ⊆ O

/-- Fix an edge u. Read P d as the feasibility of (u,d) and Q d e as that of
(u,d,e). No agents, utilities, or ordering are involved. On any set of at
least six vertices, a nonrepeatable u in no disjoint triple has intersecting
disjoint companions. Only augmentation by a repeated entry is needed. -/
theorem companionsMeet {V : Type} [DecidableEq V] {O u d e : Finset V}
    (size : 6 ≤ O.card) (U : EdgeIn O u) (D : EdgeIn O d) (E : EdgeIn O e)
    (P : Finset V → Prop) (Q : Finset V → Finset V → Prop)
    (once : ¬P u) (drop : Q d u → P u)
    (dead : ∀ f, EdgeIn O f → Disjoint u f → Disjoint d f → ¬Q d f)
    (ext : P d → ∃ h ∈ O, ∀ f : Finset V, EdgeIn O f → h ∈ f → Q d f)
    (aug : P e → Q d d → Q d e)
    (ud : Disjoint u d) (ue : Disjoint u e)
    (pd : P d) (pe : P e) : ¬Disjoint d e := by
  obtain ⟨h,ho,star⟩ := ext pd
  have hu : h ∉ u := fun x => once (drop (star u U x))
  have hd : h ∈ d := by
    by_contra miss
    have len : (insert h (u ∪ d)).card = 5 := by
      rw [card_insert_of_notMem (by simp [hu,miss]),card_union_of_disjoint ud,U.1,D.1]
    obtain ⟨k,ko,out⟩ : ∃ k ∈ O, k ∉ insert h (u ∪ d) := by
      by_contra! sub
      have := card_le_card sub
      omega
    simp only [mem_insert,mem_union,not_or] at out
    have sz : ({h,k} : Finset V).card = 2 := by simp [Ne.symm out.1]
    have sub : ({h,k} : Finset V) ⊆ O := by intro z hz; simp at hz; rcases hz with rfl|rfl <;> assumption
    exact dead _ ⟨sz,sub⟩ (by simp [disjoint_left]; grind) (by simp [disjoint_left]; grind)
      (star _ ⟨sz,sub⟩ (by simp))
  -- The entire star is available, including d itself.
  exact fun de => dead e E ue de (aug pe (star d D hd))

end EFX

-- EFX/Live.lean
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX.Board
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {r : Board n G} {a b c d e t : Finset G}

-- Every feasible two-entry list admits an entire star of third entries.
theorem Pair.starExtension (p : r.Pair a b) :
    ∃ h ∈ r.O, ∀ e, r.Edge e → h ∈ e → r.Feas ({a}+{b}+{e}) := by
  obtain ⟨Y,i,k,hi,fr,_⟩ := Feas.free p (by simp)
  exact ⟨_,r.favMem i,fun _ he h => ⟨_,k.take hi fr he h⟩⟩

-- A singleton can take one of the entries of any feasible pair.
theorem Single.addEither (s : r.Single a) (p : r.Pair b c) : r.Pair a b ∨ r.Pair a c := by
  obtain ⟨Y,k⟩ := s
  obtain ⟨Z,l⟩ := p
  obtain ⟨v,U,hv,w⟩ := extend k l (by simp)
  rcases Multiset.mem_add.mp (extra hv) with hv|hv
  · obtain rfl := Multiset.mem_singleton.mp hv
    exact .inl ⟨U,w⟩
  · obtain rfl := Multiset.mem_singleton.mp hv
    exact .inr ⟨U,w⟩

-- Cancel a common entry. At least one of the two remaining copies augments the pair.
theorem Pair.addEither (p : r.Pair a b) (q : r.Feas ({a}+{c}+{d})) :
    r.Feas ({a}+{b}+{c}) ∨ r.Feas ({a}+{b}+{d}) := by
  obtain ⟨Y,k⟩ := p
  obtain ⟨Z,l⟩ := q
  obtain ⟨e,U,more,w⟩ := extend k l (by simp)
  have h : e = c ∨ e = d := by
    by_contra! bad
    simp only [Multiset.count_add,Multiset.count_singleton,if_neg bad.1,if_neg bad.2] at more
    omega
  rcases h with rfl | rfl
  · exact .inl ⟨U,w⟩
  · exact .inr ⟨U,w⟩

-- If c were dead, at least one old entry would be incompatible with it.
theorem blockedSide (m : r.Mate a b) (q : r.Away a b c) (no : ¬r.Live c)
    {h : G} (ho : h ∈ r.O) (ha : h ∉ a)
    (star : ∀ e, r.Edge e → h ∈ e → r.Feas ({a}+{b}+{e})) : ¬r.Pair a c := by
  intro ac
  have hc : h ∉ c := fun h => no ⟨a,b,(show r.Pack a b c from
    ⟨m.edge,m.flip.edge,m.dis,q,star c q.1 h⟩).back.flip⟩
  obtain ⟨e,w,he⟩ := through m.edge q.1 q.2.1 ho ha hc
  rcases ac.addEither (star e w.1 he) with ab|ae
  · exact no ⟨a,b,(show r.Pack a c b from
      ⟨m.edge,q.1,q.2.1,⟨m.flip.edge,m.dis,q.2.2.symm⟩,ab⟩).flip⟩
  · exact no ⟨a,e,(show r.Pack a c e from ⟨m.edge,q.1,q.2.1,w,ae⟩).flip⟩

-- An intersecting family containing an entire star is that star.
theorem starHits (ec : r.Edge c) (no : ¬r.Live c) (once : ¬r.Pair c c)
    {h : G} (ho : h ∈ r.O) (hc : h ∉ c)
    (star : ∀ e, r.Edge e → h ∈ e → r.Pair c e)
    (ed : r.Edge d) (cd : Disjoint c d) (p : r.Pair c d) : h ∈ d := by
  by_contra hd
  obtain ⟨e,w,he⟩ := through ec ed cd ho hc hd
  apply companionsMeet (O := r.O) (u := c) (d := d) (e := e) (by rw [r.seven]; decide)
    ec ed w.1 (r.Pair c) (fun x y => r.Feas ({c}+{x}+{y})) once
    _ _ _ _ cd w.2.1 p (star e w.1 he) w.2.2
  · exact fun f => f.sub (by rw [add_right_comm]; exact Multiset.le_add_right ..)
  · exact fun f ef cf df fit => no ⟨d,f,ec,ed,cd,⟨ef,cf,df⟩,fit⟩
  · exact fun fit => fit.starExtension
  · intro ce twice
    rw [add_right_comm]
    exact (ce.addEither twice).elim id id

theorem impossibleSide (pack : r.Pack a b t) (q : r.Away a b c) (single : r.Single c)
    (no : ¬r.Live c) (inc : ¬r.Pair a c) : False := by
  have m : r.Mate a b := ⟨t,pack⟩
  have mt : r.Mate a t := ⟨b,pack.back⟩
  have transfer : ∀ {e}, r.Pair a e → r.Pair c e :=
    fun z => (single.addEither z).resolve_left (fun h => inc h.rev)
  have once : ¬r.Pair c c := fun p => inc (((Pair.one m.fit).addEither p).elim id id)
  obtain ⟨h,ho,star⟩ := Pair.starExtension mt.fit
  have take : ∀ e, r.Edge e → h ∈ e → r.Pair a e := by
    intro e he v
    exact (star e he v).sub (by rw [add_right_comm]; exact Multiset.le_add_right ..)
  have hc : h ∉ c := fun w => inc (take c q.1 w)
  have hits {d} (ed : r.Edge d) (cd : Disjoint c d) (p : r.Pair c d) :=
    starHits q.1 no once ho hc (fun e he v => transfer (take e he v)) ed cd p
  have hb := hits m.flip.edge q.2.2.symm (transfer m.fit)
  -- The three residual vertices are t and the spare g.
  obtain ⟨T,len,total,iff⟩ := space m
  have ct := ((iff c).mp q).2
  have tt := ((iff t).mp pack.2.2.2.1).2
  obtain ⟨g,gg⟩ := card_eq_one.mp (show (T \ t).card = 1 by
    rw [card_sdiff_of_subset tt,len,mt.flip.edge.1])
  have ⟨inT,gt⟩ := mem_sdiff.mp (show g ∈ T \ t by rw [gg]; simp)
  have incl := le_of_eq total |>.trans (val_le_iff.mpr (subset_univ _))
  have go : g ∈ r.O := by
    change g ∈ r.O.val
    rw [← total]
    exact Multiset.mem_add.mpr (.inr inT)
  have ga : g ∉ a := fun h => sep incl (Multiset.mem_add.mpr (.inl h)) inT
  have gb : g ∉ b := fun h => sep incl (Multiset.mem_add.mpr (.inr h)) inT
  have ht := disjoint_left.mp pack.2.2.2.1.2.2 hb
  have ha := disjoint_left.mp m.dis.symm hb
  let u := ({h,g} : Finset G)
  have eu : r.Edge u := ⟨by simp [u,show h ≠ g from fun eq => gb (eq ▸ hb)],by
    intro z hz; simp [u] at hz; rcases hz with rfl|rfl; exact ho; exact go⟩
  have pk : r.Pack a t u := ⟨mt.edge,mt.flip.edge,mt.dis,
    ⟨eu,by simp [disjoint_left,u]; grind,by simp [disjoint_left,u]; grind⟩,star u eu (by simp [u])⟩
  obtain ⟨d,e,dx,ex,de⟩ := Mate.rest (show r.Mate t u from ⟨a,pk.flip.back⟩)
  -- Augment the single c by one of the residual pair. Either one misses h.
  have blocked (v) (w : r.Away t u v) : ¬r.Pair c v := by
    intro p
    have cv : Disjoint c v := by
      apply disjoint_left.mpr
      intro z zc zv
      have zz := mem_sdiff.mpr ⟨ct zc,disjoint_left.mp w.2.1.symm zv⟩
      rw [gg] at zz
      exact disjoint_left.mp w.2.2 (by simp [u,mem_singleton.mp zz]) zv
    exact disjoint_left.mp w.2.2 (by simp [u]) (hits w.1 cv p)
  exact (single.addEither de).elim (blocked _ dx) (blocked _ ex)

theorem Mate.live (m : r.Mate a b) (q : r.Away a b c) (single : r.Single c) : r.Live c := by
  by_contra no
  obtain ⟨h,ho,star⟩ := Pair.starExtension m.fit
  by_cases ha : h ∈ a
  · exact impossibleSide m.flip.choose_spec q.flip single no
      (blockedSide m.flip q.flip no ho (disjoint_left.mp m.dis ha)
        (by rw [add_comm ({b} : Bags G)]; exact star))
  · exact impossibleSide m.choose_spec q single no (blockedSide m q no ho ha star)

end EFX.Board

-- EFX/Choose.lean
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
structure Opt (F : Bags G) (P : Finset G → Prop) (M : Bags G) (Y : Alloc n G) : Prop where
  fit : r.Fit (M+F) Y
  good : ∀ x ∈ M, P x
  length : ∀ N : Bags G, (∀ x ∈ N, P x) → r.Feas (N+F) → N.card ≤ M.card
  rank : ∀ N : Bags G, (∀ x ∈ N, P x) → ∀ Z, r.Fit (N+F) Z → M.card = N.card → r.val Z ≤ r.val Y
theorem optimize (F : Bags G) (P : Finset G → Prop) (ex : r.Feas F) :
    ∃ M Y, r.Opt F P M Y := by
  let Q (Z : Alloc n G) := ∃ N, (∀ x ∈ N, P x) ∧ r.Fit (N+F) Z
  let W (Z : Alloc n G) := toLex ((used Z).card,r.val Z)
  obtain ⟨Z,h⟩ := ex
  obtain ⟨Y,⟨M,g,f⟩,mx⟩ := best Q W ⟨Z,0,by simp,by simpa using h⟩
  refine ⟨M,Y,f,g,?_,?_⟩
  · rintro N gn ⟨U,u⟩
    apply le_of_not_gt; intro lt
    exact (mx U ⟨N,gn,u⟩).not_gt (Prod.Lex.left _ _ (show (used Y).card < (used U).card by
      rw [f.2,u.2]; simp only [Multiset.card_add]; omega))
  · intro N gn U u len
    apply le_of_not_gt; intro lt
    apply (mx U ⟨N,gn,u⟩).not_gt
    unfold W
    have eq : (used Y).card = (used U).card := by rw [f.2,u.2]; simp [len]
    rw [eq]; exact Prod.Lex.right _ lt
abbrev Best := r.Opt 0 r.Loser
def Mark (s a) := r.Top s ∧ r.Mate s a
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}
variable {P : Finset G → Prop} {F : Bags G}
theorem Opt.block (o : r.Opt F P M Y) {K} (e : M = K+{a})
    (h : r.Fit (K+{b}+F) Z) (win : r.val Y < r.val Z) : ¬P b := by
  intro p
  apply win.not_ge
  apply o.rank _ _ _ h (by rw [e]; simp)
  intro x hx
  rcases Multiset.mem_add.mp hx with q|q
  · exact o.good x (by rw [e]; simp [q])
  · rwa [Multiset.mem_singleton.mp q]

theorem peel {A : Bags G} {x} (h : x ∈ A) : ∃ P : Bags G, A = P + {x} := by
  obtain ⟨P,e⟩ := Multiset.exists_cons_of_mem h
  exact ⟨P,by rw [e,add_comm,Multiset.singleton_add]⟩
theorem Opt.base (o : r.Best M Y) : r.Fit M Y := by simpa using o.fit
theorem loserEdge (l : r.Loser a) : r.Edge a := l.choose_spec.1.edge

theorem Opt.mark (o : r.Best M Y) (m : a ∈ M) (w : r.Beats b a) :
    ∃ d, r.Mark d a ∧ (d = b ∨ r.Mark d b) := by
  obtain ⟨K,e⟩ := peel m
  have l := o.base
  rw [e] at l
  obtain ⟨d,U,u,f,_,win⟩ := w.swap l
  have no := o.block e (by simpa using f : r.Fit (K+{d}+0) U) win
  rcases u with ⟨rfl,_⟩|ad
  · exact ⟨_,⟨⟨⟨_,w.1.flip⟩,no⟩,w.1.flip⟩,.inl rfl⟩
  have top : r.Top d := ⟨w.1.live ad (f.incl (Multiset.le_add_left ..)),no⟩
  have pk : r.Pack a b d :=
    ⟨w.1.edge,w.1.flip.edge,w.1.dis,ad,top.insert w.1.fit (by simp)⟩
  exact ⟨_,⟨top,_,pk.back.flip⟩,.inr ⟨top,_,pk.flip.back.flip⟩⟩
theorem Opt.marked (o : r.Best M Y) (m : a ∈ M) : ∃ d, r.Mark d a := by
  obtain ⟨b,w⟩ := o.good a m
  obtain ⟨d,u,_⟩ := o.mark m w
  exact ⟨d,u⟩
theorem Opt.displace (o : r.Best M Y) (m : a ∈ M) (s : r.Mark b a) :
    ∃ N, M = N + {a} ∧ N.card = 2 ∧ ∀ c ∈ N, ¬ r.Mark b c := by
  obtain ⟨N,Z,l⟩ := r.optimize {b} r.Loser (Pair.one s.2.fit)
  have nm : N ≤ M := by
    rw [Multiset.le_iff_count]
    intro x
    by_contra! more
    have nx := extra more
    have xx : x ≠ b := by rintro rfl; exact s.1.2 (l.good _ nx)
    have diff : M.count x < (N+{b}).count x := by rw [Multiset.count_add]; omega
    rcases exchange l.fit o.base diff with aug|⟨z,A,B,U,V,neg,pa,pb,u,v,_,win⟩
    · have bound := o.length (M+{x}) (by
        intro j hj
        rcases Multiset.mem_add.mp hj with h|h
        · exact o.good _ h
        · rw [Multiset.mem_singleton.mp h]; exact l.good _ nx) (by simpa using aug)
      simp at bound
    have zM := extra neg
    rcases win with w|w
    · obtain ⟨K,ek⟩ := peel nx
      have eq : A = K+{b} := add_right_cancel (pa.symm.trans (by rw [ek,add_right_comm]))
      rw [eq,add_right_comm] at u
      exact l.block ek u w (o.good z zM)
    · exact o.block pb (by simpa using v : r.Fit (B+{x}+0) V) w (l.good _ nx)
  have gone : ∀ c ∈ N, ¬r.Mark b c := by
    intro c mc t
    obtain ⟨A,e⟩ := peel mc
    have f := l.fit
    rw [e,add_right_comm] at f
    obtain ⟨d,U,q,dU,_,w⟩ := (s.1.win t.2.flip).swap f
    have ad := q.resolve_left fun v => v.2 (by simp [v.1])
    rw [add_right_comm] at dU
    have live := t.2.flip.live ad (dU.incl ((Multiset.le_add_left _ _).trans (Multiset.le_add_right ..)))
    have top : r.Top d := ⟨live,l.block e dU w⟩
    obtain ⟨X,i,k,ci,_,_⟩ := t.2.fit.free (by simp)
    exact disjoint_left.mp ad.2.2 (s.1.fav ci) (top.fav ci)
  have an : a ∉ N := fun e => gone _ e s
  obtain ⟨K,e⟩ := peel m
  have sub : N ≤ K := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases eq : z = a
    · subst z; rw [Multiset.count_eq_zero_of_notMem an]; omega
    · have q := Multiset.le_iff_count.mp nm z; simpa only [e,Multiset.count_add,
        Multiset.count_singleton,if_neg eq,add_zero] using q
  have le := o.base.bound
  rw [e,Multiset.card_add,Multiset.card_singleton] at le
  have ke := l.length K (fun z hz => o.good _ (by rw [e]; simp [hz]))
    (s.1.insert (o.base.incl (by rw [e]; exact Multiset.le_add_right ..)) (by omega))
  have kn := Multiset.eq_of_le_of_card_le sub ke
  subst K
  refine ⟨N,e,?_,gone⟩
  by_contra bad
  have sm : M.card < 3 := by rw [e,Multiset.card_add,Multiset.card_singleton]; omega
  have := l.length M o.good (s.1.insert ⟨_,o.base⟩ sm)
  rw [e,Multiset.card_add,Multiset.card_singleton] at this
  omega

end Board
end EFX

-- EFX/Marks.lean
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 2400000
namespace EFX
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]
namespace Board
variable (r : Board n G)
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c d e f : Finset G}

theorem selected (r : Board n G) : ∃ M Y, r.Best M Y ∧ M.card = 3 := by
  obtain ⟨Z,k,_⟩ := blank r
  obtain ⟨M,Y,o⟩ := r.optimize 0 r.Loser ⟨_,k⟩
  obtain ⟨a,b,m⟩ := Mate.start r
  have ex : ∃ x, r.Loser x ∧ r.Single x := by
    rcases m.compare with t|t
    · exact ⟨_,⟨_,t⟩,Pair.one m.flip.fit⟩
    · exact ⟨_,⟨_,t⟩,Pair.one m.fit⟩
  obtain ⟨x,lx,sx⟩ := ex
  have len := o.length {x} (fun z h => (Multiset.mem_singleton.mp h).symm ▸ lx) (by simpa [Single] using sx)
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < M.card by simp at len; omega)
  obtain ⟨b,t⟩ := o.marked hz
  obtain ⟨_,e,q,_⟩ := o.displace hz t
  exact ⟨_,_,o,by rw [e,Multiset.card_add,q,Multiset.card_singleton]⟩
theorem Opt.uniq (o : r.Best M Y) (ma : a ∈ M) (mk : r.Mark b a) (mc : c ∈ M)
    (q : r.Mark b c) : c = a := by
  obtain ⟨N,e,_,h⟩ := o.displace ma mk
  rw [e] at mc
  exact Multiset.mem_singleton.mp ((Multiset.mem_add.mp mc).resolve_left fun u => h c u q)
theorem Opt.once (o : r.Best M Y) (ma : a ∈ M) : M.count a = 1 := by
  obtain ⟨b,t⟩ := o.marked ma
  obtain ⟨N,e,_,h⟩ := o.displace ma t
  rw [e,Multiset.count_add,Multiset.count_eq_zero_of_notMem (show a ∉ N from fun u => h a u t)]
  simp
theorem Opt.apart (o : r.Best M Y) (ma : a ∈ M) (mb : b ∈ M)
    (ab : a ≠ b) : ¬r.Mate a b := by
  have no (x y) (hx : x ∈ M) (hy : y ∈ M) (ne : x ≠ y) (w : r.Beats y x) : False := by
    obtain ⟨d,u,e⟩ := o.mark hx w
    rcases e with rfl|k
    · exact u.1.2 (o.good _ hy)
    · exact ne (o.uniq hy k hx u)
  intro m
  rcases m.compare with w|w
  · exact no _ _ mb ma ab.symm w
  · exact no _ _ ma mb ab w
theorem Opt.both (o : r.Best M Y) (ma : a ∈ M) (mb : b ∈ M) (ne : a ≠ b) : r.Pair a b := by
  obtain ⟨N,e⟩ := peel ma
  rw [e] at mb
  have q : b ∈ N := (Multiset.mem_add.mp mb).resolve_right fun h => ne (Multiset.mem_singleton.mp h).symm
  exact Pair.rev (o.base.incl (by rw [e]; exact add_le_add_left (Multiset.singleton_le.mpr q) _))
theorem Opt.miss (o : r.Best M Y) (ma : a ∈ M) {i} (hi : r.Core i) : r.fav i ∉ a := by
  obtain ⟨b,t⟩ := o.marked ma
  exact disjoint_left.mp t.2.dis (t.1.fav hi)
theorem Opt.meet (o : r.Best M Y) (ma : a ∈ M) (mb : b ∈ M) (ne : a ≠ b) :
    ¬Disjoint a b := by
  intro d
  obtain ⟨Z,i,k,hi,fr,_⟩ := (o.both ma mb ne).free (by simp)
  have x := loserEdge (o.good a ma)
  have y := loserEdge (o.good b mb)
  obtain ⟨t,h,u⟩ := through x y d (r.favMem i) (o.miss ma hi) (o.miss mb hi)
  exact o.apart ma mb ne ⟨t,x,y,d,h,_,k.take hi fr h.1 u⟩

structure Center (r : Board n G) (w : G) : Prop where
  mem : w ∈ r.O
  core : ∀ i, r.Core i → r.fav i = w
  existsCore : ∃ i, r.Core i
theorem center {w : G} (ca : r.Top a) (cb : r.Top b) (ne : a ≠ b)
    {i} (hi : r.Core i) (e : r.fav i = w) : r.Center w := by
  subst w
  refine ⟨r.favMem _,fun j hj => ?_,i,hi⟩
  by_contra diff
  have eq (d) (l : r.Top d) : ({r.fav j,r.fav i} : Finset G) = d := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (l.fav hj) (singleton_subset_iff.mpr (l.fav hi))
    · rw [l.edge.1]; simp [diff]
  exact ne ((eq _ ca).symm.trans (eq _ cb))
variable {w : G}
theorem Center.hits (h : r.Center w) (u : r.Top a) : w ∈ a := by
  obtain ⟨i,k⟩ := h.existsCore
  rw [← h.core i k]; exact u.fav k
theorem Center.fill (h : r.Center w) (s : r.Edge a) (wa : w ∈ a)
    (pair : r.Pair b c) : r.Feas ({b}+{c}+{a}) := by
  obtain ⟨Z,i,k,hi,fr,_⟩ := pair.free (by simp)
  exact ⟨_,k.take hi fr s (by rw [h.core i hi]; exact wa)⟩
theorem Center.pack (h : r.Center w) (s : r.Edge a) (wa : w ∈ a)
    (eb : r.Edge b) (ec : r.Edge c) (ab : Disjoint a b) (ac : Disjoint a c)
    (bc : Disjoint b c) (pair : r.Pair b c) : r.Pack a b c :=
  ⟨s,eb,ab,⟨ec,ac,bc⟩,by rw [show ({a}:Bags G)+{b}+{c} = {b}+{c}+{a} by ac_rfl]
                         exact h.fill s wa pair⟩

end Board
end EFX

-- EFX/Cuts.lean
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

-- EFX/Rows.lean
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

-- EFX/Panel.lean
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

-- EFX/Third.lean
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

-- EFX/Triangle.lean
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

-- EFX/Count.lean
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

-- EFX/Finish.lean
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

-- EFX/Close.lean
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

-- EFX/Seven.lean
/-! Lemma 3 for arbitrary monotone real-valued agents, with the two outcomes
distinguished before the last insertion. Multiplicities describe actual goods. -/
open Finset
namespace EFX.Seven
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]

/-- One singleton per good outside O, with no prescribed owners. -/
def outside (O : Finset G) : Bags G :=
  (univ \ O).val.map fun h => ({h} : Finset G)

theorem outside_mem {O b : Finset G} :
    b ∈ outside O ↔ ∃ h, h ∉ O ∧ b = {h} := by
  simp only [outside, Multiset.mem_map, mem_val, mem_sdiff, mem_univ, true_and, eq_comm]

theorem outside_card (O : Finset G) : ∀ b ∈ outside O, Finset.card b = 1 := by
  intro b hb
  obtain ⟨h,_,rfl⟩ := outside_mem.mp hb
  exact card_singleton _

theorem outside_cover (O : Finset G) : goods (outside O) + O.val = univ.val := by
  have bind (s : Multiset G) : goods (s.map fun h => ({h} : Finset G)) = s := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.map_cons,← Multiset.singleton_add,gadd,gone,ih]
      exact Multiset.singleton_add _ _
  rw [outside,bind,← plus (show Disjoint (univ \ O) O from disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2),sdiff_union_of_subset (subset_univ _)]

/-- Three distinct holders of disjoint pairs in O. All other holders have the
outside singletons, each used once. The multiset inequality rules out overlaps. -/
def Start (O : Finset G) (X : Alloc n G) : Prop :=
  ∃ a b c : Finset G, a.card = 2 ∧ b.card = 2 ∧ c.card = 2 ∧
    a.val + b.val + c.val ≤ O.val ∧ stock X = outside O + {a} + {b} + {c}

abbrev Val (n : ℕ) (G : Type) := Fin n → Finset G → ℝ

def Floor (v : Val n G) (O : Finset G) (Y : Alloc n G) : Prop :=
  ∀ i, ∀ g ∈ O, v i {g} ≤ v i (Y i)

/-- Outside agents are identified by their original bundles, even after a swap. -/
def Keeps (v : Val n G) (X Y : Alloc n G) : Prop :=
  ∀ i, (X i).card = 1 → v i (X i) ≤ v i (Y i)

def EFX0 (v : Val n G) (Y : Alloc n G) : Prop :=
  ∀ i j, ∀ g ∈ Y j, v i ((Y j).erase g) ≤ v i (Y i)

def Complete (Y : Alloc n G) : Prop := ∀ g, ∃! i, g ∈ Y i

structure Admissible (v : Val n G) (O : Finset G) (Y : Alloc n G) : Prop where
  separate : ∀ i j, i ≠ j → Disjoint (Y i) (Y j)
  nonempty : ∀ i, Y i ≠ ∅
  singletons : ∀ h, h ∉ O → ∃ i, Y i = {h}
  bound : Floor v O Y
  fair : EFX0 v Y

/-- Case (ii) specifies the spare g and an unenvied outside holder s.
No restriction ties the new singleton holders to the original ones. -/
structure Second (v : Val n G) (O : Finset G) (Y : Alloc n G) (g : G) (s : Fin n) : Prop where
  inside : g ∈ O
  spare : ∀ i, g ∉ Y i
  others : ∀ d, d ≠ g → ∃! i, d ∈ Y i
  pairs : ∃ a b c : Finset G, a.card = 2 ∧ b.card = 2 ∧ c.card = 2 ∧
    a.val + b.val + c.val + {g} = O.val ∧ stock Y = outside O + {a} + {b} + {c}
  holder : ∃ h, h ∉ O ∧ Y s = {h}
  unenvied : ∀ i, v i (Y s) ≤ v i (Y i)

theorem Start.size {O : Finset G} {X : Alloc n G} (init : Start O X) :
    (outside O).card + 3 = n := by
  obtain ⟨a,b,c,_,_,_,_,eq⟩ := init
  have count := sizeS X
  rw [eq] at count
  simpa only [Multiset.card_add,Multiset.card_singleton,← Nat.add_assoc] using count

theorem Start.kinds {O : Finset G} {X : Alloc n G} (init : Start O X) (i : Fin n) :
    X i ∈ outside O ∨ (X i).card = 2 := by
  obtain ⟨a,b,c,ha,hb,hc,_,eq⟩ := init
  have mem := has X i
  rw [eq] at mem
  simp only [Multiset.mem_add,Multiset.mem_singleton] at mem
  rcases mem with ((h|h)|h)|h
  · exact .inl h
  · exact .inr (h ▸ ha)
  · exact .inr (h ▸ hb)
  · exact .inr (h ▸ hc)

theorem separate_of_le {Y : Alloc n G} (le : goods (stock Y) ≤ univ.val)
    (i j : Fin n) (ne : i ≠ j) : Disjoint (Y i) (Y j) := by
  have q : {Y i} + ({Y j} : Bags G) ≤ stock Y := by
    have r : ({i} : Multiset (Fin n)) + {j} ≤ univ.val := by
      rw [Multiset.le_iff_count]
      intro z
      simp only [Multiset.count_add,Multiset.count_univ,Multiset.count_singleton]
      split_ifs <;> grind
    have r' : Multiset.map Y ({i} + ({j} : Multiset (Fin n))) ≤ stock Y := Multiset.map_le_map r
    simpa using r'
  have r := (gmono q).trans le
  rw [gadd,gone,gone] at r
  exact disjoint_left.mpr fun _ i j => sep r i j

/-- The original singleton wins among tied singletons. Size precedes this
tie-break, so pairs win ties against singletons. -/
theorem refine_preferences (v : Val n G) (mon : ∀ i, Monotone (v i))
    (O : Finset G) (X : Alloc n G) (init : Start O X) (floorX : Floor v O X) :
    ∃ p : Pref n G, (∀ i, ∀ g ∈ O, p.u i {g} ≤ p.u i (X i)) ∧
      (∀ i a b, p.u i a ≤ p.u i b → v i a ≤ v i b) := by
  let tag := Fintype.equivFin (Finset G)
  let f (i) (a : Finset G) :=
    toLex (v i a,toLex (a.card,toLex ((if a = X i then 1 else 0 : ℕ),tag a)))
  let u (i) (a) := (univ.filter fun b => f i b < f i a).card
  have rise (i) {a b} (ab : f i a < f i b) : u i a < u i b := by
    apply card_lt_card
    refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hx).2 ab⟩,fun h' => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (h' (mem_filter.mpr ⟨mem_univ a,ab⟩))).2
  have inj (i) : Function.Injective (u i) := by
    intro a b e
    rcases lt_trichotomy (f i a) (f i b) with l|q|l
    · exact ((rise i l).ne e).elim
    · exact tag.injective (congrArg (fun z => (ofLex (ofLex (ofLex z).2).2).2) q)
    · exact ((rise i l).ne e.symm).elim
  have st (i) : StrictMono (u i) := by
    intro a b hab
    apply rise
    rcases (mon i hab.le).eq_or_lt with e|l
    · unfold f; rw [e]; exact Prod.Lex.right _ (Prod.Lex.left _ _ (card_lt_card hab))
    · exact Prod.Lex.left _ _ l
  refine ⟨⟨u,inj,st⟩,?_,fun i a b h => le_of_not_gt fun lt =>
    (rise i (a := b) (b := a) (Prod.Lex.left _ _ lt)).not_ge h⟩
  intro i g hg
  change u i {g} ≤ u i (X i)
  by_cases e : ({g} : Finset G) = X i
  · rw [e]
  apply le_of_lt
  apply rise
  rcases (floorX i g hg).eq_or_lt with eq|lt
  · unfold f
    rw [eq,card_singleton]
    apply Prod.Lex.right
    rcases init.kinds i with h|h
    · rw [outside_card O _ h]
      apply Prod.Lex.right
      apply Prod.Lex.left
      simp [e]
    · apply Prod.Lex.left
      omega
  · exact Prod.Lex.left _ _ lt

end EFX.Seven

open Finset
namespace EFX.Seven
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]

/-- Lemma 3. The allocation here precedes insertion of the final spare. -/
theorem seven_goods (v : Val n G) (mon : ∀ i, Monotone (v i))
    (O : Finset G) (seven : O.card = 7) (X : Alloc n G)
    (init : Start O X) (floorX : Floor v O X) :
    ∃ Y : Alloc n G, Admissible v O Y ∧ Keeps v X Y ∧
      (Complete Y ∨ ∃ g s, Second v O Y g s) := by
  obtain ⟨p,pfloor,back⟩ := refine_preferences v mon O X init floorX
  have answer : SevenResult p O (outside O) X := by
    by_contra fail
    exact Board.absurdBoard ⟨p,O,outside O,X,seven,init.size,outside_card O,
      outside_cover O,init,pfloor,fail⟩
  obtain ⟨Y,f,bounds,nz,outs,which⟩ := answer
  have le : goods (stock Y) ≤ univ.val := by
    rcases which with full|⟨g,s,_,eq,_⟩
    · exact full.le
    · exact (Multiset.le_add_right ..).trans eq.le
  have adm : Admissible v O Y := by
    refine ⟨separate_of_le le,nz,fun h hh => ?_,fun i g hg => ?_,fun i j g hg => ?_⟩
    · exact memS.mp (outs _ (outside_mem.mpr ⟨h,hh,rfl⟩))
    · exact back i _ _ ((bounds i).1 g hg)
    · exact back i _ _ (f _ (has Y j) i _ (erase_ssubset hg))
  have keep : Keeps v X Y := by
    intro i one
    rcases init.kinds i with out|two
    · exact back i _ _ ((bounds i).2 out)
    · omega
  refine ⟨Y,adm,keep,?_⟩
  rcases which with full|⟨g,s,go,ge,out,_,hs,shape⟩
  · exact .inl (unique Y full)
  · refine .inr ⟨g,s,go,fun i hi => sep ge.le (subm (part (has Y i)) hi) (by simp),
        ?_,shape,outside_mem.mp out,fun i => back i _ _ (hs i)⟩
    intro d ne
    have hd : d ∈ goods (stock Y) + {g} := by rw [ge]; simp
    have mem := (Multiset.mem_add.mp hd).resolve_right (by simpa using ne)
    obtain ⟨b,hb,db⟩ := Multiset.mem_bind.mp mem
    obtain ⟨i,rfl⟩ := memS.mp hb
    refine ⟨i,db,fun j dj => ?_⟩
    exact by_contra fun h => disjoint_left.mp (adm.separate j i h) dj db

/-- The actual allocation obtained by giving g to s. -/
def insertSpare (Y : Alloc n G) (g : G) (s : Fin n) : Alloc n G :=
  Function.update Y s (insert g (Y s))

/-- The insertion works for every witness of case (ii), including tied values.
The conclusion keeps the value guarantees without requiring the new pair to be a singleton. -/
theorem finish_second {v : Val n G} (mon : ∀ i, Monotone (v i)) {O : Finset G}
    {X Y : Alloc n G} {g : G} {s : Fin n} (adm : Admissible v O Y)
    (keep : Keeps v X Y) (two : Second v O Y g s) :
    Complete (insertSpare Y g s) ∧ EFX0 v (insertSpare Y g s) ∧
      Floor v O (insertSpare Y g s) ∧ Keeps v X (insertSpare Y g s) ∧
      (∀ i, v i (Y i) ≤ v i (insertSpare Y g s i)) := by
  let U := insertSpare Y g s
  have us : U s = insert g (Y s) := by simp [U,insertSpare]
  have other (i) (ne : i ≠ s) : U i = Y i := by simp [U,insertSpare,ne]
  have up (i) : v i (Y i) ≤ v i (U i) := by
    by_cases e : i = s
    · subst i; rw [us]; exact mon s (subset_insert _ _)
    · rw [other i e]
  refine ⟨?_,?_,fun i d hd => (adm.bound i d hd).trans (up i),
    fun i hi => (keep i hi).trans (up i),up⟩
  · intro d
    change ∃! i, d ∈ U i
    by_cases e : d = g
    · subst d
      refine ⟨s,by change g ∈ U s; rw [us]; simp,fun j hj => ?_⟩
      by_contra ne
      change g ∈ U j at hj
      rw [other j ne] at hj
      exact two.spare j hj
    · have equiv (i) : d ∈ U i ↔ d ∈ Y i := by
        by_cases k : i = s
        · subst i; rw [us]; simp [e]
        · rw [other i k]
      obtain ⟨i,hi,uniq⟩ := two.others d e
      exact ⟨i,(equiv i).mpr hi,fun j hj => uniq j ((equiv j).mp hj)⟩
  · intro i j d hd
    change d ∈ U j at hd
    apply le_trans _ (up i)
    change v i ((U j).erase d) ≤ v i (Y i)
    by_cases e : j = s
    · subst j
      rw [us] at hd ⊢
      obtain ⟨h,hout,sh⟩ := two.holder
      have ne : g ≠ h := fun eq => hout (eq ▸ two.inside)
      rw [sh] at hd ⊢
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl
      · simpa [sh,ne,Ne.symm ne] using two.unenvied i
      · rw [Finset.pair_comm g d]
        simpa [ne,Ne.symm ne] using adm.bound i g two.inside
    · rw [other j e] at hd ⊢
      exact adm.fair i j d hd

/-- The original complete-allocation corollary of Lemma 3. -/
theorem seven_complete (v : Val n G) (mon : ∀ i, Monotone (v i))
    (O : Finset G) (seven : O.card = 7) (X : Alloc n G)
    (init : Start O X) (floorX : Floor v O X) :
    ∃ U : Alloc n G, Complete U ∧ EFX0 v U ∧ Floor v O U ∧ Keeps v X U := by
  obtain ⟨Y,adm,keep,full|⟨g,s,h⟩⟩ := seven_goods v mon O seven X init floorX
  · exact ⟨Y,full,adm.fair,adm.bound,keep⟩
  · obtain ⟨full,f,b,k,_⟩ := finish_second mon adm keep h
    exact ⟨insertSpare Y g s,full,f,b,k⟩

end EFX.Seven

-- EFX/SevenPaper.lean
/-! Paper-facing interface. Both the hypotheses and the conclusion of
`lemma_three` below use only agents, goods, sets and real numbers. -/
open Finset
namespace EFX.Seven
variable {n : ℕ} {G : Type} [Fintype G] [DecidableEq G]

theorem start_of_agents {O : Finset G} {X : Alloc n G} {C : Finset (Fin n)}
    (three : C.card = 3)
    (apart : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (core : ∀ i ∈ C, (X i).card = 2 ∧ X i ⊆ O)
    (other : ∀ i, i ∉ C → ∃ h, h ∉ O ∧ X i = {h})
    (uses : ∀ h, h ∉ O → ∃ i, h ∈ X i) : Start O X := by
  let D := univ \ C
  have cover : stock X = D.val.map X + C.val.map X := by
    have eq := plus (show Disjoint D C from disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2)
    rw [show D ∪ C = univ from sdiff_union_of_subset (subset_univ _)] at eq
    rw [stock,eq,Multiset.map_add]
  have nd : (D.val.map X).Nodup := by
    refine D.nodup.map_on ?_
    intro i hi j _ eq
    obtain ⟨h,_,ih⟩ := other i (mem_sdiff.mp (mem_val.mp hi)).2
    have m : h ∈ X i := by rw [ih]; simp
    exact by_contra fun ne => disjoint_left.mp (apart i j ne) m (eq ▸ m)
  have nd' : (outside O).Nodup :=
    Multiset.Nodup.map (fun _ _ e => singleton_injective e) (univ \ O).nodup
  have outs : D.val.map X = outside O := by
    apply (Multiset.Nodup.ext nd nd').mpr
    intro b
    rw [Multiset.mem_map,outside_mem]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact other i (mem_sdiff.mp (mem_val.mp hi)).2
    · rintro ⟨h,ho,rfl⟩
      obtain ⟨i,hi⟩ := uses h ho
      have ic : i ∉ C := fun k => ho ((core i k).2 hi)
      obtain ⟨a,_,eq⟩ := other i ic
      rw [eq,mem_singleton] at hi
      exact ⟨i,mem_val.mpr (mem_sdiff.mpr ⟨mem_univ _,ic⟩),by rw [hi,eq]⟩
  have noDup : (goods (C.val.map X)).Nodup := by
    rw [goods,Multiset.bind_map]
    exact Multiset.nodup_bind.mpr ⟨fun i _ => (X i).nodup,
      C.nodup.pairwise fun i _ j _ ne => disjoint_val.mpr (apart i j ne)⟩
  have incl : goods (C.val.map X) ≤ O.val := by
    apply (Multiset.le_iff_subset noDup).mpr
    intro h mem
    obtain ⟨b,hb,hh⟩ := Multiset.mem_bind.mp mem
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hb
    exact (core i (mem_val.mp hi)).2 hh
  obtain ⟨a,b,c,eq⟩ := split3 (show (C.val.map X).card = 3 by simpa using three)
  have two (t) (ht : t ∈ C.val.map X) : t.card = 2 := by
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ht
    exact (core i (mem_val.mp hi)).1
  rw [eq,gadd,gadd,gone,gone,gone] at incl
  refine ⟨a,b,c,two _ (by rw [eq]; simp),two _ (by rw [eq]; simp),two _ (by rw [eq]; simp),
    incl,?_⟩
  rw [cover,outs,eq,add_assoc,add_assoc,add_assoc]

theorem pair_count {O : Finset G} {Y : Alloc n G} (init : Start O Y) :
    (univ.filter fun i => (Y i).card = 2).card = 3 := by
  obtain ⟨a,b,c,ha,hb,hc,_,eq⟩ := init
  have nil : (outside O).filter (fun b => b.card = 2) = 0 := by
    refine Multiset.filter_eq_nil.mpr ?_
    intro t ht
    rw [outside_card O _ ht]
    decide
  have k : ((stock Y).filter (fun t => t.card = 2)).card = 3 := by
    rw [eq]
    have one (t : Finset G) (ht : t.card = 2) :
        Multiset.filter (fun u : Finset G => u.card = 2) {t} = {t} :=
      Multiset.filter_eq_self.mpr (by intro u hu; rw [Multiset.mem_singleton.mp hu]; exact ht)
    rw [Multiset.filter_add,Multiset.filter_add,Multiset.filter_add,nil,one a ha,one b hb,one c hc]
    simp
  rw [stock,Multiset.filter_map,Multiset.card_map] at k
  exact k

/-- Lemma 3 as stated in v10. C names the three original core agents.
The final outside holder need not belong to the original outside set. -/
theorem lemma_three (v : Fin n → Finset G → ℝ) (mon : ∀ i, Monotone (v i))
    (O : Finset G) (seven : O.card = 7)
    (C : Finset (Fin n)) (three : C.card = 3) (X : Fin n → Finset G)
    (apart : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (core : ∀ i ∈ C, (X i).card = 2 ∧ X i ⊆ O)
    (other : ∀ i, i ∉ C → ∃ h, h ∉ O ∧ X i = {h})
    (uses : ∀ h, h ∉ O → ∃ i, h ∈ X i)
    (bound : ∀ i, ∀ g ∈ O, v i {g} ≤ v i (X i)) :
    ∃ Y : Fin n → Finset G,
      (∀ i j, i ≠ j → Disjoint (Y i) (Y j)) ∧
      (∀ i, Y i ≠ ∅) ∧
      (∀ h, h ∉ O → ∃ i, Y i = {h}) ∧
      (∀ i j, ∀ d ∈ Y j, v i ((Y j).erase d) ≤ v i (Y i)) ∧
      (∀ i, ∀ d ∈ O, v i {d} ≤ v i (Y i)) ∧
      (∀ i, i ∉ C → v i (X i) ≤ v i (Y i)) ∧
      ((∀ d, ∃! i, d ∈ Y i) ∨
       ∃ g ∈ O, (∀ i, g ∉ Y i) ∧ (∀ d, d ≠ g → ∃! i, d ∈ Y i) ∧
         (univ.filter fun i => (Y i).card = 2).card = 3 ∧
         (∀ i, (∃ h, h ∉ O ∧ Y i = {h}) ∨ ((Y i).card = 2 ∧ Y i ⊆ O)) ∧
         ∃ s h, h ∉ O ∧ Y s = {h} ∧ ∀ i, v i (Y s) ≤ v i (Y i)) := by
  have init := start_of_agents three apart core other uses
  obtain ⟨Y,adm,keep,ending⟩ := seven_goods v mon O seven X init bound
  refine ⟨Y,adm.separate,adm.nonempty,adm.singletons,adm.fair,adm.bound,?_,?_⟩
  · intro i hi
    obtain ⟨h,_,eq⟩ := other i hi
    exact keep i (by rw [eq,card_singleton])
  rcases ending with full|⟨g,s,two⟩
  · exact .inl full
  obtain ⟨h,ho,eq⟩ := two.holder
  obtain ⟨a,b,c,ha,hb,hc,span,stockY⟩ := two.pairs
  have localStart : Start O Y :=
    ⟨a,b,c,ha,hb,hc,by rw [← span]; exact Multiset.le_add_right ..,stockY⟩
  refine .inr ⟨g,two.inside,two.spare,two.others,pair_count localStart,?_,s,h,ho,eq,two.unenvied⟩
  intro i
  rcases localStart.kinds i with out|pair
  · exact .inl (outside_mem.mp out)
  · refine .inr ⟨pair,?_⟩
    intro d hd
    by_contra bad
    obtain ⟨j,hj⟩ := adm.singletons d bad
    have ne : i ≠ j := by
      rintro rfl
      rw [hj,card_singleton] at pair
      contradiction
    exact disjoint_left.mp (adm.separate i j ne) hd (by rw [hj]; simp)

end EFX.Seven

-- EFX.lean
/-!
# Complete EFX for monotone valuations with up to four extra goods

The public statement is in EFX/Spec.lean. No normalization, strictness or
additivity is required. In particular every actual good is tested.
-/
namespace EFX

/-- A stronger form in which monotonicity suffices, including signed values. -/
theorem monotone_four_real (n m : ℕ) (hn : 0 < n) (hm : m ≤ n + 4)
    (v : Fin n → Finset (Fin m) → ℝ) (mon : ∀ i, Monotone (v i)) :
    ∃ X : Fin n → Finset (Fin m),
      (∀ g, ∃! i, g ∈ X i) ∧
      ∀ i j, ∀ g ∈ X j, v i ((X j).erase g) ≤ v i (X i) := by
  refine reduce ?_ v mon
  intro p
  by_contra no
  obtain ⟨r⟩ := board (p := p) hn (by simpa using hm) no
  exact Board.absurdBoard r

/-- The main existence theorem of the paper, with nonnegative valuations. -/
theorem monotone_four : Statement := by
  intro n m hn hm v _ mon
  exact monotone_four_real n m hn hm v mon

end EFX

-- Audit.lean
#print EFX.Statement
#check EFX.monotone_four
#print axioms EFX.monotone_four
#print axioms EFX.monotone_four_real
#print axioms EFX.Board.absurdBoard

-- Check the stated conclusion directly, independently of the name Statement.
example (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n + 4)
    (v : Fin n → Finset (Fin m) → ℝ)
    (nonneg : ∀ i S, 0 ≤ v i S)
    (mono : ∀ i S T, S ⊆ T → v i S ≤ v i T) :
    ∃ X : Fin n → Finset (Fin m),
      (∀ g, ∃! i, g ∈ X i) ∧
      ∀ i j, ∀ g ∈ X j, v i (X i) ≥ v i ((X j).erase g) :=
  EFX.monotone_four n m hn hm v nonneg (fun i _ _ h => mono i _ _ h)

-- Lemma 3, the insertion statement for any second-case witness and the completion corollary.
#check EFX.Seven.seven_goods
#check EFX.Seven.finish_second
#check EFX.Seven.seven_complete
#print axioms EFX.Seven.seven_goods
#print axioms EFX.Seven.finish_second
#print axioms EFX.Seven.seven_complete

-- Explicit agent-level statement without matching or multiset hypotheses.
#check EFX.Seven.lemma_three
#print axioms EFX.Seven.lemma_three
