import EFX.Switch
import EFX.Spec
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
