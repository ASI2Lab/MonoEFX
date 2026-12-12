import EFX.Arena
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
