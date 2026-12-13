import EFX.Seven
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
