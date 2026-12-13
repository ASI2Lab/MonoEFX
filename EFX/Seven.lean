import EFX.Close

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
