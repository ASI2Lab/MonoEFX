import EFX.Global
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
