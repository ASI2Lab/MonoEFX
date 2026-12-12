import EFX.Color
open Finset
open scoped Classical
set_option linter.all false
set_option maxHeartbeats 1500000
namespace EFX
variable {n : ℕ} {B D : Type} [Fintype B] [DecidableEq B] [LinearOrder D]
variable (w : Fin n → B → D) (X Y : Row n B)

theorem switchStop (inj : ∀ i, Function.Injective (w i)) {x : B} (stop : B) (different : x ≠ stop)
    (pos : (stock Y).count x < (stock X).count x) :
    ∃ y U V, (y = stop ∨ (stock X).count y < (stock Y).count y) ∧
    stock U + {x} = stock X + {y} ∧ stock V + {y} = stock Y + {x} ∧
    (∀ i, (U i = X i ∧ V i = Y i) ∨ (U i = Y i ∧ V i = X i ∧
        X i ≠ stop ∧ Y i ≠ x)) ∧
    (score w X < score w U ∨ score w Y < score w V) := by
  let R (T : Finset B) (b : B) := ∃ U V : Row n B,
    stock U + {x} = stock X + {b} ∧ stock V + {b} = stock Y + {x} ∧
    ∀ i, (U i = X i ∧ V i = Y i) ∨ (U i = Y i ∧ V i = X i ∧
        X i ≠ stop ∧ Y i ≠ x ∧ Y i ∈ T)
  have h : ∃ b, (b = stop ∨ (stock X).count b < (stock Y).count b) ∧ R univ b := by
    let P (T : Finset B) := x ∈ T ∧ ∀ b ∈ T, R T b
    obtain ⟨T,⟨hx,hT⟩,mx⟩ := best P Finset.card ⟨{x},by
      refine ⟨by simp,?_⟩
      intro b hb
      rw [mem_singleton.mp hb]
      exact ⟨X,Y,rfl,rfl,fun i => Or.inl ⟨rfl,rfl⟩⟩⟩
    have mono {a} {L : Finset B} (hl : T ⊆ L) (p : R T a) : R L a := by
      obtain ⟨U,V,u,v,d⟩ := p
      exact ⟨U,V,u,v,fun i => (d i).imp_right fun ⟨s,t,r,e,l⟩ => ⟨s,t,r,e,hl l⟩⟩
    by_contra hbad
    have bad (a) (e : a = stop ∨ (stock X).count a < (stock Y).count a) (m : R univ a) := hbad ⟨a,e,m⟩
    have ge : ∀ a ∈ T, (stock Y).count a ≤ (stock X).count a :=
      fun a ha => le_of_not_gt fun e => bad a (Or.inr e) (mono (subset_univ _) (hT a ha))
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
          exact Or.inr ⟨Function.update_self .., Function.update_self .., fun e => bad _ (.inl e) (mono (subset_univ _) (hT _ hi)),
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
    subst b; exact pos.not_ge (neg.resolve_left different).le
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
namespace Board
variable {G : Type} [Fintype G] [DecidableEq G]
variable {r : Board n G} {M N : Bags G} {Y Z : Alloc n G} {a b c : Finset G}
theorem insertOrSwap (l : r.Fit M Y) (k : r.Fit N Z) (e : N.count a < M.count a) :
    r.Feas (N + {a}) ∨
    ∃ b P Q U V, M.count b < N.count b ∧ M = P + {a} ∧ N = Q + {b} ∧
     r.Fit (P + {b}) U ∧ r.Fit (Q + {a}) V ∧
     (∀ i, Z i = ∅ → V i = ∅) ∧
     (r.val Y < r.val U ∨ r.val Z < r.val V) := by
  have ma := Multiset.count_pos.mp (Nat.zero_lt_of_lt e)
  have ne := l.no ma
  have pos : (stock Z).count a < (stock Y).count a := by
    rw [counts k ne,counts l ne]; omega
  obtain ⟨b,U,V,hb,u,v,s,t⟩ := switchStop r.p.u Y Z r.p.inj ∅ ne pos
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
  replace hb := hb.resolve_left nb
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
  have sub : vacant V ⊆ vacant Z := by
    intro i hi
    have q := (mem_filter.mp hi).2
    rcases s i with ⟨_,y⟩|⟨_,y,ne',_⟩
    · exact mem_filter.mpr ⟨mem_univ _,y.symm.trans q⟩
    · exact (ne' (y.symm.trans q)).elim
  have z := k.size
  have z' := fv.size
  rw [hQ,Multiset.card_add,Multiset.card_singleton] at z
  rw [Multiset.card_add,Multiset.card_singleton] at z'
  have same := eq_of_subset_of_card_le sub (by omega)
  intro i hi
  exact (mem_filter.mp (show i ∈ vacant V by rw [same]; exact mem_filter.mpr ⟨mem_univ _,hi⟩)).2
end Board
end EFX
