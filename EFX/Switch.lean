import EFX.Move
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
