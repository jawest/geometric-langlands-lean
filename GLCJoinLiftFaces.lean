import GLCCoconeAttachment

/-! # Inner horns specified by arbitrary ordered face inclusions

Each face may carry its own ordinal of the correct size. To check a pair
one supplies a common codimension-two face on which the values agree.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Lifting
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

structure Facet (S : SSet.{u}) (m : ℕ) where
  dom : SimplexCategory
  size : dom.len + 1 = m
  inc : dom ⟶ ⦋m⦌
  mono : Mono inc
  value : S.obj (op dom)

namespace Facet
variable {a b : Facet S m}

def Omits (a : Facet S m) (i : Idx m) : Prop := ∀ j, val a.inc j ≠ i

def Meets (a b : Facet S m) : Prop :=
  ∃ (T : SimplexCategory) (_ : T.len + 2 = m) (s : T ⟶ a.dom) (t : T ⟶ b.dom),
    Mono s ∧ Mono t ∧ s ≫ a.inc = t ≫ b.inc ∧ S.map s.op a.value = S.map t.op b.value

theorem Meets.symm (h : a.Meets b) : b.Meets a := by
  obtain ⟨T,h,s,t,u,v,w,e⟩ := h
  exact ⟨T,h,t,s,v,u,w.symm,e.symm⟩

def std (i : Fin (n+2)) (x : S _⦋n⦌) : Facet S (n+1) :=
  ⟨⦋n⦌,rfl,SimplexCategory.δ i,inferInstance,x⟩

theorem normal {a : Facet S (n+1)} {i : Fin (n+2)} (h : a.Omits i) :
    ∃ x : S _⦋n⦌, a = std i x := by
  obtain ⟨D,e,f,hf,x⟩ := a
  have hD : D = ⦋n⦌ := congrArg SimplexCategory.mk (Nat.succ.inj e)
  subst D
  obtain ⟨t,et⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' f i h
  haveI : Mono (t ≫ SimplexCategory.δ i) := et ▸ hf
  haveI : Mono t := mono_of_mono t (SimplexCategory.δ i)
  rw [SimplexCategory.eq_id_of_mono t,Category.id_comp] at et
  subst f
  exact ⟨x,rfl⟩

theorem intersection {i j : Fin (n+2)} (e : i ≤ j) {x y : S _⦋n+1⦌}
    (h : (std j.succ x).Meets (std i.castSucc y)) : S.δ i x = S.δ j y := by
  obtain ⟨D,hl,s,t,hs,_,w,d⟩ := h
  have hD : D = ⦋n⦌ := congrArg SimplexCategory.mk (Nat.succ.inj (Nat.succ.inj hl))
  subst D
  change s ≫ SimplexCategory.δ j.succ = t ≫ SimplexCategory.δ i.castSucc at w
  have avoid (r : Fin (n+1)) : val s r ≠ i := by
    intro hr
    have u := congrArg (fun f : ⦋n⦌ ⟶ ⦋n+2⦌ => val f r) w
    change j.succ.succAbove (val s r) = i.castSucc.succAbove (val t r) at u
    rw [hr,Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr e)] at u
    exact Fin.succAbove_ne _ _ u.symm
  obtain ⟨g,hg⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' s i avoid
  haveI : Mono (g ≫ SimplexCategory.δ i) := hg ▸ hs
  haveI : Mono g := mono_of_mono g (SimplexCategory.δ i)
  rw [SimplexCategory.eq_id_of_mono g,Category.id_comp] at hg
  rw [hg,SimplexCategory.δ_comp_δ e] at w
  have ht := (cancel_mono (SimplexCategory.δ i.castSucc)).mp w
  subst s t
  exact d

theorem fill [SSet.Quasicategory S] {A : Type} (f : A → Facet S m) (v : A → Idx m)
    (i : Idx m) (h₀ : 0 < i) (hn : i < Fin.last m)
    (cover : ∀ j, j ≠ i → ∃ a, v a = j) (omits : ∀ a, (f a).Omits (v a))
    (miss : ∀ a, v a ≠ i) (inj : Function.Injective v)
    (agree : ∀ a b, a ≠ b → (f a).Meets (f b)) :
    ∃ x : S _⦋m⦌, ∀ a, S.map (f a).inc.op x = (f a).value := by
  have lo : 0 < i.val := h₀
  have hi : i.val < m := hn
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ n =>
      choose F e using fun a => normal (omits a)
      choose k hk using cover
      let w : Span.Under.Fan S i := {
        face := fun j h => F (k j h)
        overlap := by
          intro a b h ha hb
          have ne : k b.succ hb ≠ k a.castSucc ha := by
            intro q
            exact (Fin.castSucc_lt_succ_iff.mpr h).ne
              ((hk _ ha).symm.trans ((congrArg v q.symm).trans (hk _ hb)))
          have q := agree _ _ ne
          rw [e,e,hk,hk] at q
          exact intersection h q }
      obtain ⟨x,hx⟩ := w.fill h₀ hn
      refine ⟨x,fun a => ?_⟩
      have h := hx (v a) (miss a)
      change S.δ (v a) x = F (k (v a) (miss a)) at h
      rw [inj (hk _ _)] at h
      rw [e]
      exact h

end Facet
end GLCFoundations.CoherentNerve.Cocones.Lifting
