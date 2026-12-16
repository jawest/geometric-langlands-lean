import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# Gluing compatible faces to an actual horn

Factor each simplex through a retained face. For two such factorizations
the simplicial identities reduce agreement to a double face.
-/
open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Span.Under
variable {n m : ℕ} {X Y : SSet.{u}} {i : Fin (n+3)}

structure Fan (X : SSet.{u}) (i : Fin (n+3)) where
  face : ∀ j : Fin (n+3), j ≠ i → X _⦋n+1⦌
  overlap : ∀ (a b : Fin (n+2)) (_ : a ≤ b) (ha : a.castSucc ≠ i) (hb : b.succ ≠ i),
    X.δ a (face b.succ hb) = X.δ b (face a.castSucc ha)

namespace Fan
variable (w : Fan X i)

def Matches (x : X _⦋n+2⦌) : Prop := ∀ j hj, X.δ j x = w.face j hj

theorem face_value (j : Fin (n+3)) (h : j ≠ i) :
    (SSet.horn.face.{u} i j h).val = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j) :=
  SSet.stdSimplex.yonedaEquiv_map _

def read (σ : (Λ[n+2,i] : SSet.{u}) ⟶ X) : Fan X i where
  face j h := σ.app _ (SSet.horn.face i j h)
  overlap a b h ha hb := by
    have e : (Λ[n+2,i] : SSet.{u}).δ a (SSet.horn.face i b.succ hb) =
        (Λ[n+2,i] : SSet.{u}).δ b (SSet.horn.face i a.castSucc ha) := by
      apply Subtype.ext
      change (Δ[n+2] : SSet.{u}).δ a (SSet.horn.face i b.succ hb).val =
        (Δ[n+2] : SSet.{u}).δ b (SSet.horn.face i a.castSucc ha).val
      rw [face_value,face_value]
      exact congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ_comp_δ h)
    exact (congrFun (σ.naturality (SimplexCategory.δ a).op) _).symm.trans
      ((congrArg (σ.app _) e).trans (congrFun (σ.naturality (SimplexCategory.δ b).op) _))

def map (p : X ⟶ Y) : Fan Y i where
  face j h := p.app _ (w.face j h)
  overlap a b h ha hb :=
    (congrFun (p.naturality (SimplexCategory.δ a).op) _).symm.trans
      ((congrArg (p.app _) (w.overlap a b h ha hb)).trans
        (congrFun (p.naturality (SimplexCategory.δ b).op) _))

private theorem ordered {a b : Fin (n+2)} (hab : a ≤ b)
    (ha : a.castSucc ≠ i) (hb : b.succ ≠ i)
    (s t : ⦋m⦌ ⟶ ⦋n+1⦌) (e : s ≫ SimplexCategory.δ b.succ = t ≫ SimplexCategory.δ a.castSucc) :
    X.map s.op (w.face b.succ hb) = X.map t.op (w.face a.castSucc ha) := by
  have avoid (r : Fin (m+1)) : s.toOrderHom r ≠ a := by
    intro hr
    have h := congrArg (fun θ : ⦋m⦌ ⟶ ⦋n+2⦌ => θ.toOrderHom r) e
    change b.succ.succAbove (s.toOrderHom r) = a.castSucc.succAbove (t.toOrderHom r) at h
    rw [hr,Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hab)] at h
    exact Fin.succAbove_ne _ _ h.symm
  let f := SimplexCategory.factor_δ s a
  have hs : f ≫ SimplexCategory.δ a = s := SimplexCategory.factor_δ_spec s a avoid
  have ht : f ≫ SimplexCategory.δ b = t := by
    apply (cancel_mono (SimplexCategory.δ a.castSucc)).mp
    rw [Category.assoc,← SimplexCategory.δ_comp_δ hab,← Category.assoc,hs,e]
  have k := congrArg (X.map f.op) (w.overlap a b hab ha hb)
  rw [← hs,← ht,op_comp,op_comp,FunctorToTypes.map_comp_apply,FunctorToTypes.map_comp_apply]
  exact k

theorem agree {j l : Fin (n+3)} (hj : j ≠ i) (hl : l ≠ i)
    (s t : ⦋m⦌ ⟶ ⦋n+1⦌) (e : s ≫ SimplexCategory.δ j = t ≫ SimplexCategory.δ l) :
    X.map s.op (w.face j hj) = X.map t.op (w.face l hl) := by
  have aux {a b : Fin (n+3)} (ha : a ≠ i) (hb : b ≠ i) (h : a < b)
      (f g : ⦋m⦌ ⟶ ⦋n+1⦌) (q : f ≫ SimplexCategory.δ b = g ≫ SimplexCategory.δ a) :
      X.map f.op (w.face b hb) = X.map g.op (w.face a ha) := by
    obtain ⟨a,rfl⟩ := Fin.eq_castSucc_of_ne_last (show a ≠ Fin.last _ from (h.trans_le (Fin.le_last _)).ne)
    obtain ⟨b,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show b ≠ 0 from (lt_of_le_of_lt (Fin.zero_le _) h).ne')
    exact ordered w (Fin.castSucc_lt_succ_iff.mp h) ha hb _ _ q
  rcases lt_trichotomy j l with h|rfl|h
  · exact (aux hj hl h t s e.symm).symm
  · rw [(cancel_mono (SimplexCategory.δ j)).mp e]
  exact aux hl hj h s t e

private theorem cover {t : SimplexCategoryᵒᵖ} (x : (Λ[n+2,i] : SSet.{u}).obj t) :
    ∃ j : Fin (n+3), j ≠ i ∧ ∃ s : ⦋t.unop.len⦌ ⟶ ⦋n+1⦌,
      s ≫ SimplexCategory.δ j = x.val.down := by
  have h : Set.range x.val.down.toOrderHom ∪ {i} ≠ Set.univ := x.property
  rw [Ne,Set.eq_univ_iff_forall,not_forall] at h
  obtain ⟨j,hj⟩ := h
  exact ⟨j,fun e => hj (.inr e),_,SimplexCategory.factor_δ_spec _ j
    (fun r e => hj (.inl ⟨r,e⟩))⟩

private def value {t : SimplexCategoryᵒᵖ} (x : (Λ[n+2,i] : SSet.{u}).obj t) : X.obj t :=
  X.map (cover x).choose_spec.2.choose.op (w.face _ (cover x).choose_spec.1)

private theorem value_eq {t : SimplexCategoryᵒᵖ} (x : (Λ[n+2,i] : SSet.{u}).obj t)
    {j : Fin (n+3)} (h : j ≠ i) (s : ⦋t.unop.len⦌ ⟶ ⦋n+1⦌)
    (e : s ≫ SimplexCategory.δ j = x.val.down) :
    w.value x = X.map s.op (w.face j h) :=
  w.agree _ h _ _ ((cover x).choose_spec.2.choose_spec.trans e.symm)

def glue : (Λ[n+2,i] : SSet.{u}) ⟶ X where
  app _ := w.value
  naturality t s θ := by
    funext x
    obtain ⟨j,hj,p,hp⟩ := cover x
    change w.value _ = X.map θ (w.value x)
    rw [w.value_eq x hj p hp,← FunctorToTypes.map_comp_apply]
    exact w.value_eq _ hj (θ.unop ≫ p) (by rw [Category.assoc,hp]; rfl)

theorem glue_face (j : Fin (n+3)) (h : j ≠ i) :
    w.glue.app _ (SSet.horn.face i j h) = w.face j h := by
  refine (w.value_eq _ h (𝟙 _) ?_).trans (FunctorToTypes.map_id_apply _ _)
  rw [Category.id_comp,face_value]
  rfl

theorem fill [SSet.Quasicategory X] (h₀ : 0 < i) (hn : i < Fin.last (n+2)) :
    ∃ x, w.Matches x := by
  obtain ⟨σ,hσ⟩ := SSet.Quasicategory.hornFilling h₀ hn w.glue
  obtain ⟨x,rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
  refine ⟨x,fun j h => ?_⟩
  have e := w.glue_face j h
  rw [hσ,NatTrans.comp_app] at e
  exact e

end Fan
end GLCFoundations.CoherentNerve.Span.Under
