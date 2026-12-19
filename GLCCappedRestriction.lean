import GLCCappedCountable
import GLCEnvelopeCovers

/-! Restrict initial cocones along a section whose composite deforms to the
identity over the smaller shape. A lift on the indexing cylinder corrects
the entire source cocone without changing its apex. -/
open CategoryTheory Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Capped
open CoherentNerve CoherentNerve.Cocones Assembly
open CoherentNerve.Span (reverse clock)
open PathExtension EndpointPath
variable {K L S : SSet.{u+1}} {t : SimplexCategoryᵒᵖ}

def sweep (x i : I.{u+1}.obj t) : I.{u+1}.obj t :=
  ULift.up (SimplexCategory.Hom.mk ⟨fun j => max (x.down.toOrderHom j)
    ((Cylinder.revTime.{u+1,u+1} i).down.toOrderHom j),
    fun _ _ h => max_le_max (x.down.toOrderHom.monotone h)
      ((Cylinder.revTime.{u+1,u+1} i).down.toOrderHom.monotone h)⟩)

def endClosure (K : SSet.{u+1}) : FiniteSubcomplex.Envelope.Closure (endpoint K 1) where
  r := hold K
  back := rfl
  sweep := {
    app t z := (z.1.1,sweep z.1.2 z.2)
    naturality := by
      intro r s θ
      funext z
      refine Prod.ext rfl ?_
      exact ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
        change max _ ((Cylinder.revTime.{u+1,u+1} (I.map θ z.2)).down.toOrderHom i) = _
        rw [Cylinder.revTime_map];rfl))) }
  first := by
    intro t z
    refine Prod.ext rfl ?_
    refine ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    exact max_eq_right (Fin.le_last _)
  last := by
    intro t z
    refine Prod.ext rfl ?_
    refine ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    exact max_eq_left (Fin.zero_le _)
  fixed := by
    intro t z b
    refine Prod.ext rfl ?_
    refine ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    exact max_eq_left (Fin.le_last _)

theorem reflect {U V : SSet.{u+1}} [SSet.Quasicategory U] (i : U ⟶ V) (r : V ⟶ U)
    (e : i ≫ r = 𝟙 _) {x : U _⦋0⦌} (h : Span.Under.RightInitial (i.app _ x)) :
    Span.Under.RightInitial x := by
  refine ⟨inferInstance,fun y => ?_⟩
  let a := Reflection.onRight (x := x) (y := y) i rfl rfl
  let b := Reflection.onRight (x := i.app _ x) (y := i.app _ y) r
    (show r.app _ (i.app _ x) = x from congrFun (NatTrans.congr_app e _) x)
    (show r.app _ (i.app _ y) = y from congrFun (NatTrans.congr_app e _) y)
  have u : a ≫ b = 𝟙 _ := by
    apply NatTrans.ext
    funext t z
    exact Subtype.ext (congrFun (NatTrans.congr_app e _) z.val)
  obtain ⟨c,H,h₀,h₁⟩ := h.2 (i.app _ y)
  refine ⟨c ≫ b,(a ▷ I) ≫ H ≫ b,?_,?_⟩
  · rw [← Category.assoc,show endpoint _ 0 ≫ (a ▷ I) = a ≫ endpoint _ 0 from rfl,
      Category.assoc,← Category.assoc (endpoint _ _),h₀]
    rfl
  rw [← Category.assoc,show endpoint _ 1 ≫ (a ▷ I) = a ≫ endpoint _ 1 from rfl,
    Category.assoc,← Category.assoc (endpoint _ _),h₁,Category.id_comp,u]

end GLCFoundations.FilteredField.Capped
