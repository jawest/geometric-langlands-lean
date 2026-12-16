import GLCOperatorOverlap

/-!
# Canonical chart sections and pullback of the order filtration

Pull a section over the image of U back by the adjunction unit, then
restrict to U. This is inverse to reading the pulled-back chart frame.
In particular the inclusion of orders in those coordinates is the
image of the affine sheaf morphism under actual module pullback.
-/

open CategoryTheory Opposite AlgebraicGeometry GLCSchemeModulePullback GLCSchemeModuleComposition
open GLC1.ProjectiveLine.TwoChart GLC1.ProjectiveLine.Twist
namespace GLCOperatorSheaf
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

variable (k : Type u) [Field k] {W : Scheme.{u}} (p : W ⟶ line k) [IsOpenImmersion p]
  (U : W.Opens)

def pullSection {n : ℕ} (s : Sections k (imageOpen k p U) n) : PullSections k p U n :=
  ((pull p).obj (level k n)).val.map (eqToHom (p.preimage_image_eq U).symm).op
    (((schemeAdj p).unit.app (level k n)).val.app (op (imageOpen k p U)) s)

theorem chartSection_pullSection {n : ℕ} (s : Sections k (imageOpen k p U) n) :
    chartSection k p U n (pullSection k p U s) = s := by
  have he : (schemeAdj p).unit.app (level k n) ≫ (push p).map (frameIso p n).hom =
      toFrame p n := (frameIso_adjoint p n)
  have hx := congrArg (fun f : level k n ⟶ (push p).obj (frame W n) =>
    f.val.app (op (imageOpen k p U)) s) he
  change (frameIso p n).hom.val.app _
    (((schemeAdj p).unit.app (level k n)).val.app _ s) = _ at hx
  change readFrame k p U n ((frameIso p n).hom.val.app (op U) (pullSection k p U s)) = _
  erw [pullSection, PresheafOfModules.naturality_apply, hx]
  apply (readFrame k p U n).symm.injective
  rw [AddEquiv.symm_apply_apply]
  funext j
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (p.appIso_hom U).symm) (s j)

variable [CharZero k]

theorem pullRaise_eq {a b : ℕ} (hab : a ≤ b) (x : PullSections k p U a) :
    pullRaise k p U hab x = ((pull p).map (inclusion k hab)).val.app (op U) x := by
  have hx : pullSection k p U (chartSection k p U a x) = x :=
    (chartSection k p U a).injective (chartSection_pullSection k p U _)
  let s := chartSection k p U a x
  have he := (schemeAdj p).unit.naturality (inclusion k hab)
  have hs := congrArg (fun f : level k a ⟶ (push p).obj ((pull p).obj (level k b)) =>
    f.val.app (op (imageOpen k p U)) s) he
  change ((schemeAdj p).unit.app (level k b)).val.app _ (raise k _ hab s) =
    ((pull p).map (inclusion k hab)).val.app _
      (((schemeAdj p).unit.app (level k a)).val.app _ s) at hs
  have h : ((pull p).map (inclusion k hab)).val.app (op U) (pullSection k p U s) =
      pullSection k p U (raise k _ hab s) := by
    erw [pullSection, PresheafOfModules.naturality_apply, ← hs]
    rfl
  rw [show pullSection k p U s = x from hx] at h
  rw [h, pullRaise, ← Equiv.eq_symm_apply]
  exact (chartSection_pullSection k p U _).symm

theorem overlap_inclusion (q : W ⟶ line k) [IsOpenImmersion q] (h : SameBase k p q)
    {a b : ℕ} (hab : a ≤ b) :
    (pull p).map (inclusion k hab) ≫ (overlap k p q h b).hom =
      (overlap k p q h a).hom ≫ (pull q).map (inclusion k hab) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have he := cross_raise k p q h V.unop hab x
  rw [pullRaise_eq, pullRaise_eq] at he
  exact he

theorem inversionIso_inclusion {a b : ℕ} (hab : a ≤ b) :
    (pull (projection k Side.infinity)).map (inclusion k hab) ≫ (inversionIso k b).hom =
      (inversionIso k a).hom ≫ (pull (projection k Side.zero)).map (inclusion k hab) :=
  overlap_inclusion k _ _ (sameBase_projections k) hab

end
end GLCOperatorSheaf
