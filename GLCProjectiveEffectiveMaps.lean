import GLCProjectiveEffectiveOperator

/-! Horizontal maps on matching pairs. The square is an equality of morphisms of additive sheaves. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Cartier.Direct
open LaurentPolynomial (T)

open Cohomology
variable {Y : Scheme.{u}} {F : Side.{u} → Y.Modules} {G : Y.Modules}

structure CompatibleMap (r s : ∀ i, F i ⟶ G) (a : ∀ i, F i ⟶ F i) (b : G ⟶ G) : Prop where
  comm : ∀ i, a i ≫ s i = r i ≫ b

variable {r s t v : ∀ i, F i ⟶ G} {a z : ∀ i, F i ⟶ F i} {b g : G ⟶ G}

def liftMap (h : CompatibleMap r s a b) : pairs r ⟶ pairs s :=
  pullback.lift (pr r Side.zero ≫ a Side.zero) (pr r Side.infinity ≫ a Side.infinity)
    (by rw [Category.assoc, Category.assoc, h.comm, h.comm, ← Category.assoc, (pb r).w, Category.assoc])

theorem lift_pr (h : CompatibleMap r s a b) (i : Side.{u}) :
    liftMap h ≫ pr s i = pr r i ≫ a i := by
  cases i
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

theorem lift_id (h : CompatibleMap r r a b) (ha : ∀ i, a i = 𝟙 _) : liftMap h = 𝟙 _ := by
  apply (pb r).hom_ext <;> rw [lift_pr, ha, Category.comp_id, Category.id_comp]

theorem lift_comp (h : CompatibleMap r s a b) (j : CompatibleMap s t z g)
    {c : ∀ i, F i ⟶ F i} {e : G ⟶ G} (l : CompatibleMap r t c e) (eq : ∀ i, c i = a i ≫ z i) :
    liftMap l = liftMap h ≫ liftMap j := by
  apply (pb t).hom_ext <;>
    rw [lift_pr, eq, Category.assoc, lift_pr, ← Category.assoc (liftMap h), lift_pr, Category.assoc]

theorem lift_app (h : CompatibleMap r s a b) (i : Side.{u}) (U : Y.Opens) (x : Sec (pairs r) U) :
    (pr s i).val.app (op U) ((liftMap h).val.app (op U) x) =
    (a i).val.app (op U) ((pr r i).val.app (op U) x) :=
  congrArg (fun f : pairs r ⟶ F i => f.val.app (op U) x) (lift_pr h i)

def forgetMap {M N : Y.Modules} (f : M ⟶ N) : underlying M ⟶ underlying N :=
  (SheafOfModules.toSheaf Y.ringCatSheaf).map f

theorem natural {d d' : ∀ i, SectionOp (F i)} {e e' : SectionOp G}
    (h : Covariant r s d e) (j : Covariant t v d' e')
    (f : CompatibleMap r t a b) (q : CompatibleMap s v a b)
    (w : ∀ i U x, (a i).val.app (op U) ((d i).app U x) =
      (d' i).app U ((a i).val.app (op U) x)) :
    additive r s d e h ≫ forgetMap (liftMap q) =
      forgetMap (liftMap f) ≫ additive t v d' e' j := by
  apply (sheafToPresheaf _ _).map_injective
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  change (liftMap q).val.app U (operation r s d e h U.unop x) =
    operation t v d' e' j U.unop ((liftMap f).val.app U x)
  apply unique
  intro i
  rw [lift_app, operation_chart, operation_chart, lift_app, w]

end
end GLC1.ProjectiveLine.Effective
