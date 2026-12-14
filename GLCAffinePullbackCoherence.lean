import GLCAffinePullbackTower

/-! The transpose of the iterated canonical affine pullback comparison. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineTildeFunctor
open GLCAffineTildeBaseChangeMap GLCAffineTildeHomUnique GLCAffinePullbackHom
open GLCAffinePullbackTower
namespace GLCAffinePullbackCoherence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 120000

section Sections
variable {X Y : Scheme.{u}} {M N P : X.Modules}

/-- Evaluation of a sheaf morphism at the whole space. -/
abbrev topApply (a : M ⟶ N) (x : M.val.obj (op ⊤)) :
    N.val.obj (op ⊤) := a.val.app (op ⊤) x

private theorem top_comp (a : M ⟶ N) (b : N ⟶ P) (x : M.val.obj (op ⊤)) :
    topApply (a ≫ b) x = topApply b (topApply a x) := rfl

private theorem top_push (h : X ⟶ Y) (a : M ⟶ N)
    (x : ((push h).obj M).val.obj (op ⊤)) :
    topApply ((push h).map a) x = topApply a x := rfl

/-- On whole-space sections, a composite of these pushforward maps applies in order. -/
theorem top_iter {Z : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ Z)
    {A : Z.Modules} {B : Y.Modules} {C D : X.Modules}
    (a : A ⟶ (push f).obj B) (c : B ⟶ (push g).obj C) (d : C ⟶ D)
    (x : A.val.obj (op ⊤)) (y : B.val.obj (op ⊤)) (z : C.val.obj (op ⊤))
    (hy : topApply a x = y) (hz : topApply c y = z) :
    topApply (a ≫ (push f).map (c ≫ (push g).map d)) x = topApply d z := by
  exact (top_comp _ _ _).trans ((top_push f _ _).trans
    ((congrArg (topApply (c ≫ (push g).map d)) hy).trans ((top_comp _ _ _).trans
      ((congrArg (topApply ((push g).map d)) hz).trans (top_push g d z)))))

end Sections

section Tower
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "k" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "MS" => GLCAffineLocalizedBaseChange.Over (S := S)
local notation "MT" => GLCAffineLocalizedBaseChange.Over (S := T)

set_option maxHeartbeats 120000 in
/-- Transpose of the iterated pullback comparison, including the tensor cancellation. -/
theorem iterated_pull_transpose (M : ModuleCat.{u} R) :
    ((schemeAdj f).comp (schemeAdj g)).homEquiv (tilde M) (tilde (MT M))
      ((pull g).map (pullToTensor (S := S) M) ≫
        (pullToTensor (S := T) (MS M) ≫ (sheafIso (cancelTensor (S := S) (T := T) M)).hom)) =
    toPush (S := S) M ≫ (push f).map
      (toPush (S := T) (MS M) ≫ (push g).map (sheafIso (cancelTensor (S := S) (T := T) M)).hom) := by
  let a := schemeAdj f
  let b := schemeAdj g
  let p := pullToTensor (S := S) M
  let q := pullToTensor (S := T) (MS M)
  let r := (sheafIso (cancelTensor (S := S) (T := T) M)).hom
  let L := (pull g).map p ≫ (q ≫ r)
  calc
    _ = a.homEquiv (tilde M) _ (b.homEquiv _ _ L) :=
      congrArg (fun E => E (tilde M) (tilde (MT M)) L) (Adjunction.comp_homEquiv a b)
    _ = a.homEquiv (tilde M) _ (p ≫ (toPush (S := T) (MS M) ≫ (push g).map r)) := by
      apply congrArg (a.homEquiv (tilde M) _)
      exact (b.homEquiv_naturality_left p (q ≫ r)).trans
        (congrArg (fun y => p ≫ y) ((b.homEquiv_naturality_right q r).trans
          (congrArg (fun y => y ≫ (push g).map r) (pullToTensor_transpose (S := T) (MS M)))))
    _ = toPush (S := S) M ≫ (push f).map (toPush (S := T) (MS M) ≫ (push g).map r) :=
      (a.homEquiv_naturality_right p _).trans
        (congrArg (fun y => y ≫ _) (pullToTensor_transpose (S := S) M))

end Tower
end
end GLCAffinePullbackCoherence
