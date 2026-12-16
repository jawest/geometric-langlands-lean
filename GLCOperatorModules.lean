import GLCOperatorAntiIso
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# Left and right modules for twisted operator sheaves

Right modules are left modules for the sheaf of opposite rings. Transport
is covariant and does not dualize the underlying sheaf of abelian groups.
-/

open CategoryTheory Opposite GLC1.ProjectiveLine.TwoChart
namespace GLCOperatorSheaf
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

section
open SheafOfModules
variable {X : TopCat.{u}} {R S : TopCat.Sheaf RingCat.{u} X} (e : R ≅ S)

private theorem return_scalar (U : (TopologicalSpace.Opens X)ᵒᵖ) (r : R.val.obj U) :
    e.inv.val.app U (e.hom.val.app U r) = r :=
  congrArg (fun f : R ⟶ R => f.val.app U r) e.hom_inv_id

/-- The round trip is the identity on sections, with scalar compatibility
witnessed by the two inverse ring maps. -/
def returnIso (M : SheafOfModules.{v} R) :
    M ≅ (restrictScalars e.inv ⋙ restrictScalars e.hom).obj M where
  hom := ⟨PresheafOfModules.homMk (𝟙 M.val.presheaf) (by
    intro U r m
    change r • m = e.inv.val.app U (e.hom.val.app U r) • m
    rw [return_scalar])⟩
  inv := ⟨PresheafOfModules.homMk (𝟙 M.val.presheaf) (by
    intro U r m
    change e.inv.val.app U (e.hom.val.app U r) • (show M.val.obj U from m) =
      r • (show M.val.obj U from m)
    rw [return_scalar])⟩
  hom_inv_id := by ext U m; rfl
  inv_hom_id := by ext U m; rfl

def returnNatIso : 𝟭 (SheafOfModules.{v} R) ≅ restrictScalars e.inv ⋙ restrictScalars e.hom :=
  NatIso.ofComponents (returnIso e) (by intro M N f; ext U m; rfl)

def modulesOfIso : SheafOfModules.{v} R ≌ SheafOfModules.{v} S where
  functor := restrictScalars e.inv
  inverse := restrictScalars e.hom
  unitIso := returnNatIso e
  counitIso := (returnNatIso e.symm).symm
  functor_unitIso_comp := by intro M; ext U m; rfl

end

variable (k : Type u) [Field k] [CharZero k] (z w : ℤ)

/-- Left modules in twist z and right modules in twist w, over the same
projective line. No finiteness condition on the supplied modules is needed. -/
def sideChange (h : w = -z-2) :
    SheafOfModules.{v} (ringSheaf k z) ≌ SheafOfModules.{v} (oppositeSheaf k w) :=
  modulesOfIso (antiIso k z w h)

/-- At half-density the underlying operator sheaf has the same twist. -/
def halfSideChange :
    SheafOfModules.{v} (ringSheaf k (-1)) ≌ SheafOfModules.{v} (oppositeSheaf k (-1)) :=
  sideChange k (-1) (-1) (by decide)

variable (hw : w = -z-2) (U V : (model k).Opens)
  (M N : SheafOfModules.{v} (ringSheaf k z))
  (L : SheafOfModules.{v} (oppositeSheaf k w))

def leftAction (P : Operators k z U) (x : M.val.obj (op U)) : M.val.obj (op U) :=
  (show (ringSheaf k z).val.obj (op U) from P) • x

def rightAction (x : L.val.obj (op U)) (P : Operators k w U) : L.val.obj (op U) :=
  (show (oppositeSheaf k w).val.obj (op U) from MulOpposite.op P) • x

theorem rightAction_one (x : L.val.obj (op U)) :
    rightAction k w U L x 1 = x :=
  one_smul ((oppositeSheaf k w).val.obj (op U)) x

theorem rightAction_mul (x : L.val.obj (op U)) (P Q : Operators k w U) :
    rightAction k w U L x (P*Q) = rightAction k w U L (rightAction k w U L x P) Q :=
  mul_smul (show (oppositeSheaf k w).val.obj (op U) from MulOpposite.op Q)
    (show (oppositeSheaf k w).val.obj (op U) from MulOpposite.op P) x

theorem rightAction_res (f : V ⟶ U) (x : L.val.obj (op U)) (P : Operators k w U) :
    L.val.map f.op (rightAction k w U L x P) =
      rightAction k w V L (L.val.map f.op x) (restrictOp k w U V f P) :=
  L.val.map_smul f.op (MulOpposite.op P) x

/-- Transport in each direction uses the transpose of the acting operator. -/
theorem sideChange_right (x : M.val.obj (op U)) (P : Operators k w U) :
    rightAction k w U ((sideChange k z w hw).functor.obj M) x P =
      leftAction k z U M (reverseOp k w z U (by omega) P) x := rfl

theorem sideChange_left (P : Operators k z U) (x : L.val.obj (op U)) :
    leftAction k z U ((sideChange k z w hw).inverse.obj L) P x =
      rightAction k w U L x (reverseOp k z w U hw P) := rfl

theorem sideChange_bound (x : M.val.obj (op U)) (n : ℕ) (s : TwistedSections k w U n) :
    rightAction k w U ((sideChange k z w hw).functor.obj M) x (embed k w U n s) =
      leftAction k z U M (embed k z U n (twistedTranspose k w U z (by omega) n s)) x := by
  rw [sideChange_right, reverseOp_embed]

/-- The original restriction maps intertwine the new action. -/
theorem sideChange_res (f : V ⟶ U) (x : M.val.obj (op U)) (P : Operators k w U) :
    M.val.map f.op (rightAction k w U ((sideChange k z w hw).functor.obj M) x P) =
      rightAction k w V ((sideChange k z w hw).functor.obj M) (M.val.map f.op x)
        (restrictOp k w U V f P) :=
  rightAction_res k w U V ((sideChange k z w hw).functor.obj M) f x P

theorem sideChange_map (f : M ⟶ N) (x : M.val.obj (op U)) :
    ((sideChange k z w hw).functor.map f).val.app (op U) x = f.val.app (op U) x := rfl

theorem sideChange_intertwine (f : M ⟶ N) (x : M.val.obj (op U)) (P : Operators k w U) :
    f.val.app (op U) (rightAction k w U ((sideChange k z w hw).functor.obj M) x P) =
      rightAction k w U ((sideChange k z w hw).functor.obj N) (f.val.app (op U) x) P :=
  (((sideChange k z w hw).functor.map f).val.app (op U)).hom.map_smul
    (show (oppositeSheaf k w).val.obj (op U) from MulOpposite.op P) x

theorem sideChange_unit (x : M.val.obj (op U)) :
    ((sideChange k z w hw).unitIso.hom.app M).val.app (op U) x = x := rfl

theorem sideChange_counit (x : L.val.obj (op U)) :
    ((sideChange k z w hw).counitIso.hom.app L).val.app (op U) x = x := rfl

end
end GLCOperatorSheaf
