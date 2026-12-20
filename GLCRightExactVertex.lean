import GLCRightExactChange
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.RightExact
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Right CoherentNerve.Corner
open FilteredField
open FilteredField.SpaceBridge (Cell smallProduct factor eventual)
variable {J : Type u} [SmallCategory J] {S T P : SSet.{u}} {F : J ⥤ SSet.{u}} {c : Cocone F}
variable {m n : ℕ} {i j : V.{u} n}
variable {k : Type u} [Field k] {A X Y : Ch k} {D : J ⥤ Ch k}


open ConeTrack Spaces.Straight
open PathExtension EndpointPath
open SimplicialModule

def extract (z : ((rights A).obj X) _⦋n⦌) : (mappingModule k A X) _⦋n⦌ :=
  ((fromRight k A X).app _ z).down

def insert (z : (mappingModule k A X) _⦋n⦌) : ((rights A).obj X) _⦋n⦌ :=
  (intoRight k A X).app _ (ULift.up z)

theorem extract_insert (z : (mappingModule k A X) _⦋n⦌) :
    extract (insert z) = z :=
  congrArg ULift.down (congrFun (NatTrans.congr_app (intoRight_fromRight k A X) (op ⦋n⦌)) (ULift.up z))

theorem extract_map (f : X ⟶ Y) (z : ((rights A).obj X) _⦋n⦌) :
    extract (((rights A).map f).app _ z) =
    ((FiberCone.push k A f).app _).hom (extract z) :=
  congrArg ULift.down (congrFun (NatTrans.congr_app (fromRight_natural k A X
    (FiberCone.push k A f)) (op ⦋n⦌)) z)

def name (f : A ⟶ X) := insert ((vertexHomEquiv k A X).symm f)
def arrowOf (z : ((rights A).obj X) _⦋0⦌) := vertexHomEquiv k A X (extract z)

theorem named (f : A ⟶ X) : arrowOf (name f) = f := by
  rw [arrowOf,name,extract_insert,LinearEquiv.apply_symm_apply]

theorem arrow_map (f : X ⟶ Y) (z : ((rights A).obj X) _⦋0⦌) :
    arrowOf (((rights A).map f).app _ z) = arrowOf z ≫ f := by
  rw [arrowOf,extract_map]
  exact (vertexHomEquiv_naturality k (𝟙 A) f (extract z)).trans (id_comp _)

theorem path_read (x y : ((rights A).obj X) _⦋0⦌)
    (e : ((rights A).obj X) _⦋1⦌) (a : ((rights A).obj X).δ 1 e = x)
    (b : ((rights A).obj X).δ 0 e = y) :
    Nonempty (Homotopy (arrowOf y) (arrowOf x)) := by
  subst x y
  apply (vertexClass_eq_iff_homotopy k (extract _) (extract _)).mp
  apply (Moore.vertexClass_eq_iff_edge _ _ _).mpr
  refine ⟨extract e,?_,?_⟩
  · exact congrArg ULift.down (congrFun ((fromRight k A X).naturality
      (SimplexCategory.δ (1 : Fin 2)).op) e).symm
  exact congrArg ULift.down (congrFun ((fromRight k A X).naturality
    (SimplexCategory.δ (0 : Fin 2)).op) e).symm

theorem evaluate {Q : SSet.{u+1}} {f g : Q ⟶ (rights A).obj X}
    (h : Hom f g) (z : Q _⦋0⦌) : Nonempty (Homotopy (arrowOf (g.app _ z)) (arrowOf (f.app _ z))) := by
  obtain ⟨H,rfl,rfl⟩ := h
  let w : (Q ⊗ I : SSet.{u+1}) _⦋1⦌ := (Q.σ 0 z,ULift.up (𝟙 ⦋1⦌))
  apply path_read _ _ (H.app _ w)
  · refine (congrFun (H.naturality (SimplexCategory.δ (1 : Fin 2)).op) w).symm.trans ?_
    apply congrArg (H.app (op ⦋0⦌))
    refine Prod.ext ?_ (ULift.ext _ _ ?_)
    · exact congrFun (Q.δ_comp_σ_succ (i:=(0 : Fin 1))) z
    apply (show ∀ {f g : ⦋0⦌ ⟶ ⦋1⦌}, (∀ i, f.toOrderHom i = g.toOrderHom i) → f = g by
      intro f g h;ext i : 3;exact h i); intro i; fin_cases i; rfl
  refine (congrFun (H.naturality (SimplexCategory.δ (0 : Fin 2)).op) w).symm.trans ?_
  apply congrArg (H.app (op ⦋0⦌))
  refine Prod.ext ?_ (ULift.ext _ _ ?_)
  · exact congrFun (Q.δ_comp_σ_self (i:=(0 : Fin 1))) z
  apply (show ∀ {f g : ⦋0⦌ ⟶ ⦋1⦌}, (∀ i, f.toOrderHom i = g.toOrderHom i) → f = g by
      intro f g h;ext i : 3;exact h i); intro i; fin_cases i; rfl

end GLCFoundations.RightExact
