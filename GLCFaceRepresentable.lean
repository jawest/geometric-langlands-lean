import GLCSimplexFaces
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs

/-! The actual free-module-valued Yoneda family on the faces-only simplex category. -/
open CategoryTheory
open Opposite
namespace GLCFaceRepresentable
open GLCSimplexFaces
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable (A : Type u) [CommRing A]

/-- The basis at (p,i) consists of injections [p] → [i]. -/
def free (p i : Faces) : ModuleCat.{u} A :=
  ModuleCat.of A ((p ⟶ i) →₀ A)

/-- Precomposition acts on representable generators. -/
def pre {p q : Faces} (f : p ⟶ q) (i : Faces) : free A q i ⟶ free A p i :=
  ModuleCat.ofHom (Finsupp.lmapDomain A A (fun g : q ⟶ i => f ≫ g))

/-- Postcomposition moves the target simplex. -/
def post (p : Faces) {i j : Faces} (f : i ⟶ j) : free A p i ⟶ free A p j :=
  ModuleCat.ofHom (Finsupp.lmapDomain A A (fun g : p ⟶ i => g ≫ f))

theorem pre_single {p q i : Faces} (f : p ⟶ q) (g : q ⟶ i) (a : A) :
    pre A f i (Finsupp.single g a) = Finsupp.single (f ≫ g) a :=
  Finsupp.mapDomain_single

theorem post_single {p i j : Faces} (f : i ⟶ j) (g : p ⟶ i) (a : A) :
    post A p f (Finsupp.single g a) = Finsupp.single (g ≫ f) a :=
  Finsupp.mapDomain_single

theorem post_pre {p q i j : Faces} (f : p ⟶ q) (g : i ⟶ j) :
    post A q g ≫ pre A f j = pre A f i ≫ post A p g := by
  apply ModuleCat.hom_ext
  change (Finsupp.lmapDomain A A _).comp (Finsupp.lmapDomain A A _) =
    (Finsupp.lmapDomain A A _).comp (Finsupp.lmapDomain A A _)
  rw [← Finsupp.lmapDomain_comp, ← Finsupp.lmapDomain_comp]
  congr 1

def target (p : Faces) : Faces ⥤ ModuleCat.{u} A where
  obj i := free A p i
  map f := post A p f
  map_id i := by
    apply ModuleCat.hom_ext
    change Finsupp.lmapDomain A A (fun g : p ⟶ i => g ≫ 𝟙 i) = _
    simp only [Category.comp_id]
    exact Finsupp.lmapDomain_id A A
  map_comp f g := by
    apply ModuleCat.hom_ext
    change Finsupp.lmapDomain A A _ =
      (Finsupp.lmapDomain A A _).comp (Finsupp.lmapDomain A A _)
    rw [← Finsupp.lmapDomain_comp]
    congr 1

def source : Facesᵒᵖ ⥤ (Faces ⥤ ModuleCat.{u} A) where
  obj p := target A p.unop
  map f := { app := pre A f.unop, naturality := fun _ _ g => post_pre A f.unop g }
  map_id p := by
    apply NatTrans.ext
    funext i
    apply ModuleCat.hom_ext
    change Finsupp.lmapDomain A A (fun g : p.unop ⟶ i => 𝟙 p.unop ≫ g) = _
    simp only [Category.id_comp]
    exact Finsupp.lmapDomain_id A A
  map_comp f g := by
    apply NatTrans.ext
    funext i
    apply ModuleCat.hom_ext
    change Finsupp.lmapDomain A A _ =
      (Finsupp.lmapDomain A A _).comp (Finsupp.lmapDomain A A _)
    rw [← Finsupp.lmapDomain_comp]
    congr 1

end
end GLCFaceRepresentable
