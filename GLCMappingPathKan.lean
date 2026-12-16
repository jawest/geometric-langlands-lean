import GLCMappingFiber
import GLCRelativeKan
import GLCPathBoundary

/-!
# Based paths for the simplicial mapping pullback

Transfer the positive-degree sections along the Dold–Kan counit.
The path projection is a Kan fibration. Its source extends every
simplicial boundary by acyclicity. The pin does not supply the
Quillen weak equivalences of simplicial sets.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite
open SSet.modelCategoryQuillen
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.ConnectiveFiber
open SimplicialModule
variable {k : Type u} [Field k]
variable {A B : CochainComplex (ModuleCat.{u} k) ℤ} (p : A ⟶ B)
local notation "Γ" => Abelian.DoldKan.Γ
local notation "N" => Abelian.DoldKan.N

/-- Dold–Kan takes the fiber projection to a map surjective in every
positive normalized degree, without a degree-zero hypothesis. -/
theorem gamma_projection_surjective (n : ℕ) :
    Function.Surjective (((N).map ((Γ).map (projection p))).f (n + 1)).hom := by
  let e := (Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).counitIso
  let a := e.app (fiber p)
  let b := e.app (tr.obj A)
  let s := b.hom.f (n + 1) ≫ sectionAt p n ≫ a.inv.f (n + 1)
  have he : a.inv ≫ (N).map ((Γ).map (projection p)) = projection p ≫ b.inv :=
    e.inv.naturality (projection p) |>.symm
  have hs : s ≫ ((N).map ((Γ).map (projection p))).f (n + 1) = 𝟙 _ := by
    unfold s
    rw [Category.assoc, Category.assoc, ← HomologicalComplex.comp_f,
      he, HomologicalComplex.comp_f, ← Category.assoc (sectionAt p n),
      sectionAt_projection, Category.id_comp, ← HomologicalComplex.comp_f, Iso.hom_inv_id,
      HomologicalComplex.id_f]
  exact fun x => ⟨s.hom x, congrArg (fun f => ModuleCat.Hom.hom f x) hs⟩

theorem gamma_projection_fibration :
    HomotopicalAlgebra.Fibration (underlyingMap ((Γ).map (projection p))) :=
  fibration_of_moore_surjective _ (gamma_projection_surjective p)

variable (T : CochainComplex (ModuleCat.{u} k) ℤ)

theorem path_fibration :
    HomotopicalAlgebra.Fibration (underlyingMap ((Γ).map (projection (𝟙 T)))) :=
  gamma_projection_fibration (𝟙 T)

theorem path_normalization_acyclic :
    ((N).obj ((Γ).obj (fiber (𝟙 T)))).Acyclic := by
  intro i
  exact ((path_acyclic T) i).of_iso
    ((Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).counitIso.app _).symm

theorem path_boundary_rlp :
    I.rlp (terminal.from (underlying ((Γ).obj (fiber (𝟙 T))))) :=
  Boundary.terminal_rlp _ (path_normalization_acyclic T)

end GLCFoundations.ConnectiveFiber

namespace GLCFoundations.MappingFiber
open SimplicialModule
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
variable (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ}
variable (f : F ⟶ G) [HomologicalComplex.HasHomotopyCofiber f]

/-- The restriction from the mapping object of the cone is itself
a Kan fibration, by base change along precomposition. -/
theorem restriction_fibration :
    HomotopicalAlgebra.Fibration (underlyingMap (restrict k T (CochainComplex.mappingCone.inr f))) := by
  rw [fibration_iff]
  exact J.rlp.of_isPullback (sset_pullback k T f).flip
    ((fibration_iff _).mp (ConnectiveFiber.path_fibration (linearHomComplex k F T)))

end GLCFoundations.MappingFiber
