import GLCFaceDegenerateQuotient
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

open CategoryTheory Opposite
namespace GLCFaceFullRepresentable
open GLCSimplexFaces GLCFaceDegenerateQuotient
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable (A : Type u) [CommRing A]

def full (i : Faces) : SimplicialObject (ModuleCat.{u} A) where
  obj p := ModuleCat.of A ((p.unop ⟶ i.obj) →₀ A)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain A A (fun g => f.unop ≫ g))
  map_id p := by
    apply ModuleCat.hom_ext
    change Finsupp.lmapDomain A A (fun g : p.unop ⟶ i.obj => 𝟙 p.unop ≫ g) = _
    simp only [Category.id_comp]
    exact Finsupp.lmapDomain_id A A
  map_comp f g := by
    apply ModuleCat.hom_ext
    change Finsupp.lmapDomain A A _ =
      (Finsupp.lmapDomain A A _).comp (Finsupp.lmapDomain A A _)
    rw [← Finsupp.lmapDomain_comp]
    congr 1

abbrev fullChains (i : Faces) : ChainComplex (ModuleCat.{u} A) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} A)).obj (full A i)

theorem full_face_single (i : Faces) (n : ℕ) (j : Fin (n+2))
    (g : SimplexCategory.mk (n+1) ⟶ i.obj) (a : A) :
    (full A i).δ j (Finsupp.single g a) = Finsupp.single (SimplexCategory.δ j ≫ g) a :=
  Finsupp.mapDomain_single

theorem full_d_single (i : Faces) (n : ℕ)
    (g : SimplexCategory.mk (n+1) ⟶ i.obj) (a : A) :
    (fullChains A i).d (n+1) n (Finsupp.single g a) =
      ∑ j : Fin (n+2), (-1 : ℤ)^j.val • Finsupp.single (SimplexCategory.δ j ≫ g) a := by
  change (AlgebraicTopology.AlternatingFaceMapComplex.obj (full A i)).d (n+1) n _ = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  change (∑ j : Fin (n+2), (-1 : ℤ)^j.val • (full A i).δ j).hom _ = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change (-1 : ℤ)^j.val • (full A i).δ j (Finsupp.single g a) = _
  rw [full_face_single]

theorem project_monic_single (p i : Faces) (g : p ⟶ i) (a : A) :
    project A p i (Finsupp.single g.1 a) = Finsupp.single g a := by
  have h := DFunLike.congr_fun
    (project_split A p i) (Finsupp.single g a)
  change project A p i (Finsupp.mapDomain Subtype.val (Finsupp.single g a)) = _ at h
  rwa [Finsupp.mapDomain_single] at h

theorem project_nonmonic_single (p i : Faces) (g : p.obj ⟶ i.obj)
    (hg : ¬Mono g) (a : A) : project A p i (Finsupp.single g a) = 0 := by
  have h : Finsupp.single g a ∈ degenerate A p i := Finsupp.single_mem_supported A a hg
  rw [← ker_project] at h
  exact h

end
end GLCFaceFullRepresentable
