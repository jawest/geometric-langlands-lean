import GLCFaceResolution

open CategoryTheory CategoryTheory.Limits
namespace GLCFaceVertex
open GLCSimplexFaces GLCFaceRepresentable GLCFaceResolution
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable (A : Type u) [CommRing A]

theorem vertex_identity (f : level 0 ⟶ level 0) : f = 𝟙 _ := by
  apply Subtype.ext
  letI : Mono f.1 := f.2
  exact SimplexCategory.eq_id_of_mono f.1

theorem no_positive_vertex (n : ℕ) (f : level (n+1) ⟶ level 0) : False := by
  have h := SimplexCategory.le_of_mono (f := f.1) f.2
  change n+1 ≤ 0 at h
  omega

def zeroTermIso :
    ((chains A).obj (level 0)).X 0 ≅ ModuleCat.of A A where
  hom := sumVertices A (level 0)
  inv := ModuleCat.ofHom (Finsupp.lsingle (𝟙 (level 0)))
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro g a
    rw [vertex_identity g]
    change Finsupp.single (𝟙 (level 0))
      (sumVertices A (level 0) (Finsupp.single (𝟙 (level 0)) a)) = _
    rw [sumVertices_single]
    rfl
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change sumVertices A (level 0) (Finsupp.single (𝟙 (level 0)) a) = a
    exact sumVertices_single A (level 0) _ _

theorem positive_isZero (n : ℕ) : IsZero (((chains A).obj (level 0)).X (n+1)) := by
  letI : IsEmpty (level (n+1) ⟶ level 0) := ⟨no_positive_vertex n⟩
  change IsZero (ModuleCat.of A ((level (n+1) ⟶ level 0) →₀ A))
  exact ModuleCat.isZero_of_subsingleton _

/-- At the vertex the augmentation is an actual chain isomorphism. -/
theorem augment_isIso : IsIso (augment A (level 0)) := by
  letI : ∀ n, IsIso ((augment A (level 0)).f n) := by
    intro n
    cases n with
    | zero =>
      rw [augment_degreeZero]
      exact (zeroTermIso A).isIso_hom
    | succ n =>
      let zs := positive_isZero A n
      let zt := HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
        (ModuleCat.of A A) (n+1) (by omega)
      rw [zs.eq_of_src ((augment A (level 0)).f (n+1)) (zs.iso zt).hom]
      infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

end
end GLCFaceVertex
