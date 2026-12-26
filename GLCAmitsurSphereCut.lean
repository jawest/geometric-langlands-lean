import GLCAmitsurSphereFaces

/-! Actual based spheres modulo tetrahedra, identified naturally with degree −2 cohomology. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
open GLCAmitsurWindow GLCAmitsurLong GLCAmitsurLoop GLCDoldKanLoop Simplicial
open CategoryTheory.Abelian.DoldKan (N)
namespace GLCAmitsurSphere
variable {A : Type u} [CommRing A]
variable {X Y U V : ZCh A}
variable (P : SimplicialObject (ModuleCat.{u} A))

abbrev S (X : ZCh A) := spheres ((DK A).obj X)

def read (X : ZCh A) : S X →ₗ[A] X.homology (-2) :=
  (normal X 2).hom.hom.comp (cls ((DK A).obj X))

theorem surj (X : ZCh A) : Function.Surjective (read X) :=
  (normal X 2).toLinearEquiv.surjective.comp (onto _)

theorem read_eq (x y : S X) :
    read X x = read X y ↔ tetra _ x y 0 0 := by
  exact (normal X 2).toLinearEquiv.injective.eq_iff.trans (relative _ x y)

/-- Membership in this kernel is exactly a normalized 3-simplex boundary. -/
theorem ker_iff (x : S X) :
    x ∈ LinearMap.ker (read X) ↔
      ∃ t : ((DK A).obj X) _⦋3⦌, face ((DK A).obj X) 0 t = x.val ∧
        ∀ i : Fin 3, face ((DK A).obj X) i.succ t = 0 := by
  rw [LinearMap.mem_ker,← bounds]
  exact map_eq_zero_iff _ (normal X 2).toLinearEquiv.injective

def classes (X : ZCh A) : (S X ⧸ LinearMap.ker (read X)) ≃ₗ[A] X.homology (-2) :=
  LinearMap.quotKerEquivOfSurjective _ (surj X)

abbrev push (f : X ⟶ Y) : S X →ₗ[A] S Y := send _ ((DK A).map f)

theorem read_push (f : X ⟶ Y) (x : S X) :
    read Y (push f x) = homologyMap f (-2) (read X x) := by
  exact (congrArg (normal Y 2).hom (natural _ ((DK A).map f) x).symm).trans
    (ConcreteCategory.congr_hom (normal_map f 2) (cls _ x))

def induced (f : X ⟶ Y) :
    (S X ⧸ LinearMap.ker (read X)) →ₗ[A] (S Y ⧸ LinearMap.ker (read Y)) :=
  Submodule.mapQ _ _ (push f) (by
    intro x hx
    change push f x ∈ LinearMap.ker (read Y)
    rw [LinearMap.mem_ker,read_push,LinearMap.mem_ker.mp hx,map_zero])

theorem class_square (f : X ⟶ Y) (x : S X ⧸ LinearMap.ker (read X)) :
    classes Y (induced f x) = homologyMap f (-2) (classes X x) := by
  obtain ⟨z,rfl⟩ := (LinearMap.ker (read X)).mkQ_surjective x
  exact read_push f z

theorem bijective_iff (f : X ⟶ Y) :
    Function.Bijective (induced f) ↔ QuasiIsoAt f (-2) := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let m := homologyMap f (-2)
  constructor
  · intro h
    have he : (⇑m) = classes Y ∘ induced f ∘ (classes X).symm := by
      funext x
      rw [Function.comp_apply,Function.comp_apply,class_square,LinearEquiv.apply_symm_apply]
    have hm : Function.Bijective m := by
      rw [he]
      exact (classes Y).bijective.comp (h.comp (classes X).symm.bijective)
    haveI : Mono m := (ModuleCat.mono_iff_injective _).mpr hm.1
    haveI : Epi m := (ModuleCat.epi_iff_surjective _).mpr hm.2
    exact isIso_of_mono_of_epi m
  · intro h
    have he : (⇑(induced f)) = (classes Y).symm ∘ m ∘ classes X := by
      funext x
      apply (classes Y).injective
      rw [Function.comp_apply,Function.comp_apply,LinearEquiv.apply_symm_apply,class_square]
    have hm : Function.Bijective m := ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
      (ModuleCat.epi_iff_surjective _).mp inferInstance⟩
    rw [he]
    exact (classes Y).symm.bijective.comp (hm.comp (classes X).bijective)

theorem four (x y z w : S X) :
    tetra ((DK A).obj X) x y z w ↔ read X x = read X y - read X z + read X w := by
  rw [← map_sub,← map_add,read_eq,← relative, map_add,map_sub,tetra_iff]

variable (X Y : ZCh A) (B : Type u) [CommRing B] [Algebra A B]
  (a b k : ℤ) [Y.IsStrictlyGE a] (h : b ≤ a+1)

include h in
theorem cut_iso : Function.Bijective (induced (restrictWord X Y B b k)) :=
  (bijective_iff _).mpr (word_at X Y B a b k (-2) (by omega))

include h in
theorem cut_faces (x y z w : S (wordProduct (X⟦k⟧) (Y⟦k⟧) B)) :
    let e := push (restrictWord X Y B b k)
    tetra _ (e x) (e y) (e z) (e w) ↔ tetra _ x y z w := by
  haveI := (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    (word_at X Y B a b k (-2) (by omega))
  have hi := (ModuleCat.mono_iff_injective (homologyMap (restrictWord X Y B b k) (-2))).mp
    inferInstance
  dsimp only
  rw [four,four,read_push,read_push,read_push,read_push,← map_sub,← map_add,hi.eq_iff]

end GLCAmitsurSphere
