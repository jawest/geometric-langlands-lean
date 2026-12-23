import GLCFaceNormalizedQuotient
import GLCFaceFullContraction
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.Homotopy

open CategoryTheory CategoryTheory.Preadditive
namespace GLCFaceNormalizedContraction
open GLCSimplexFaces GLCFaceDegenerateQuotient GLCFaceFullRepresentable
open GLCFaceNormalizedQuotient GLCFaceFullContraction GLCFaceResolution GLCFacePrependMap
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable (A : Type u) [CommRing A]

def normShift (i : Faces) (n : ℕ) : ((chains A).obj i).X n ⟶ ((chains A).obj i).X (n+1) :=
  ModuleCat.ofHom ((project A (level (n+1)) i).comp
    ((shiftLinear A i n).comp (inject A (level n) i)))

def fullShift (i : Faces) (n : ℕ) : (fullChains A i).X n ⟶ (fullChains A i).X (n+1) :=
  ModuleCat.ofHom (shiftLinear A i n)

theorem quotient_shift (i : Faces) (n : ℕ) :
    (quotientChain A i).f n ≫ normShift A i n = fullShift A i n ≫ (quotientChain A i).f (n+1) := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro g a
  change normShift A i n (project A (level n) i (Finsupp.single g a)) =
    project A (level (n+1)) i (shiftLinear A i n (Finsupp.single g a))
  by_cases hg : Mono g
  · let α : level n ⟶ i := ⟨g,hg⟩
    have h := project_monic_single A (level n) i α a
    change project A (level n) i (Finsupp.single g a) = Finsupp.single α a at h
    rw [h]
    change project A (level (n+1)) i
      (shiftLinear A i n (Finsupp.mapDomain Subtype.val (Finsupp.single α a))) = _
    rw [Finsupp.mapDomain_single]
  · rw [project_nonmonic_single A (level n) i g hg, map_zero, shift_single]
    exact (project_nonmonic_single A (level (n+1)) i (shift g)
      (fun h => hg ((shift_nondegenerate_iff g).mp h).1) a).symm

theorem full_positive (i : Faces) (n : ℕ) :
    fullShift A i (n+1) ≫ (fullChains A i).d (n+2) (n+1) +
      (fullChains A i).d (n+1) n ≫ fullShift A i n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro α a
  exact boundary_shift_positive A i n α a

theorem norm_positive (i : Faces) (n : ℕ) :
    normShift A i (n+1) ≫ ((chains A).obj i).d (n+2) (n+1) +
      ((chains A).obj i).d (n+1) n ≫ normShift A i n = 𝟙 _ := by
  let Q := quotientChain A i
  haveI : Epi (Q.f (n+1)) := (ModuleCat.epi_iff_surjective _).mpr (quotient_surjective A i (n+1))
  apply (cancel_epi (Q.f (n+1))).mp
  rw [comp_add, Category.comp_id]
  rw [← Category.assoc, quotient_shift, Category.assoc, Q.comm,
    ← Category.assoc (Q.f (n+1)), Q.comm, Category.assoc, quotient_shift,
    ← Category.assoc, ← Category.assoc, ← add_comp, full_positive, Category.id_comp]

def vertex (i : Faces) : level 0 ⟶ i :=
  ⟨zeroVertex i, SimplexCategory.mono_iff_injective.mpr
    (fun x y _ => Subsingleton.elim (α := Fin 1) x y)⟩

def sectionMap (i : Faces) :
    (ChainComplex.single₀ (ModuleCat.{u} A)).obj (ModuleCat.of A A) ⟶ (chains A).obj i :=
  (ChainComplex.fromSingle₀Equiv _ _).symm (ModuleCat.ofHom (Finsupp.lsingle (vertex i)))

theorem section_zero (i : Faces) :
    (sectionMap A i).f 0 = ModuleCat.ofHom (Finsupp.lsingle (vertex i)) :=
  ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _

theorem section_succ (i : Faces) (n : ℕ) :
    (sectionMap A i).f (n+1) = 0 := rfl

theorem section_augment (i : Faces) :
    sectionMap A i ≫ augment A i = 𝟙 _ := by
  apply (ChainComplex.fromSingle₀Equiv _ _).injective
  change (sectionMap A i).f 0 ≫ (augment A i).f 0 = 𝟙 _
  rw [section_zero, augment_degreeZero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact sumVertices_single A i (vertex i) a

theorem norm_bottom (i : Faces) :
    normShift A i 0 ≫ ((chains A).obj i).d 1 0 +
      (augment A i).f 0 ≫ (sectionMap A i).f 0 = 𝟙 _ := by
  let Q := quotientChain A i
  haveI : Epi (Q.f 0) := (ModuleCat.epi_iff_surjective _).mpr (quotient_surjective A i 0)
  apply (cancel_epi (Q.f 0)).mp
  rw [comp_add, Category.comp_id, ← Category.assoc, quotient_shift, Category.assoc, Q.comm]
  rw [augment_degreeZero, section_zero]
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro α a
  change project A (level 0) i
      ((fullChains A i).d 1 0 (shiftLinear A i 0 (Finsupp.single α a))) +
    Finsupp.single (vertex i) (sumVertices A i (project A (level 0) i (Finsupp.single α a))) =
      project A (level 0) i (Finsupp.single α a)
  let v : level 0 ⟶ i := ⟨α, SimplexCategory.mono_iff_injective.mpr
    (fun x y _ => Subsingleton.elim (α := Fin 1) x y)⟩
  rw [boundary_shift_zero, map_sub]
  have hx := project_monic_single A (level 0) i v a
  have hy := project_monic_single A (level 0) i (vertex i) a
  change project A (level 0) i (Finsupp.single α a) = Finsupp.single v a at hx
  change project A (level 0) i (Finsupp.single (zeroVertex i) a) =
    Finsupp.single (vertex i) a at hy
  rw [hx,hy,sumVertices_single,sub_add_cancel]

/-- Pointwise contraction of the normalized representable, without
asserting that the choice of vertex is natural. The augmentation is natural. -/
def contraction (i : Faces) :
    Homotopy (𝟙 ((chains A).obj i)) (augment A i ≫ sectionMap A i) where
  hom n m := if h : n+1=m then normShift A i n ≫ eqToHom (by rw [h]) else 0
  zero n m h := dif_neg h
  comm n := by
    cases n with
    | zero =>
      rw [Homotopy.prevD_chainComplex, Homotopy.dNext_zero_chainComplex, zero_add]
      simpa only [dif_pos rfl, eqToHom_refl, Category.comp_id, HomologicalComplex.comp_f,
        HomologicalComplex.id_f] using (norm_bottom A i).symm
    | succ n =>
      rw [Homotopy.prevD_chainComplex, Homotopy.dNext_succ_chainComplex]
      simp only [dif_pos rfl, eqToHom_refl, Category.comp_id, HomologicalComplex.comp_f,
        HomologicalComplex.id_f, section_succ, Limits.comp_zero, add_zero]
      simp only [dif_pos True.intro]
      exact (norm_positive A i n).symm.trans (add_comm _ _)

def homotopyEquiv (i : Faces) :
    HomotopyEquiv ((chains A).obj i)
      ((ChainComplex.single₀ (ModuleCat.{u} A)).obj (ModuleCat.of A A)) where
  hom := augment A i
  inv := sectionMap A i
  homotopyHomInvId := (contraction A i).symm
  homotopyInvHomId := Homotopy.ofEq (section_augment A i)

end
end GLCFaceNormalizedContraction
