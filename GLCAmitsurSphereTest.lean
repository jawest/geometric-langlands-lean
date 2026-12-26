import GLCAmitsurSphereCut
import GLCAmitsurSphereDisk

/-! Genuinely nonsplit cover. The newly created class has exact order two and the sum is witnessed by an actual tetrahedron with two prescribed nonzero faces. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 180000
open GLCAmitsurWindow GLCAmitsurLong GLCAmitsurLoop GLCDoldKanLoop Simplicial
open CategoryTheory.Abelian.DoldKan (N)
namespace GLCAmitsurSphere
variable {A : Type u} [CommRing A]
variable {X Y U V : ZCh A}
variable (P : SimplicialObject (ModuleCat.{u} A))

open GLCAmitsurEfface (cover integral_flat)
open GLCAmitsurUnsplit (lowerR)
open GLCAmitsurShiftTest (R)
attribute [local instance 2000] ModuleCat.instLinear
attribute [local instance] integral_flat lowerR above

theorem boundJ : J.IsStrictlyLE 2 := shiftUpper disk 1 (-1)
theorem boundK : K.IsStrictlyLE 2 := by
  letI := boundJ
  exact upper J 2 2

attribute [local instance] boundJ boundK

theorem projJ (i : ℤ) : Projective (J.X i) := projDisk (i + -1)

abbrev src := GLCAmitsurWindow.compare J R cover 0 0 le_rfl
abbrev dst := GLCAmitsurWindow.compare K R cover 0 0 le_rfl
abbrev loss := restrictWord J R cover 2 0
abbrev out := wordProduct (K⟦(0:ℤ)⟧) (R⟦(0:ℤ)⟧) cover
abbrev input := wordProduct (J⟦(0:ℤ)⟧) (R⟦(0:ℤ)⟧) cover

theorem src_iso : IsIso (homologyMap src (-2)) :=
  (quasiIsoAt_iff_isIso_homologyMap src _).mp
    (compare_at J R cover 0 2 0 (-2) projJ le_rfl (by decide))

theorem dst_iso : IsIso (homologyMap dst (-2)) :=
  (quasiIsoAt_iff_isIso_homologyMap dst _).mp
    (compare_at K R cover 0 2 0 (-2) (projective J 2 projJ) le_rfl (by decide))

attribute [local instance] src_iso dst_iso

def mark : out.homology (-2) := homologyMap dst (-2) torsion

theorem no_preimage (y : input.homology (-2)) : homologyMap loss (-2) y ≠ mark := by
  obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective (homologyMap src (-2))).mp inferInstance y
  have e : homologyMap src (-2) ≫ homologyMap loss (-2) =
      homologyMap F (-2) ≫ homologyMap dst (-2) := by
    rw [← homologyMap_comp,← homologyMap_comp]
    exact congrArg (fun f => homologyMap f (-2)) (comparison_square J R cover 0 2 0 le_rfl)
  rw [← ModuleCat.comp_apply,e,ModuleCat.comp_apply]
  exact fun h => absent w ((ModuleCat.mono_iff_injective (homologyMap dst (-2))).mp inferInstance h)

theorem mark_live : mark ≠ 0 := by
  intro h
  exact no_preimage 0 ((map_zero _).trans h.symm)

theorem mark_twice : mark + mark = 0 := by
  unfold mark
  rw [← map_add,twice,map_zero]

def sphere : S out := (surj out mark).choose
theorem value : read out sphere = mark := (surj out mark).choose_spec

theorem nonzero : sphere.val ≠ 0 := by
  intro h
  have t : sphere = 0 := Subtype.ext h
  exact mark_live (value.symm.trans ((congrArg (read out) t).trans (map_zero _)))

theorem sum_fills : tetra ((DK ℤ).obj out) sphere 0 sphere 0 := by
  rw [four,map_zero,value,zero_sub,add_zero]
  exact eq_neg_of_add_eq_zero_left mark_twice

theorem single_fails : ¬ tetra ((DK ℤ).obj out) sphere 0 0 0 := by
  rw [four,map_zero,value,sub_zero,add_zero]
  exact mark_live

/-- On the two-sphere just constructed, a sufficient cut retains the
double filling and still forbids filling a single copy. -/
theorem retained :
    let W := restrictWord K R cover 1 0
    let x := push W sphere
    tetra _ x 0 x 0 ∧ ¬ tetra _ x 0 0 0 := by
  have a := cut_faces K R cover 0 1 0 (by decide) sphere 0 sphere 0
  have b := cut_faces K R cover 0 1 0 (by decide) sphere 0 0 0
  dsimp only at a b
  rw [map_zero] at a b
  exact ⟨a.mpr sum_fills,fun h => single_fails (b.mp h)⟩

theorem no_lift (x : S input) :
    ¬ tetra ((DK ℤ).obj out) (push loss x) sphere 0 0 := by
  rw [← read_eq,read_push,value]
  exact no_preimage _

theorem sharp_two :
    Function.Bijective (induced (restrictWord J R cover 1 0)) ∧
      ¬ Function.Surjective (induced loss) := by
  refine ⟨cut_iso J R cover 0 1 0 (by decide),?_⟩
  intro h
  obtain ⟨y,hy⟩ := h ((classes out).symm mark)
  have t := class_square loss y
  rw [hy,LinearEquiv.apply_symm_apply] at t
  exact no_preimage _ t.symm

end GLCAmitsurSphere
