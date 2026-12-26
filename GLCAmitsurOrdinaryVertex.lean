import GLCAmitsurUnsplitDK
import GLCDgHZero

/-! The H⁰ quotient is the actual vertex quotient by simplicial edges.
Composition on it is induced by the given simplicial tensor map. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom
open GLCAmitsurIntrinsic GLCAmitsurEnriched GLCAmitsurRoof
noncomputable section
universe u v
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurOrdinary
variable {A : Type u} [CommRing A]
open AlgebraicTopology.DoldKan
variable {I : Type v} (C : DgModel.{u,u,v} A I) (i j k : I)

abbrev V := (space C i j) _⦋0⦌
abbrev arrows := C.hZeroObj i ⟶ C.hZeroObj j

def cycle (x : V C i j) : C.CyclesZero i j :=
  ⟨(topRead C i j 0).hom x, by
    change (topRead C i j 0 ≫ (C.hom i j).d 0 1).hom x = 0
    rw [topRead,Category.assoc,Category.assoc,read_closed,Limits.comp_zero,Limits.comp_zero]
    rfl⟩

theorem cycle_inj : Function.Injective (cycle C i j) := by
  haveI : IsIso (project (space C i j) 0) :=
    ⟨includeN (space C i j) 0, by rw [project_includeN,PInfty_f_0]; rfl, includeN_project _ _⟩
  haveI : Mono (topRead C i j 0) := by unfold topRead; infer_instance
  intro x y e
  exact (ModuleCat.mono_iff_injective (topRead C i j 0)).mp inferInstance (congrArg Subtype.val e)

def component (x : V C i j) : arrows C i j := C.hZeroClass (cycle C i j x)

theorem onto : Function.Surjective (component C i j) := by
  intro f
  obtain ⟨a,rfl⟩ := Quotient.exists_rep (s := C.boundarySetoid i j) f
  exact ⟨vertex C i j a.val a.property,
    congrArg C.hZeroClass (show cycle C i j _ = a from Subtype.ext (read_vertex _ _ _ _ _))⟩

theorem difference (t : (space C i j) _⦋1⦌) :
    (cycle C i j (((space C i j).δ 0).hom t)).val -
      (cycle C i j (((space C i j).δ 1).hom t)).val =
      ((C.hom i j).d (-1) 0).hom ((topRead C i j 1).hom t) := by
  let S := space C i j
  have e : AlternatingFaceMapComplex.objD S 0 = S.δ 0 - S.δ 1 := by
    simp [AlternatingFaceMapComplex.objD,Fin.sum_univ_two,sub_eq_add_neg]
  have h : (S.δ 0 - S.δ 1) ≫ topRead C i j 0 =
      topRead C i j 1 ≫ (C.hom i j).d (-1) 0 := by
    rw [← e,topRead,topRead,← Category.assoc,project_d,Category.assoc]
    erw [← Category.assoc (HomologicalComplex.d _ _ _), ← (iso C i j).hom.comm]
    erw [Category.assoc,TruncatedHom.read_d]
    simp only [Category.assoc]
    rfl
  rw [Preadditive.sub_comp] at h
  exact congrArg (fun f => ModuleCat.Hom.hom f t) h

theorem component_iff (x y : V C i j) :
    component C i j x = component C i j y ↔
      ∃ t : (space C i j) _⦋1⦌, ((space C i j).δ 0).hom t = x ∧
        ((space C i j).δ 1).hom t = y := by
  rw [component,component,DgModel.hZeroClass_eq_iff]
  let S := space C i j
  constructor
  · rintro ⟨a,ha⟩
    let t := edge C i j a
    have h := difference C i j t
    rw [show (topRead C i j 1).hom t = a from read_edge _ _ _ _] at h
    have e : (S.δ 0).hom t - (S.δ 1).hom t + y = x := by
      apply cycle_inj
      apply Subtype.ext
      rw [ha,← h]
      change (topRead C i j 0).hom (_ - _ + _) = _
      rw [map_add,map_sub]
      rfl
    refine ⟨t + (S.σ 0).hom (y - (S.δ 1).hom t),?_,?_⟩
    · change (S.δ 0).hom _ = x
      rw [map_add,show (S.δ 0).hom ((S.σ 0).hom _) = _ from GLCAmitsurLoop.ds0 S _,← e]
      abel
    · change (S.δ 1).hom _ = y
      rw [map_add,show (S.δ 1).hom ((S.σ 0).hom _) = _ from GLCAmitsurLoop.ds1 S _]
      abel
  · rintro ⟨t,rfl,rfl⟩
    exact ⟨_,sub_eq_iff_eq_add.mp (difference C i j t)⟩

theorem component_mul (x : V C i j) (y : V C j k) :
    component C i k (multiply C i j k y x) = component C i j x ≫ component C j k y := by
  change C.hZeroClass (cycle C i k (multiply C i j k y x)) =
    C.hZeroClass (C.cycleComp (cycle C i j x) (cycle C j k y))
  apply congrArg (fun a : C.CyclesZero i k => C.hZeroClass a)
  apply Subtype.ext
  change (topRead C i k 0).hom (multiply C i j k y x) = _
  rw [multiply_read,sumCuts_zero,back_full,front_full,op_id,CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id,ModuleCat.hom_id,ModuleCat.hom_id,LinearMap.id_apply,
    LinearMap.id_apply]
  rfl

theorem component_unit :
    component C i i (identitySimplex C i 0) = 𝟙 (C.hZeroObj i) :=
  congrArg (fun a : C.CyclesZero i i => C.hZeroClass a)
    (show cycle C i i _ = C.cycleId i from Subtype.ext (read_identityZero C i))

end GLCAmitsurOrdinary
