import GLCAmitsurRefineTest
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import GLCAmitsurTurnsCut

/-! Over the linearly nonsplit integral cover, discard a genuine degree −1 summand and retain the order-two loop. Cutting the identity disk too high fails on the path group. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 290000
set_option synthInstance.maxHeartbeats 180000
open GLCAmitsurWindow GLCAmitsurLong GLCAmitsurLoop GLCDoldKanLoop Simplicial
open CategoryTheory.Abelian.DoldKan (N)
namespace GLCAmitsurTurns
variable {A : Type u} [CommRing A]
variable {X Y U V : ZCh A}

open GLCAmitsurEfface (cover integral_flat)
open GLCAmitsurRoofTest (target line line_projective)
open GLCAmitsurUnsplit (L projL lowerR upperL loopEdge loop_live loop_order)
open GLCAmitsurShiftTest (R)
attribute [local instance] integral_flat lowerR upperL

abbrev extra : ZCh ℤ := (single _ (ComplexShape.up ℤ) (-1)).obj line
abbrev enlarged := L ⊞ extra

theorem drops :
    ¬ IsZero (enlarged.X (-1)) ∧ IsZero ((tail enlarged 0).X (-1)) := by
  refine ⟨fun h => ?_,by
    haveI := lower enlarged 0
    exact (tail enlarged 0).isZero_of_isStrictlyGE 0 (-1) (by decide)⟩
  have e := congrArg (fun f : extra ⟶ extra => f.f (-1))
    (show (biprod.inr : extra ⟶ enlarged) ≫ biprod.snd = 𝟙 extra from biprod.inr_snd)
  dsimp only at e
  rw [comp_f,id_f,h.eq_of_tgt ((biprod.inr : extra ⟶ enlarged).f (-1)) 0,zero_comp] at e
  let i := singleObjXSelf (ComplexShape.up ℤ) (-1) line
  have t := congrArg (fun z => i.inv ≫ z ≫ i.hom) e
  dsimp only at t
  rw [zero_comp,comp_zero,Category.id_comp,Iso.inv_hom_id] at t
  exact zero_ne_one (show (0:ℤ) = 1 from ConcreteCategory.congr_hom t (1:ℤ))

theorem ceiling : enlarged.IsStrictlyLE 1 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  apply IsZero.of_iso _ (biprodXIso L extra i)
  rw [IsZero.iff_id_eq_zero]
  apply biprod.hom_ext
  · exact (L.isZero_of_isStrictlyLE 1 i hi).eq_of_tgt _ _
  · exact (isZero_single_obj_X (ComplexShape.up ℤ) (-1) line i (by omega)).eq_of_tgt _ _

theorem projectives (i : ℤ) : Projective (enlarged.X i) := by
  haveI := projL i
  haveI : Projective (extra.X i) := by
    by_cases h : i = -1
    · subst i
      exact Projective.of_iso (singleObjXSelf (ComplexShape.up ℤ) (-1) line).symm line_projective
    exact (isZero_single_obj_X (ComplexShape.up ℤ) (-1) line i h).projective
  exact Projective.of_iso (biprodXIso L extra i).symm inferInstance

attribute [local instance] ceiling

theorem retract (f : U ⟶ X) (s : X ⟶ U) (h : s ≫ f = 𝟙 X) (Y : ZCh A) :
    Function.Injective (homologyMap (N.map ((DK A).map (precompose (R:=A) (G:=Y) f))) 1) := by
  let m := precompose (R:=A) (G:=Y) f
  let r := precompose (R:=A) (G:=Y) s
  have e : m ≫ r = 𝟙 _ := by rw [show m ≫ r = _ from (precompose_comp s f).symm,h,precompose_id]
  intro x y t
  have u := congrArg (homologyMap (N.map ((DK A).map r)) 1) t
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← homologyMap_comp,
    ← Functor.map_comp,← Functor.map_comp,e,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,homologyMap_id] at u
  exact u

attribute [local instance 2000] ModuleCat.instLinear
abbrev old := before enlarged R cover (-1)
abbrev newSpace := after enlarged R cover 0 (-1)
abbrev restrictLoop := cut enlarged R cover 0 (-1)
abbrev baseMap := (DK ℤ).map (precompose (R:=ℤ) (G:=R) (biprod.fst : enlarged ⟶ L))
abbrev comparison := (DK ℤ).map
  (GLCAmitsurWindow.compare enlarged R cover 0 (-1) (by decide))
def e : basedEdges old := mapBasedEdge _ comparison (mapBasedEdge _ baseMap loopEdge)
def restricted := mapBasedEdge _ restrictLoop e

theorem survives : edgeClass old e ≠ 0 := by
  haveI := (norm_iff (GLCAmitsurWindow.compare enlarged R cover 0 (-1) (by decide))).mpr
    (compare_at enlarged R cover 0 1 (-1) (-1) projectives (by decide) (by decide))
  intro h
  apply loop_live
  apply retract (biprod.fst : enlarged ⟶ L) biprod.inl biprod.inl_fst R
  apply (ModuleCat.mono_iff_injective (homologyMap (N.map comparison) 1)).mp inferInstance
  rw [map_zero,map_zero]
  exact (congrArg (homologyMap (N.map comparison) 1)
    (edgeClass_naturality _ baseMap loopEdge)).trans ((edgeClass_naturality _ comparison _).trans h)

theorem doubled : edgeClass old e + edgeClass old e = 0 := by
  have h := congrArg (homologyMap (N.map comparison) 1) (congrArg
    (homologyMap (N.map baseMap) 1) loop_order)
  have t : homologyMap (N.map comparison) 1
      (homologyMap (N.map baseMap) 1 (edgeClass GLCAmitsurUnsplit.X loopEdge)) = edgeClass old e :=
    (congrArg (homologyMap (N.map comparison) 1)
      (edgeClass_naturality _ baseMap loopEdge)).trans (edgeClass_naturality _ comparison _)
  rw [map_add,map_add,map_zero,map_zero,t] at h
  exact h

theorem noniso :
    ¬ Function.Bijective (piMap (cut disk target cover 1 0)) :=
  fun h => sharp.2.2 ((cut_iff disk target cover 1 0).mp h)

theorem actual_double :
    ∃ t : old _⦋2⦌, D old 2 t = e.val ∧ D old 0 t = e.val ∧ D old 1 t = 0 ∧
      D newSpace 2 (restrictLoop.app (Opposite.op ⦋2⦌) t) = restricted.val ∧
      D newSpace 0 (restrictLoop.app (Opposite.op ⦋2⦌) t) = restricted.val ∧
      D newSpace 1 (restrictLoop.app (Opposite.op ⦋2⦌) t) = 0 := by
  obtain ⟨t,h₂,h₀,h₁⟩ := (triangle_iff old e e 0).mpr (by
    rw [← turn_add,turn_eq,map_add,doubled,map_zero])
  change D old 1 t = 0 at h₁
  refine ⟨t,h₂,h₀,h₁,?_,?_,?_⟩
  · rw [send_face,h₂]
    rfl
  · rw [send_face,h₀]
    rfl
  · rw [send_face,h₁,map_zero]

theorem no_single : ¬ fills newSpace 0 restricted 0 := by
  have h := cut_triangle enlarged R cover 0 0 (-1) le_rfl 0 e 0
  dsimp only at h
  rw [map_zero] at h
  intro t
  have q := (triangle_iff old 0 e 0).mp (h.mp t)
  rw [← turn_add,zero_add,turn_eq,map_zero] at q
  exact survives q

theorem order_two : turn newSpace restricted ≠ 1 ∧
    turn newSpace restricted * turn newSpace restricted = 1 := by
  have h : turn newSpace 0 = 1 := CategoryTheory.Aut.ext (loop_zero _)
  constructor
  · intro t
    apply no_single
    exact (triangle_iff newSpace 0 restricted 0).mpr (by rw [t,mul_one])
  · obtain ⟨t,_,_,_,h₂,h₀,h₁⟩ := actual_double
    rw [← h]
    exact (triangle_iff newSpace restricted restricted 0).mp
      ⟨restrictLoop.app (Opposite.op ⦋2⦌) t,h₂,h₀,h₁⟩

end GLCAmitsurTurns
