import GLCAmitsurOrdinaryResolution

/-! A specified chain homotopy gives an actual word edge. The normalized
degree −1 coordinate recovers exactly its image under the strict embedding. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom
open GLCAmitsurIntrinsic GLCAmitsurEnriched GLCAmitsurRoof
noncomputable section
universe u v
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurInvert
variable {A : Type u} [CommRing A]
open GLCAmitsurOrdinary CochainComplex.HomComplex

section
variable {I : Type v} (C : DgModel.{u,u,v} A I) (i j : I)
variable (x y : V C i j) (a : (C.hom i j).X (-1))

def anchored : (space C i j) _⦋1⦌ :=
  let S := space C i j
  let t := edge C i j a
  t + (S.σ 0).hom (y - (S.δ 1).hom t)

theorem read_anchored : (topRead C i j 1).hom (anchored C i j y a) = a := by
  unfold anchored
  dsimp only
  rw [map_add,read_edge,topRead_degenerate,add_zero]

theorem start : ((space C i j).δ 1).hom (anchored C i j y a) = y := by
  let S := space C i j
  unfold anchored
  dsimp only
  rw [map_add,show (S.δ 1).hom ((S.σ 0).hom _) = _ from GLCAmitsurLoop.ds1 S _]
  abel

theorem finish (h : ((C.hom i j).d (-1) 0).hom a =
    (cycle C i j x).val - (cycle C i j y).val) :
    ((space C i j).δ 0).hom (anchored C i j y a) = x := by
  have e := difference C i j (anchored C i j y a)
  rw [start,read_anchored,h] at e
  exact cycle_inj C i j (Subtype.ext (sub_left_inj.mp e))

end

variable (B : Type u) [CommRing B] [Algebra A B] (E F G : Objects A)
variable {f g : E.val ⟶ F.val} (h : Homotopy f g)

def path : (space (model A B) E.val F.val) _⦋1⦌ :=
  ((send (strictDG A B) E F).app (op ⦋1⦌)).hom
    (anchored (source A) E F (point E F g) (Cochain.ofHomotopy h))

theorem path_read :
    (topRead (model A B) E.val F.val 1).hom (path B E F h) =
      (((strictDG A B).map E F).f (-1)).hom (Cochain.ofHomotopy h) := by
  refine (send_read (strictDG A B) E F (anchored (source A) E F
    (point E F g) (Cochain.ofHomotopy h))).trans ?_
  exact congrArg (((strictDG A B).map E F).f (-1)).hom (read_anchored _ _ _ _ _)

theorem path_start :
    ((space (model A B) E.val F.val).δ 1).hom (path B E F h) = represented B E F g := by
  refine (send_simplex (strictDG A B) E F (SimplexCategory.δ 1) _).trans ?_
  exact congrArg ((send (strictDG A B) E F).app (op ⦋0⦌)).hom (start _ _ _ _ _)

theorem point_read (u : E.val ⟶ F.val) :
    (cycle (source A) E F (point E F u)).val = Cochain.ofHom u :=
  read_vertex _ _ _ _ _

theorem path_finish :
    ((space (model A B) E.val F.val).δ 0).hom (path B E F h) = represented B E F f := by
  refine (send_simplex (strictDG A B) E F (SimplexCategory.δ 0) _).trans ?_
  apply congrArg ((send (strictDG A B) E F).app (op ⦋0⦌)).hom
  apply finish
  rw [point_read,point_read]
  exact δ_ofHomotopy h

theorem product (u : E.val ⟶ F.val) (v : F.val ⟶ G.val) :
    multiply (model A B) E.val F.val G.val (represented B F G v) (represented B E F u) =
      represented B E G (u ≫ v) := by
  have e : multiply (source A) E F G (point F G v) (point E F u) = point E G (u ≫ v) := by
    apply cycle_inj (source A) E G
    apply Subtype.ext
    change (topRead (source A) E G 0).hom (multiply (source A) E F G (point F G v) (point E F u)) =
      (topRead (source A) E G 0).hom (point E G (u ≫ v))
    rw [multiply_read,sumCuts_zero,back_full,front_full,op_id,CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id,ModuleCat.hom_id,ModuleCat.hom_id,LinearMap.id_apply,
      LinearMap.id_apply,point,point,point,read_vertex,read_vertex,read_vertex]
    exact (Cochain.ofHom_comp u v).symm
  apply cycle_inj (model A B) E.val G.val
  apply Subtype.ext
  refine (send_cut (strictDG A B) E F G (point E F u) (point F G v)).symm.trans ?_
  rw [e]
  rfl

theorem unit : represented B E E (𝟙 E.val) = identitySimplex (model A B) E.val 0 := by
  apply cycle_inj
  apply Subtype.ext
  refine (send_read (strictDG A B) E E (point E E (𝟙 E.val))).trans ?_
  rw [point,read_vertex]
  exact ((strictDG A B).map_id E).trans (read_identityZero (model A B) E.val).symm

end GLCAmitsurInvert
