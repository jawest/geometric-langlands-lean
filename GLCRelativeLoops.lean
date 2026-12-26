import GLCRelativeEdgeFlags

/-! All based right edges, with the actual simplicial triangle relation.
The base point is the zero chain map. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.RightLoop
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CoherentNerve.Right ConeTrack Moore
variable {k : Type u} [Field k] {A X Y : Ch k}

abbrev E (A X : Ch k) := basedEdges (M A X)
abbrev Loops (A X : Ch k) :=
  {x : (R A X) _⦋1⦌ // ∀ i : Fin 2, (R A X).δ i x = put 0 (0 : (M A X) _⦋0⦌)}

theorem put_face {n : ℕ} (x : (M A X) _⦋n+1⦌) (i : Fin (n+2)) :
    (R A X).δ i (put (n+1) x) = put n (((M A X).δ i).hom x) :=
  (congrFun ((intoRight k A X).naturality (SimplexCategory.δ i).op) (ULift.up x)).symm

theorem get_face {n : ℕ} (x : (R A X) _⦋n+1⦌) (i : Fin (n+2)) :
    ((M A X).δ i).hom (get (n+1) x) = get n ((R A X).δ i x) :=
  congrArg ULift.down (congrFun ((fromRight k A X).naturality (SimplexCategory.δ i).op) x).symm

def encode (x : E A X) : Loops A X := by
  refine ⟨put 1 x.val,fun i => (put_face _ i).trans (congrArg (put 0) ?_)⟩
  fin_cases i
  · exact x.property.1
  exact x.property.2

def decode (x : Loops A X) : E A X := by
  have h (i : Fin 2) : ((M A X).δ i).hom (get 1 x.val) = 0 := by
    rw [get_face,x.property,get_put]
  exact ⟨get 1 x.val,h 0,h 1⟩

theorem decode_encode (x : E A X) : decode (encode x) = x :=
  Subtype.ext (get_put 1 x.val)

theorem encode_decode (x : Loops A X) : encode (decode x) = x :=
  Subtype.ext (put_get_edge x.val)

def unit (A X : Ch k) : Loops A X := encode 0

theorem degenerate : (R A X).σ 0 (put 0 (0 : (M A X) _⦋0⦌)) = (unit A X).val := by
  have h : (R A X).σ 0 (put 0 (0 : (M A X) _⦋0⦌)) =
      put 1 (((M A X).σ 0).hom 0) :=
    (congrFun ((intoRight k A X).naturality (SimplexCategory.σ (0 : Fin 1)).op)
      (ULift.up (0 : (M A X) _⦋0⦌))).symm
  rw [h,map_zero]
  rfl

def Triangle (x y z : Loops A X) : Prop :=
  ∃ t : (R A X) _⦋2⦌, (R A X).δ 0 t = x.val ∧
    (R A X).δ 1 t = y.val ∧ (R A X).δ 2 t = z.val

theorem triangle_iff (x y z : Loops A X) :
    Triangle x y z ↔ ∃ t : (M A X) _⦋2⦌, ((M A X).δ 0).hom t = (decode x).val ∧
      ((M A X).δ 1).hom t = (decode y).val ∧ ((M A X).δ 2).hom t = (decode z).val := by
  constructor
  · rintro ⟨t,a,b,c⟩
    exact ⟨get 2 t, (get_face t 0).trans (congrArg (get 1) a),
      (get_face t 1).trans (congrArg (get 1) b),(get_face t 2).trans (congrArg (get 1) c)⟩
  rintro ⟨t,a,b,c⟩
  refine ⟨put 2 t,?_,?_,?_⟩
  · rw [put_face,a]; exact put_get_edge _
  · rw [put_face,b]; exact put_get_edge _
  · rw [put_face,c]; exact put_get_edge _

def cls (x : Loops A X) : mappingHomology k 1 A X := edgeClass _ (decode x)

theorem onto : Function.Surjective (cls (A:=A) (X:=X)) := by
  intro y
  obtain ⟨x,rfl⟩ := edgeClass_surjective _ y
  exact ⟨encode x,by rw [cls,decode_encode]⟩

theorem unit_cls : cls (unit A X) = 0 := by rw [cls,unit,decode_encode,map_zero]

def Based (x y : Loops A X) := Triangle x y (unit A X)

theorem based_iff (x y : Loops A X) : Based x y ↔ cls x = cls y := by
  rw [Based,triangle_iff,cls,cls,edgeClass_eq_iff_triangle,unit,decode_encode]
  rfl

end GLCFoundations.FilteredField.RightLoop
