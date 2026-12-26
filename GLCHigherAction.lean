import GLCHigherBased
import GLCHigherHorn
import Mathlib.Algebra.Equiv.TransferInstance

/-! The based group law realized by the ordered horn, and induced
homomorphisms from the actual maps on right mapping spaces. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open MonoidalCategory Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.HigherRight
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CoherentNerve.Right ConeTrack Moore
variable {k : Type u} [Field k] {A X Y : Ch k}


variable {n : ℕ} {B : Ch k}

instance (A X : Ch k) (n : ℕ) : AddCommGroup (Classes A X n) :=
  (classify A X n).addCommGroup

def groupIso (A X : Ch k) (n : ℕ) : Classes A X n ≃+ mappingHomology k (n+1) A X :=
  (classify A X n).addEquiv

theorem classify_add (x y : Classes A X n) :
    classify A X n (x+y) = classify A X n x + classify A X n y :=
  map_add (groupIso A X n) x y

theorem zero_name : name (unit A X n) = 0 := by
  apply (groupIso A X n).injective
  rw [map_zero]
  exact unit_cls

def Horn (x y z : S A X n) : Prop :=
  ∃ t : (R A X) _⦋n+2⦌, (R A X).δ 0 t = y.val ∧ (R A X).δ 1 t = z.val ∧
    (R A X).δ (1 : Fin (n+2)).succ t = x.val ∧
    ∀ j, j ≠ 0 → j ≠ 1 → j ≠ (1 : Fin (n+2)).succ → (R A X).δ j t = zeroAt A X (n+1)

theorem horn_sum {x y z : S A X n} (h : Horn x y z) : name x + name y = name z := by
  apply (classify A X n).injective
  rw [classify_add,classify_name,classify_name,classify_name]
  apply (HigherMoore.horn (M A X) (decode x) (decode y) (decode z)).mp
  obtain ⟨t,a,b,c,d⟩ := h
  refine ⟨get _ t,?_,?_,?_,?_⟩
  · rw [get_face,a]; rfl
  · rw [get_face,b]; rfl
  · rw [get_face,c]; rfl
  intro j r s v
  rw [get_face,d _ r s v,zeroAt,get_put]

theorem sum_horn (x y z : S A X n) (h : name x + name y = name z) :
    Horn (encode (decode x)) (encode (decode y)) (encode (decode z)) := by
  have w := congrArg (classify A X n) h
  rw [classify_add,classify_name,classify_name,classify_name] at w
  obtain ⟨t,a,b,c,d⟩ := (HigherMoore.horn (M A X) (decode x) (decode y) (decode z)).mpr w
  refine ⟨put _ t,?_,?_,?_,?_⟩
  · rw [put_face,a]; rfl
  · rw [put_face,b]; rfl
  · rw [put_face,c]; rfl
  intro j r s v
  rw [put_face,d _ r s v]

theorem product (x y z : S A X n) : name x + name y = name z ↔
    ∃ x' y' z' : S A X n, Based x x' ∧ Based y y' ∧ Based z z' ∧ Horn x' y' z' := by
  constructor
  · exact fun e => ⟨_,_,_,encode_decode x,encode_decode y,encode_decode z,sum_horn x y z e⟩
  rintro ⟨a,b,c,u,v,w,h⟩
  rw [(name_eq _ _).mpr u,(name_eq _ _).mpr v,(name_eq _ _).mpr w]
  exact horn_sum h

open SimplicialModule
def actual (f : M A X ⟶ M B Y) : R A X ⟶ R B Y :=
  letI := mappingSimplicialCategory (A:=ModuleCat.{u} k) k
  changeHom (X:=A) (Y:=X) (X':=B) (Y':=Y) (underlyingMap f)

theorem actual_zero (f : M A X ⟶ M B Y) (n : ℕ) :
    (actual f).app _ (zeroAt A X n) = zeroAt B Y n := by
  letI := mappingSimplicialCategory (A:=ModuleCat.{u} k) k
  have h := Right.toRight_natural (X:=A) (Y:=X) (X':=B) (Y':=Y) (underlyingMap f)
  have e : put n (((f.app (op ⦋n⦌)).hom 0)) = (actual f).app _ (zeroAt A X n) :=
    congrFun (NatTrans.congr_app h (op ⦋n⦌)) (ULift.up (0 : (M A X) _⦋n⦌))
  rw [map_zero] at e
  exact e.symm

def act (f : M A X ⟶ M B Y) (x : S A X n) : S B Y n :=
  ⟨(actual f).app _ x.val,fun i => by
    refine (congrFun ((actual f).naturality (SimplexCategory.δ i).op) x.val).symm.trans ?_
    change (actual f).app _ ((R A X).δ i x.val) = _
    rw [x.property,actual_zero]⟩

theorem act_cls (f : M A X ⟶ M B Y) (x : S A X n) :
    cls (act f x) = (HomologicalComplex.homologyMap (Abelian.DoldKan.N.map f) (n+1)).hom (cls x) := by
  letI := mappingSimplicialCategory (A:=ModuleCat.{u} k) k
  rw [cls,cls,HigherMoore.natural]
  apply congrArg (HigherMoore.cls (M B Y) n)
  apply Subtype.ext
  exact congrArg ULift.down (congrFun (NatTrans.congr_app (fromRight_natural k A X f)
    (op ⦋n+1⦌)) x.val)

open FieldStages.Weights.Telescope.Compact (push)
abbrev send (b : X ⟶ Y) (x : S A X n) := act (FiberCone.push k A b) x
theorem send_val (b : X ⟶ Y) (x : S A X n) :
    (send b x).val = (FiberCone.rightPush k A b).app (op ⦋n+1⦌) x.val := rfl

theorem send_unit (b : X ⟶ Y) : send b (unit A X n) = unit A Y n :=
  Subtype.ext (actual_zero (FiberCone.push k A b) (n+1))

theorem send_cls (b : X ⟶ Y) (x : S A X n) :
    cls (send b x) = (push (n+1) A b).hom (cls x) := act_cls _ _

def induced (b : X ⟶ Y) : Classes A X n → Classes A Y n :=
  Quotient.map (send b) (by
    intro x y h
    apply (based_iff _ _).mpr
    rw [send_cls,send_cls,(based_iff x y).mp h])

theorem natural (b : X ⟶ Y) (x : Classes A X n) :
    classify A Y n (induced b x) = (push (n+1) A b).hom (classify A X n x) := by
  induction x using Quotient.inductionOn with | _ x =>
  exact send_cls b x

theorem respects (b : X ⟶ Y) (x y : Classes A X n) :
    induced b (x+y) = induced b x + induced b y := by
  apply (classify A Y n).injective
  rw [natural,classify_add,classify_add,natural,natural,map_add]

end GLCFoundations.FilteredField.HigherRight
