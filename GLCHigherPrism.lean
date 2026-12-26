import GLCFilteredNormalized
import GLCHigherAdjacent
import GLCRightDeformation
import GLCFiberRight

/-! The based relation uses actual simplices, with any two consecutive
faces allowed. A stationary prism decomposes into elementary steps. -/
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


open PathExtension EndpointPath
abbrev R (A X : Ch k) := rightMaps k X A
abbrev M (A X : Ch k) := mappingModule k A X
abbrev put (n : ℕ) (x : (M A X) _⦋n⦌) : (R A X) _⦋n⦌ :=
  (intoRight k A X).app _ (ULift.up x)
abbrev get (n : ℕ) (x : (R A X) _⦋n⦌) : (M A X) _⦋n⦌ :=
  ((fromRight k A X).app _ x).down

theorem get_put (n : ℕ) (x : (M A X) _⦋n⦌) : get n (put n x) = x :=
  congrArg ULift.down (intoRight_apply k A X n (ULift.up x))


theorem put_face {n : ℕ} (x : (M A X) _⦋n+1⦌) (i : Fin (n+2)) :
    (R A X).δ i (put (n+1) x) = put n (((M A X).δ i).hom x) :=
  (congrFun ((intoRight k A X).naturality (SimplexCategory.δ i).op) (ULift.up x)).symm

theorem get_face {n : ℕ} (x : (R A X) _⦋n+1⦌) (i : Fin (n+2)) :
    ((M A X).δ i).hom (get (n+1) x) = get n ((R A X).δ i x) :=
  congrArg ULift.down (congrFun ((fromRight k A X).naturality (SimplexCategory.δ i).op) x).symm


variable {n : ℕ}
abbrev zeroAt (A X : Ch k) (n : ℕ) := put n (0 : (M A X) _⦋n⦌)
abbrev S (A X : Ch k) (n : ℕ) :=
  {x : (R A X) _⦋n+1⦌ // ∀ i : Fin (n+2), (R A X).δ i x = zeroAt A X n}

def Step (x y : S A X n) : Prop :=
  ∃ (i : Fin (n+2)) (t : (R A X) _⦋n+2⦌), (R A X).δ i.castSucc t = x.val ∧
    (R A X).δ i.succ t = y.val ∧
    ∀ j, j ≠ i.castSucc → j ≠ i.succ → (R A X).δ j t = zeroAt A X (n+1)

abbrev Based (x y : S A X n) := Relation.EqvGen Step x y

theorem zero_dup (i : Fin (n+1)) :
    (R A X).σ i (zeroAt A X n) = zeroAt A X (n+1) := by
  have h : (R A X).σ i (zeroAt A X n) =
      put (n+1) (((M A X).σ i).hom 0) :=
    (congrFun ((intoRight k A X).naturality (SimplexCategory.σ i).op)
      (ULift.up (0 : (M A X) _⦋n⦌))).symm
  rw [h,map_zero]

-- Same interval convention as GLCPathPrism.
private def time (n r : ℕ) : I.{u} _⦋n⦌ :=
  SSet.stdSimplex.objMk ⟨fun x => if x.val < r then 0 else 1, by
    intro a b hab
    change (if a.val < r then (0 : Fin 2) else 1) ≤ (if b.val < r then 0 else 1)
    split_ifs <;> omega⟩

private theorem time_face (r : ℕ) (j : Fin (n+2)) :
    I.δ j (time.{u} (n+1) (r+1)) = time n (if j.val ≤ r then r else r+1) := by
  apply SSet.stdSimplex.ext
  intro x
  change (if (j.succAbove x).val < r+1 then (0 : Fin 2) else 1) =
    if x.val < (if j.val ≤ r then r else r+1) then 0 else 1
  unfold Fin.succAbove
  split_ifs <;> simp only [Fin.lt_def, Fin.coe_castSucc, Fin.val_succ] at * <;> omega

private abbrev H (x : (R A X) _⦋n⦌) (t : I.{u+1} _⦋n⦌) :=
  (rightDeformation k A X).app _ (x,t)

private theorem Hzero (t : I.{u+1} _⦋n⦌) :
    H (zeroAt A X n) t = zeroAt A X n :=
  congrFun (NatTrans.congr_app (rightDeformation_relative k A X) (op ⦋n⦌))
    (ULift.up (0 : (M A X) _⦋n⦌),t)

private theorem Hface (x : (R A X) _⦋n+1⦌) (t : I.{u+1} _⦋n+1⦌) (j : Fin (n+2)) :
    (R A X).δ j (H x t) = H ((R A X).δ j x) (I.δ j t) :=
  (congrFun ((rightDeformation k A X).naturality (SimplexCategory.δ j).op) (x,t)).symm

private def level (x : S A X n) (r : ℕ) : S A X n :=
  ⟨H x.val (time (n+1) r),fun j => by rw [Hface,x.property,Hzero]⟩

private theorem next (x : S A X n) (i : Fin (n+2)) :
    Step (level x i.val) (level x (i.val+1)) := by
  refine ⟨i,H ((R A X).σ i x.val) (time _ (i.val+1)),?_,?_,?_⟩
  · rw [Hface,time_face,if_pos (by simp)]
    have e := congrFun ((R A X).δ_comp_σ_self (i:=i)) x.val
    change (R A X).δ i.castSucc ((R A X).σ i x.val) = x.val at e
    rw [e]; rfl
  · rw [Hface,time_face,if_neg (by simp)]
    have e := congrFun ((R A X).δ_comp_σ_succ (i:=i)) x.val
    change (R A X).δ i.succ ((R A X).σ i x.val) = x.val at e
    rw [e]; rfl
  intro j a b
  obtain ⟨s,r,e⟩ := HigherMoore.off (R A X) i j a b
  have u : (R A X).δ j ((R A X).σ i x.val) = (R A X).σ r ((R A X).δ s x.val) :=
    congrFun e x.val
  rw [Hface,u,x.property,zero_dup,Hzero]

theorem reduction (x : S A X n) : ∃ y : S A X n,
    Based x y ∧ y.val = put (n+1) (get (n+1) x.val) := by
  have h (r : ℕ) (hr : r ≤ n+2) : Based (level x 0) (level x r) := by
    induction r with
    | zero => exact .refl _
    | succ r ih => exact .trans _ _ _ (ih (by omega)) (.rel _ _ (next x ⟨r,hr⟩))
  have e : level x 0 = x := by
    apply Subtype.ext
    have a : time.{u+1} (n+1) 0 = SSet.stdSimplex.const 1 1 (op ⦋n+1⦌) := by
      apply SSet.stdSimplex.ext
      intro r
      change (if r.val < 0 then (0 : Fin 2) else 1) = 1
      simp
    change H x.val (time (n+1) 0) = x.val
    rw [a]
    exact congrFun (NatTrans.congr_app (rightDeformation_end k A X) (op ⦋n+1⦌)) x.val
  have v := h (n+2) le_rfl
  rw [e] at v
  refine ⟨level x (n+2),v,?_⟩
  have a : time.{u+1} (n+1) (n+2) = SSet.stdSimplex.const 1 0 (op ⦋n+1⦌) := by
    apply SSet.stdSimplex.ext
    intro r
    change (if r.val < n+2 then (0 : Fin 2) else 1) = 0
    rw [if_pos r.isLt]
  change H x.val (time (n+1) (n+2)) = _
  rw [a]
  exact congrFun (NatTrans.congr_app (rightDeformation_start k A X) (op ⦋n+1⦌)) x.val

end GLCFoundations.FilteredField.HigherRight
