import GLCMappingHo
import GLCKanSquare

/-!
# The long Hom of the thickened three-simplex

The bits of a path record membership of vertices 1 and 2. On each flag
they are monotone. Their order selects one of two triangles sharing the
diagonal. Composition of paths is union, so cutting at 1 or 2 forces
that bit to be constant one.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory
open scoped Classical
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Three

abbrev T := SimplicialThickening (ULift.{u} (Fin 4))
abbrev p (i : Fin 4) : T.{u} := ULift.up i
variable {i j : T.{u}} {n : SimplexCategoryᵒᵖ}

def bit (k : Fin 4) (z : (sHom i j).obj n) : n.unop ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk {
    toFun l := if ULift.up k ∈ (z.obj l).I then 1 else 0
    monotone' := by
      intro l m hlm
      dsimp only
      split
      next h => rw [if_pos ((z.map (homOfLE hlm)).1.1 h)]
      next => exact Fin.zero_le _ }

theorem bit_cut (k : Fin 4) (x : (sHom i (p k)).obj n) (y : (sHom (p k) j).obj n) :
    bit k ((sHomComp _ _ _).app n (x,y)) = SimplexCategory.const n.unop _ 1 := by
  ext l : 3
  change (if ULift.up k ∈ (x.obj l ≫ y.obj l).I then (1 : Fin 2) else 0) = _
  rw [if_pos (show ULift.up k ∈ (x.obj l ≫ y.obj l).I from Or.inl (x.obj l).right)]
  rfl

theorem bit_after {k r : Fin 4} (h : r < k)
    (x : (sHom i (p r)).obj n) (y : (sHom (p r) j).obj n) :
    bit k ((sHomComp _ _ _).app n (x,y)) = bit k y := by
  ext l : 3
  have hn : ULift.up k ∉ (x.obj l).I := fun e => not_le_of_gt h ((x.obj l).le_right _ e)
  change (if ULift.up k ∈ (x.obj l ≫ y.obj l).I then (1 : Fin 2) else 0) =
    if ULift.up k ∈ (y.obj l).I then 1 else 0
  have he : ULift.up k ∈ (x.obj l ≫ y.obj l).I ↔ ULift.up k ∈ (y.obj l).I :=
    ⟨fun h => Or.resolve_left h hn, Or.inr⟩
  simp only [he]

theorem bit_before {k r : Fin 4} (h : k < r)
    (x : (sHom i (p r)).obj n) (y : (sHom (p r) j).obj n) :
    bit k ((sHomComp _ _ _).app n (x,y)) = bit k x := by
  ext l : 3
  have hn : ULift.up k ∉ (y.obj l).I := fun e => not_le_of_gt h ((y.obj l).left_le _ e)
  change (if ULift.up k ∈ (x.obj l ≫ y.obj l).I then (1 : Fin 2) else 0) =
    if ULift.up k ∈ (x.obj l).I then 1 else 0
  have he : ULift.up k ∈ (x.obj l ≫ y.obj l).I ↔ ULift.up k ∈ (x.obj l).I :=
    ⟨fun h => Or.resolve_right h hn, Or.inl⟩
  simp only [he]

abbrev flag (d : Fin 4) :=
  intervalFlag.{u} ⋙ SimplicialThickening.functorMap (SimplexCategory.δ d).toOrderHom.uliftMap _ _

private theorem flag_mem (d k : Fin 4) (l : Fin 2) :
    ULift.up k ∈ ((flag.{u} d).obj l).I ↔
      ∃ j : Fin 3, (j = 0 ∨ j = 2 ∨ j = 1 ∧ l = 1) ∧
        (SimplexCategory.δ d).toOrderHom j = k := by
  constructor
  · rintro ⟨⟨j⟩, hj, he⟩
    exact ⟨j, (intervalFlag_mem j l).mp hj, congrArg ULift.down he⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨ULift.up j, (intervalFlag_mem j l).mpr hj, congrArg ULift.up he⟩

theorem bit_flag (d : Fin 4) :
    bit (if d = 0 ∨ d = 1 then 2 else 1) (flag.{u} d) = 𝟙 ⦋1⦌ := by
  ext l : 3
  let k : Fin 4 := if d = 0 ∨ d = 1 then 2 else 1
  change (if ULift.up k ∈ ((flag.{u} d).obj l).I then (1 : Fin 2) else 0) = l
  have he : ULift.up k ∈ ((flag.{u} d).obj l).I ↔ l = 1 := by
    rw [flag_mem]
    unfold k
    fin_cases d <;> fin_cases l <;> decide
  simp only [he]
  fin_cases l <;> decide

theorem bit_missing (d : Fin 4) :
    bit d (flag.{u} d) = SimplexCategory.const ⦋1⦌ _ 0 := by
  ext l : 3
  change (if ULift.up d ∈ ((flag.{u} d).obj l).I then (1 : Fin 2) else 0) = _
  rw [if_neg]
  · rfl
  · rw [flag_mem]
    fin_cases d <;> fin_cases l <;> decide

variable {S : SSet.{u}}

def along (k : Fin 4) (e : S _⦋1⦌) : sHom i j ⟶ S where
  app _ z := S.map (bit k z).op e
  naturality _ _ f := by
    funext z
    exact FunctorToTypes.map_comp_apply S (bit k z).op f e

def square (a b : S _⦋2⦌) (hd : S.δ 1 a = S.δ 1 b) :
    sHom (p 0) (p 3) ⟶ S where
  app _ z := KanSquare.run a b (bit 1 z) (bit 2 z)
  naturality _ _ f := by
    funext z
    exact KanSquare.run_naturality a b hd (bit 1 z) (bit 2 z) f.unop

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
variable {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
  (s : (sHom X Z) _⦋1⦌) (t : (sHom Y W) _⦋1⦌)

def pre : (sHom X W) _⦋1⦌ :=
  (sHomComp X Y W).app (op ⦋1⦌) ((eHomEquiv SSet f).app _ PUnit.unit, t)

def post : (sHom X W) _⦋1⦌ :=
  (sHomComp X Z W).app (op ⦋1⦌) (s, (eHomEquiv SSet h).app _ PUnit.unit)

theorem pre_map (θ : n.unop ⟶ ⦋1⦌) :
    (sHom X W).map θ.op (pre f t) = (sHomComp X Y W).app n
      ((eHomEquiv SSet f).app n PUnit.unit, (sHom Y W).map θ.op t) := by
  have ht : (sHom X Y).map θ.op ((eHomEquiv SSet f).app _ PUnit.unit) =
      (eHomEquiv SSet f).app n PUnit.unit :=
    (congrFun ((eHomEquiv SSet f).naturality θ.op) PUnit.unit).symm
  rw [← ht]
  exact (congrFun ((sHomComp X Y W).naturality θ.op)
    ((eHomEquiv SSet f).app _ PUnit.unit, t)).symm

theorem post_map (θ : n.unop ⟶ ⦋1⦌) :
    (sHom X W).map θ.op (post h s) = (sHomComp X Z W).app n
      ((sHom X Z).map θ.op s, (eHomEquiv SSet h).app n PUnit.unit) := by
  have ht : (sHom Z W).map θ.op ((eHomEquiv SSet h).app _ PUnit.unit) =
      (eHomEquiv SSet h).app n PUnit.unit :=
    (congrFun ((eHomEquiv SSet h).naturality θ.op) PUnit.unit).symm
  rw [← ht]
  exact (congrFun ((sHomComp X Z W).naturality θ.op)
    (s, (eHomEquiv SSet h).app _ PUnit.unit)).symm

theorem pre_end (r : Fin 2) (l : Y ⟶ W) (he : (sHom Y W).δ r t = homEquiv' _ _ l) :
    (sHom X W).δ r (pre f t) = homEquiv' _ _ (f ≫ l) := by
  refine (pre_map f t (n := op ⦋0⦌) (SimplexCategory.δ r)).trans ?_
  change (sHomComp X Y W).app (op ⦋0⦌) (homEquiv' _ _ f, (sHom Y W).δ r t) = _
  rw [he]
  unfold homEquiv'
  simp only [Equiv.trans_apply, eHomEquiv_comp]
  rfl

theorem post_end (r : Fin 2) (l : X ⟶ Z) (he : (sHom X Z).δ r s = homEquiv' _ _ l) :
    (sHom X W).δ r (post h s) = homEquiv' _ _ (l ≫ h) := by
  refine (post_map h s (n := op ⦋0⦌) (SimplexCategory.δ r)).trans ?_
  change (sHomComp X Z W).app (op ⦋0⦌) ((sHom X Z).δ r s, homEquiv' _ _ h) = _
  rw [he]
  unfold homEquiv'
  simp only [Equiv.trans_apply, eHomEquiv_comp]
  rfl

theorem along_comp {k : Fin 4} (x : (sHom i (p k)).obj n) (y : (sHom (p k) j).obj n)
    (hs : (sHom X Z).δ 0 s = homEquiv' _ _ (f ≫ g)) :
    (along k s).app n ((sHomComp _ _ _).app n (x,y)) =
      (sHomComp X Y Z).app n ((eHomEquiv SSet f).app n PUnit.unit,
        (eHomEquiv SSet g).app n PUnit.unit) := by
  have hu : SimplexCategory.const n.unop ⦋1⦌ 1 =
      SimplexCategory.const n.unop ⦋0⦌ 0 ≫ SimplexCategory.δ 0 := rfl
  change (sHom X Z).map (bit k ((sHomComp _ _ _).app n (x,y))).op s = _
  rw [bit_cut, hu, op_comp, FunctorToTypes.map_comp_apply]
  refine (congrArg ((sHom X Z).map (SimplexCategory.const n.unop ⦋0⦌ 0).op) hs).trans ?_
  refine (congrFun ((eHomEquiv SSet (f ≫ g)).naturality
    (SimplexCategory.const n.unop ⦋0⦌ 0).op) PUnit.unit).symm.trans ?_
  rw [eHomEquiv_comp]
  rfl

end GLCFoundations.CoherentNerve.Three
