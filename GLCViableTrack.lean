import GLCViableCap
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Viable
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (clock)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Matching (shrink)
open Assembly (Covers)
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open EndpointPath (I hold)
variable {X Y Z S K P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}
open Legs (OnBoundary)


variable {d : K ⟶ S} {b y : ConeData d 0}

/-- Regard a triangle as a degree-one mixed cell on a constant diagram. -/
def mixedAt (T : S _⦋2⦌) (g : Assembly.constant K (S.map (front 0 1).op T) = d) :
    ConeData d 1 where
  tip := S.δ 0 T
  cells := Assembly.constant K (X:=mixed S 1) T
  base := by
    refine Eq.trans ?_ g
    apply NatTrans.ext
    funext t z
    exact Assembly.point_map (Cocones.diagram S 1) T t
  tail := by
    apply NatTrans.ext
    funext t z
    refine (Assembly.point_map (Cocones.apex S 1) T t).trans ?_
    change S.map (back 0 1).op T = S.δ 0 T
    rw [Legs.topFace]
    rfl

theorem sides (T : S _⦋2⦌) (g : Assembly.constant K (S.map (front 0 1).op T) = d)
    (j : Fin 2) : ((under d).δ j (mixedAt T g)).cells =
      Assembly.constant K (X:=mixed S 0) (S.δ j.succ T) := by
  apply NatTrans.ext
  funext t z
  refine (Assembly.point_map (reindex S (SimplexCategory.δ j)) T t).trans
    (congrArg (fun v : (mixed S 0) _⦋0⦌ => Cylinder.point v t) ?_)
  change S.map (both (𝟙 ⦋0⦌) (SimplexCategory.δ j)).op T = _
  rw [Legs.backFace]
  rfl

theorem sameBase (T R : S _⦋2⦌) (h : S.δ 2 T = S.δ 2 R) :
    S.map (front 0 1).op T = S.map (front 0 1).op R := by
  rw [show front 0 1 = front 0 0 ≫ SimplexCategory.δ (2 : Fin 3) from by
    ext i : 3;fin_cases i;rfl,op_comp,FunctorToTypes.map_comp_apply,FunctorToTypes.map_comp_apply]
  exact congrArg (S.map (front 0 0).op) h

def outVertex (q : ConeData d 1) (i : (under d).δ 1 q = b) (j : (under d).δ 0 q = y) :
    (Out b y) _⦋0⦌ :=
  ⟨q,by
    erw [Lifting.initial_face]
    exact i.trans (Assembly.point_zero (X:=under d) b).symm,by
    erw [show Right.tip 0 = SimplexCategory.δ 0 from by ext i : 3;fin_cases i;rfl]
    exact j⟩

open Legs (terminal last)

theorem localTrack (T R : S _⦋2⦌) (e : ∀ i, S.δ i T = S.δ i R) :
    ∃ (d : I ⟶ S) (b y : ConeData d 0) (g : (Out b y) _⦋0⦌)
      (v : (Out (seen terminal b) (seen terminal y)) _⦋0⦌),
      g.val.tip = v.val.tip ∧ g.val.cells.app _ last = T ∧
        v.val.cells.app _ ⟨last,rfl⟩ = R := by
  let d := Assembly.constant I (S.map (front 0 1).op T)
  let q := mixedAt (d:=d) T rfl
  let b : ConeData d 0 := (under d).δ 1 q
  let y : ConeData d 0 := (under d).δ 0 q
  have h : Assembly.constant (terminal : SSet) (S.map (front 0 1).op R) = terminal.ι ≫ d := by
    rw [← sameBase T R (e 2)]
    rfl
  let w := mixedAt R h
  have eq (j : Fin 2) : (under _).δ j w = seen terminal ((under d).δ j q) := by
    apply ConeData.ext
    · exact congrArg (S.δ j) (e 0).symm
    change ((under _).δ j w).cells = terminal.ι ≫ ((under d).δ j q).cells
    rw [sides R h,sides T (d:=d) rfl,e j.succ]
    rfl
  exact ⟨d,b,y,outVertex q rfl rfl,outVertex w (eq 1) (eq 0),e 0,
    Assembly.point_zero (X:=mixed S 1) T,Assembly.point_zero (X:=mixed S 1) R⟩

end GLCFoundations.FilteredField.Viable
