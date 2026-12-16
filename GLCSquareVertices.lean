import GLCSquareTransfer

/-! # Reading a simplicial square in the full undercategory and overcategory

Both readings use the actual simplices obtained by restriction to the
two maximal triangles. No choice of a replacement diagonal is made.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Simplicial
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.Square
open Cylinder CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under CoherentNerve.Reflection
variable {S : SSet.{u}}

abbrev Diagram (S : SSet.{u}) := (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ S
abbrev lo (Q : Diagram S) := Q.app (op ⦋2⦌) ConeTrack.lower
abbrev hi (Q : Diagram S) := Q.app (op ⦋2⦌) ConeTrack.upper

theorem diagonal (Q : Diagram S) : S.δ 1 (lo Q) = S.δ 1 (hi Q) := by
  have h : (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 1 ConeTrack.lower =
      (Δ[1] ⊗ Δ[1] : SSet.{u}).δ 1 ConeTrack.upper := by
    apply Prod.ext <;> apply ULift.ext
    · change SimplexCategory.δ 1 ≫ SimplexCategory.σ 1 = SimplexCategory.δ 1 ≫ SimplexCategory.σ (0 : Fin 2)
      ext i : 3; fin_cases i <;> rfl
    change SimplexCategory.δ 1 ≫ SimplexCategory.σ 0 = SimplexCategory.δ 1 ≫ SimplexCategory.σ (1 : Fin 2)
    ext i : 3; fin_cases i <;> rfl
  exact (congrFun (Q.naturality (SimplexCategory.δ 1).op) ConeTrack.lower).symm.trans
    ((congrArg (Q.app _) h).trans (congrFun (Q.naturality (SimplexCategory.δ 1).op) ConeTrack.upper))

def Starts (Q : Diagram S) (f g : S _⦋1⦌) : Prop :=
  S.δ 2 (lo Q) = f ∧ S.δ 2 (hi Q) = g

def Ends (Q : Diagram S) (f g : S _⦋1⦌) : Prop :=
  S.δ 0 (lo Q) = f ∧ S.δ 0 (hi Q) = g

variable {Q : Diagram S} {f g : S _⦋1⦌}

def cocone (h : Starts Q f g) : (under f g) _⦋0⦌ := by
  refine ⟨lo Q,hi Q,?_,?_,?_⟩
  · erw [base_zero]; exact h.1
  · erw [base_zero]; exact h.2
  erw [seam_zero]
  exact diagonal Q

theorem last_side (a : S _⦋2⦌) :
    (reverse S).map (Span.base 0).op a = S.δ 0 a := by
  erw [base_zero]
  exact reverse_face (S := S) 2 a

def cone (h : Ends Q f g) : (over f g) _⦋0⦌ := by
  refine ⟨lo (S := S) Q,hi (S := S) Q,(last_side (lo Q)).trans h.1,(last_side (hi Q)).trans h.2,?_⟩
  erw [seam_zero]
  exact (reverse_face (S := S) 1 (lo Q)).trans
    ((diagonal Q).trans (reverse_face (S := S) 1 (hi Q)).symm)

def IsPushout (Q : Diagram S) : Prop :=
  RightInitial (cocone (Q := Q) (f := S.δ 2 (lo Q)) (g := S.δ 2 (hi Q)) ⟨rfl,rfl⟩)

def IsPullback (Q : Diagram S) : Prop :=
  IsFinalVertex (cone (Q := Q) (f := S.δ 0 (lo Q)) (g := S.δ 0 (hi Q)) ⟨rfl,rfl⟩)

theorem pushout_at (h : Starts Q f g) :
    IsPushout Q ↔ RightInitial (cocone h) := by
  obtain ⟨rfl,rfl⟩ := h
  rfl

theorem pullback_at (h : Ends Q f g) :
    IsPullback Q ↔ IsFinalVertex (cone h) := by
  obtain ⟨rfl,rfl⟩ := h
  rfl

theorem at_under (x : (under f g) _⦋0⦌) (l : x.left = lo Q) (r : x.right = hi Q) :
    IsPushout Q ↔ RightInitial x := by
  have h : Starts Q f g := by
    constructor
    · rw [← l]; have e := x.front; erw [base_zero] at e; exact e
    rw [← r]; have e := x.other; erw [base_zero] at e; exact e
  have e : cocone h = x := Joined.ext l.symm r.symm
  rw [pushout_at h,e]

theorem at_over (x : (over f g) _⦋0⦌) (l : x.left = lo Q) (r : x.right = hi Q) :
    IsPullback Q ↔ IsFinalVertex x := by
  have h : Ends Q f g := by
    constructor
    · rw [← l,← last_side]; exact x.front
    rw [← r,← last_side]; exact x.other
  have e : cone h = x := Joined.ext l.symm r.symm
  rw [pullback_at h,e]

end GLCFoundations.Square
