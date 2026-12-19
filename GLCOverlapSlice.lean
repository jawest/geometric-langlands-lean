import GLCProbeEnlarge
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Overlap
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right (tip extend arr)
open Lifting (BeforeLast Horn Kept)
open Cylinder (route route_start route_end)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}

/-- Simplices with fixed last vertex and arbitrary Right.initial face. -/
def Tail (y : X _⦋0⦌) : SSet.{u} where
  obj t := {z : X _⦋t.unop.len+1⦌ // X.map (tip _).op z = y}
  map {i j} θ z := ⟨X.map (extend (arr θ.unop)).op z.val, by
    have e : tip j.unop.len ≫ extend (arr θ.unop) = tip i.unop.len := by
      ext a : 3
      exact Right.extend_tip _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,e,z.property]⟩
  map_id j := by
    funext a
    apply Subtype.ext
    change X.map (extend (𝟙 ⦋j.unop.len⦌)).op a.val = a.val
    rw [Right.extend_id,op_id,FunctorToTypes.map_id_apply]
  map_comp {i j k} θ ψ := by
    funext a
    apply Subtype.ext
    change X.map (extend ((arr ψ.unop) ≫ (arr θ.unop))).op a.val =
      X.map (extend (arr ψ.unop)).op (X.map (extend (arr θ.unop)).op a.val)
    rw [Right.extend_comp,op_comp,FunctorToTypes.map_comp_apply]

def start (y : X _⦋0⦌) : Tail y ⟶ X where
  app _ a := X.map (Right.initial _).op a.val
  naturality i j θ := by
    funext a
    have h : Right.initial j.unop.len ≫ extend (arr θ.unop) = (arr θ.unop) ≫ Right.initial i.unop.len := by
      ext z : 3
      exact Right.extend_old (arr θ.unop) z
    change X.map (Right.initial _).op (X.map (extend (arr θ.unop)).op a.val) =
      X.map θ (X.map (Right.initial _).op a.val)
    rw [← FunctorToTypes.map_comp_apply,← op_comp,h,op_comp,FunctorToTypes.map_comp_apply]
    rfl

def changeBase (p : X ⟶ Y) (y : X _⦋0⦌) : Tail y ⟶ Tail (p.app _ y) where
  app _ a := ⟨p.app _ a.val, (FunctorToTypes.naturality _ _ p _ _).symm.trans
    (congrArg (p.app _) a.property)⟩
  naturality _ _ φ := funext fun a => Subtype.ext
    (congrFun (p.naturality (extend (arr φ.unop)).op) a.val)

def base (p : X ⟶ Y) (y : X _⦋0⦌) : (X ⊗ Tail (p.app _ y) : SSet).Subcomplex where
  obj t z := p.app t z.1 = (start _).app t z.2
  map := by
    intro i j φ z h
    exact (FunctorToTypes.naturality _ _ p φ z.1).trans
      ((congrArg (Y.map φ) h).trans (FunctorToTypes.naturality _ _ (start _) φ z.2).symm)

def joint (p : X ⟶ Y) (y : X _⦋0⦌) : Tail y ⟶ (base p y : SSet) where
  app t z := ⟨((start _).app t z,(changeBase p y).app t z),
    FunctorToTypes.naturality _ _ p (Right.initial _).op z.val⟩
  naturality _ _ φ := funext fun z => Subtype.ext (Prod.ext
    (congrFun ((start _).naturality φ) z) (congrFun ((changeBase p y).naturality φ) z))

theorem face {y : X _⦋0⦌} (z : (Tail y) _⦋n+1⦌) (j : Fin (n+2)) :
    X.δ j.castSucc z.val = ((Tail y).δ j z).val :=
  congrArg (fun f : ⦋n+1⦌ ⟶ ⦋n+2⦌ => X.map f.op z.val) (Lifting.extend_face j).symm

theorem last {y : X _⦋0⦌} (z : (Tail y) _⦋n⦌) :
    X.δ (Fin.last (n+1)) z.val = (start y).app _ z := by
  change X.map (SimplexCategory.δ _).op _ = _
  rw [← Lifting.initial_face]
  rfl

end GLCFoundations.FilteredField.Overlap
