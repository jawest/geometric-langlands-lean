import GLCAssembleCorrect

/-! # Slicing a left fibration at a chosen lift of the leading vertex -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open MonoidalCategory PathExtension EndpointPath
open Cylinder (Left Shrinks slice fiber point sides side side_eq)
variable {M E : SSet.{u}} {p : E ⟶ X} {k : X ⟶ Y} {x : X _⦋0⦌}

abbrev Slice (u : E _⦋0⦌) : SSet.{u} := Cylinder.slice u

theorem left_of_before (hp : BeforeLast p) : Left p := by
  intro n i a d h
  have sq : CommSq a (Λ[n+1,i.castSucc]).ι p d := ⟨h⟩
  haveI := Lifting.BeforeLast.horn hp (Fin.castSucc_lt_last i)
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

variable (p) (u : E _⦋0⦌)

def sliced : Slice u ⟶ Slice (p.app _ u) where
  app t z := ⟨p.app _ z.val,(source_map p (n := t.unop.len) z.val).trans
    (congrArg (p.app _) z.property)⟩
  naturality s t φ := by
    funext z
    exact Subtype.ext (congrFun ((Dmap p).naturality φ) z.val)

theorem sliced_covers (hp : BeforeLast p) : Covers (sliced p u) := by
  constructor
  · intro z
    obtain ⟨v,r,e⟩ := lift_edge hp u z.val ((source_zero _).symm.trans z.property)
    exact ⟨⟨v,(source_zero _).trans r⟩,Subtype.ext e⟩
  intro n w z e
  let v := w.map (slice u).ι
  have h : v.Based u := fun j => (w.face j).property
  have m : (v.map (Dmap p)).Matches z.val := fun j => congrArg Subtype.val (e j)
  obtain ⟨a,r,s⟩ := v.lift_front hp h _ m
  have g := (source_tail (X := E) a).trans ((congrArg (Shell.source E n) (r 0)).trans (h 0))
  exact ⟨⟨a,g⟩,fun j => Subtype.ext (r j),Subtype.ext s⟩

def baseSpace : (E ⊗ Slice (p.app _ u) : SSet).Subcomplex where
  obj t z := p.app t z.1 = (Cylinder.out _).app t z.2
  map := by
    intro s t φ z e
    exact (FunctorToTypes.naturality _ _ p φ z.1).trans
      ((congrArg (X.map φ) e).trans (FunctorToTypes.naturality _ _ (Cylinder.out _) φ z.2).symm)

abbrev Base : SSet.{u} := baseSpace p u

def fst : Base p u ⟶ E where
  app _ z := z.val.1
  naturality _ _ _ := rfl

def snd : Base p u ⟶ Slice (p.app _ u) where
  app _ z := z.val.2
  naturality _ _ _ := rfl

def compare : Slice u ⟶ Base p u where
  app t z := ⟨((Cylinder.out u).app _ z,(sliced p u).app _ z),
    FunctorToTypes.naturality _ _ p (SimplexCategory.δ (0 : Fin (t.unop.len+2))).op z.val⟩
  naturality r t φ := by
    funext z
    exact Subtype.ext (Prod.ext (congrFun ((Cylinder.out u).naturality φ) z)
      (congrFun ((sliced p u).naturality φ) z))

theorem compare_covers (hp : BeforeLast p) : Covers (compare p u ≫ snd p u) :=
  sliced_covers p u hp

end GLCFoundations.CoherentNerve.Cocones.Assembly
