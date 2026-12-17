import GLCPerfNerve

/-! # The actual signed squares lift for every compatible pair of edges -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PerfectNerve
open CoherentNerve
variable {k : Type u} [Field k]
local notation "V" => ModuleCat k
local notation "Ch" => SquareTotal.Ch k
open SimplicialCategory Square
open scoped ZeroObject
local instance : SimplicialCategory (CochainComplex (ModuleCat.{u} k) ℤ) :=
  mappingSimplicialCategory k
local notation "N" => Square.FieldNerve k
variable {A B C : CochainComplex (ModuleCat.{u} k) ℤ}

theorem endpoints (a : (nerve k) _⦋1⦌) (j : Fin 2) :
    Good (((inclusion k).app _ a).obj (edgePoint j)) := a.property j

theorem pushout (a b : (nerve k) _⦋1⦌) (h : (nerve k).δ 1 a = (nerve k).δ 1 b) :
    ∃ R : Diagram (nerve k), Starts R a b ∧ Square.IsPushout R ∧
      Square.IsPushout (R ≫ inclusion k) := by
  let u := (inclusion k).app _ a
  let v := (inclusion k).app _ b
  have e : u.obj (edgePoint 0) = v.obj (edgePoint 0) :=
    congrArg (simplicialNerveVertices (C := Ch)) (congrArg ((inclusion k).app _) h)
  let f := CoherentNerve.arrow (C := Ch) u
  let g := eqToHom e ≫ CoherentNerve.arrow (C := Ch) v
  obtain ⟨R,t⟩ := lift_span f g (endpoints a 0) (endpoints a 1) (endpoints b 1)
  have r : Square.IsPushout (R ≫ inclusion k) := t.symm ▸ SignedSpan.pushout k f g
  refine ⟨R,embedding.starts R ?_,embedding.push R r,r⟩
  rw [t]
  have s := SignedSpan.starts k f g
  unfold f g at s
  rw [SignedCospan.transport_start,edge_arrow,edge_arrow] at s
  exact s

theorem pullback (a b : (nerve k) _⦋1⦌) (h : (nerve k).δ 0 a = (nerve k).δ 0 b) :
    ∃ R : Diagram (nerve k), Ends R a b ∧ Square.IsPullback R ∧
      Square.IsPullback (R ≫ inclusion k) := by
  let u := (inclusion k).app _ a
  let v := (inclusion k).app _ b
  have e : u.obj (edgePoint 1) = v.obj (edgePoint 1) :=
    congrArg (simplicialNerveVertices (C := Ch)) (congrArg ((inclusion k).app _) h)
  let f := CoherentNerve.arrow (C := Ch) u
  let g := CoherentNerve.arrow (C := Ch) v ≫ eqToHom e.symm
  obtain ⟨R,t⟩ := lift_cospan f g (endpoints a 1) (endpoints a 0) (endpoints b 0)
  have r : Square.IsPullback (R ≫ inclusion k) := t.symm ▸ SignedCospan.pullback k f g
  refine ⟨R,embedding.ends R ?_,embedding.pull R r,r⟩
  rw [t]
  have s := SignedCospan.ends k f g
  unfold f g at s
  rw [SignedCospan.transport_end,edge_arrow,edge_arrow] at s
  exact s

end GLCFoundations.PerfectNerve
