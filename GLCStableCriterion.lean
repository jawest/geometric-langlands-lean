import GLCStableFinite

/-! # The pointed pushout–pullback criterion in the coherent nerve

This is a local predicate on a simplicial set with a specified vertex.
It records the square formulation of the stability criterion directly.
It does not invoke a theorem about arbitrary finite indexing simplicial sets.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open scoped ZeroObject
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.StableSquare
open CoherentNerve CoherentNerve.Right CoherentNerve.Span.Under CoherentNerve.Reflection
open SimplicialModule
open ConeTrack (rightMaps rightIso rightRestrict)

/-- Both universal properties use the full simplicial categories of
cocones and cones. The span and cospan quantifiers range over edges. -/
structure Criterion (S : SSet.{u}) (z : S _⦋0⦌) : Prop where
  quasi : SSet.Quasicategory S
  initial : RightInitial z
  terminal : Square.IsFinalVertex z
  pushouts : ∀ a b : S _⦋1⦌, S.δ 1 a = S.δ 1 b →
    ∃ Q : Square.Diagram S, Square.Starts Q a b ∧ Square.IsPushout Q
  pullbacks : ∀ a b : S _⦋1⦌, S.δ 0 a = S.δ 0 b →
    ∃ Q : Square.Diagram S, Square.Ends Q a b ∧ Square.IsPullback Q
  bicartesian : ∀ Q : Square.Diagram S, Square.IsPushout Q ↔ Square.IsPullback Q

variable (k : Type u) [Field k]
local notation "K" => SquareTotal.Ch k
local notation "N" => Square.FieldNerve k
local instance : SimplicialCategory K := mappingSimplicialCategory k

theorem span (a b : N _⦋1⦌) (h : (N).δ 1 a = (N).δ 1 b) :
    ∃ Q : Square.Diagram N, Square.Starts Q a b ∧ Square.IsPushout Q := by
  have e : a.obj (edgePoint 0) = b.obj (edgePoint 0) :=
    congrArg (simplicialNerveVertices (C := K)) h
  let f := CoherentNerve.arrow (C := K) a
  let g := eqToHom e ≫ CoherentNerve.arrow (C := K) b
  refine ⟨SignedSpan.reference k f g,?_,SignedSpan.pushout k f g⟩
  have s := SignedSpan.starts k f g
  unfold f g at s
  rw [SignedCospan.transport_start,edge_arrow,edge_arrow] at s
  exact s

theorem cospan (a b : N _⦋1⦌) (h : (N).δ 0 a = (N).δ 0 b) :
    ∃ Q : Square.Diagram N, Square.Ends Q a b ∧ Square.IsPullback Q := by
  have e : a.obj (edgePoint 1) = b.obj (edgePoint 1) :=
    congrArg (simplicialNerveVertices (C := K)) h
  let f := CoherentNerve.arrow (C := K) a
  let g := CoherentNerve.arrow (C := K) b ≫ eqToHom e.symm
  refine ⟨SignedCospan.reference k f g,?_,SignedCospan.pullback k f g⟩
  have s := SignedCospan.ends k f g
  unfold f g at s
  rw [SignedCospan.transport_end,edge_arrow,edge_arrow] at s
  exact s

theorem criterion : Criterion N (vertex k (0 : K)) where
  quasi := mappingNerve_quasicategory k
  initial := (zero_vertex (A := ModuleCat.{u} k) k).1
  terminal := (zero_vertex (A := ModuleCat.{u} k) k).2
  pushouts := span k
  pullbacks := cospan k
  bicartesian := SquareTotal.pushout_iff_pullback

/-- The same chosen chain biproduct works for every test vertex, on both
sides. The empty family is allowed. The two limits live in simplicial sets. -/
theorem finite {J : Type} [Finite J] (F : J → K) :
    ∃ (P : K) (π : ∀ j, P ⟶ F j) (ι : ∀ j, F j ⟶ P), ∀ T : K,
      Nonempty (IsLimit (Fan.mk (rightMaps k P T) (fun j => FiberCone.rightPush k T (π j)))) ∧
      Nonempty (IsLimit (Fan.mk (rightMaps k T P) (fun j => rightRestrict k T (ι j)))) := by
  letI := Fintype.ofFinite J
  letI : HasFiniteBiproducts K := HasFiniteBiproducts.of_hasFiniteProducts
  exact ⟨⨁ F,biproduct.π F,biproduct.ι F,fun T => ⟨⟨Product.limit k T F⟩,⟨Coproduct.limit k T F⟩⟩⟩

/-- The comparisons are induced by the indicated arrows under enriched
whiskering. The family and the test vertex now range over the nerve itself. -/
theorem finite_vertices {J : Type} [Finite J] (Y : J → N _⦋0⦌) :
    let obj := simplicialNerveVertices (C := K)
    ∃ (p : N _⦋0⦌) (π : ∀ j, obj p ⟶ obj (Y j)) (ι : ∀ j, obj (Y j) ⟶ obj p),
      ∀ t : N _⦋0⦌,
      Nonempty (IsLimit (Fan.mk (Right.hom (obj t) (obj p))
        (fun j => Right.whisker (𝟙 (obj t)) (π j)))) ∧
      Nonempty (IsLimit (Fan.mk (Right.hom (obj p) (obj t))
        (fun j => Right.whisker (ι j) (𝟙 (obj t))))) := by
  intro obj
  obtain ⟨P,π,ι,h⟩ := finite k (fun j => obj (Y j))
  obtain ⟨p,rfl⟩ := obj.surjective P
  refine ⟨p,π,ι,fun t => ?_⟩
  have e := h (obj t)
  simp_rw [FiberCone.rightPush_whisker,ConeTrack.rightRestrict_whisker] at e
  exact e

end GLCFoundations.StableSquare
