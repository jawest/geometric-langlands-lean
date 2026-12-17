import GLCWeightRead
import GLCWeightSign
/-! # Simultaneous functoriality in the flag and parameter simplices -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}

variable (c : (fiber T X) _⦋n⦌) (j : vectors X) (a : (BK.flag X j) _⦋n⦌)
  {x y : V.{u} n}

theorem node_map (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : V.{u} m) :
    node X j ((BK.flag X j).map θ.op a) i = node X j a (act (Span.turn θ) i) := by
  unfold node
  rw [chain_map]
  rfl

theorem transfer {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) {d : (ambient k) _⦋p⦌}
    {e : (ambient k) _⦋q⦌} (h : d = (ambient k).map θ.op e)
    {i r : V.{u} p} {i' r' : V.{u} q} (hi : act θ i = i') (hr : act θ r = r')
    {A B : Finset (vectors X)} (hAB : A = B) (hu : j ∈ A) (hv : j ∈ B)
    (x : d.obj (pt i) = (stages X).obj A) (y : d.obj (pt r) = T)
    (x' : e.obj (pt i') = (stages X).obj B) (y' : e.obj (pt r') = T)
    (b : (paths i r).obj t) :
    (BK.part T X (op A) ⟨j,hu⟩).app t (move x y ((d.map (pt i) (pt r)).app t b)) =
    (BK.part T X (op B) ⟨j,hv⟩).app t (move x' y'
      ((e.map (pt i') (pt r')).app t ((push (act θ) hi hr).app t b))) := by
  subst B d i' r'
  rfl

theorem family_map (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    diagonalFamily T X ((fiber T X).map θ.op c) j ((BK.flag X j).map θ.op a) =
      Family.reindex (Span.turn θ) (diagonalFamily T X c j a) := by
  apply Family.ext
  funext i
  apply NatTrans.ext
  funext t b
  have e := transfer T X j (diag (Span.turn θ)) (mixed_map T X c j a θ)
    (diag_left (Span.turn θ) i) (diag_right (Span.turn θ) i) (node_map X j a θ i)
    (elt X j _ i).property (elt X j a _).property (atLeft T X _ j _ i) (atRight T X _ j _ i)
    (atLeft T X c j a _) (atRight T X c j a _) (mirror b)
  rw [mirror_push] at e
  exact e

abbrev raw :=
  (Integration.retract (mappingModule k (Outgoing.cell X j) T)).app (op ⦋n⦌)
    (diagonalFamily T X c j a)

abbrev oriented : (BK.coord T X j) _⦋n⦌ :=
  ((orient (mappingModule k (Outgoing.cell X j) T)).app (op ⦋n⦌)).hom (raw T X c j a)

theorem oriented_map (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    oriented T X ((fiber T X).map θ.op c) j ((BK.flag X j).map θ.op a) =
      (BK.coord T X j).map θ.op (oriented T X c j a) := by
  unfold oriented raw
  rw [family_map]
  let M := mappingModule k (Outgoing.cell X j) T
  have h := FunctorToTypes.naturality _ _ (Integration.retract M) (Span.turn θ).op
    (diagonalFamily T X c j a)
  exact (congrArg ((orient M).app (op ⦋m⦌)).hom h).trans
    (FunctorToTypes.naturality _ _ (underlyingMap (orient M)) θ.op (raw T X c j a))

end GLCFoundations.FieldStages.Weights
