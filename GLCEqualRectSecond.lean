import GLCEqualRectStrict
import GLCEqualRectFirst
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.EqualRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

local notation "N" => LinearPost.nerve k
open DoubleRect (turn cap)

theorem insert_middle (g : Y ⟶ Z) (h : Z ⟶ W) (a : X ⟶ Z)
    (E : N _⦋3⦌) (e0 : (N).δ 0 E = triangle g h)
    (e1 : (N).δ 1 E = triangle (start g) h) (e3 : (N).δ 3 E = PairRect.corner (edge g))
    (T : N _⦋3⦌) (t0 : (N).δ 0 T = triangle g h) (t1 : (N).δ 1 T = triangle a h) :
    ∃ (j : X ⟶ bundle g) (U : N _⦋4⦌),
      j ≫ start g = a ∧ (N).δ 0 U = E ∧ (N).δ 1 U = T ∧
      (N).δ 2 U = triple j (start g) h ∧ (N).δ 4 U = turn ((N).δ 3 T) := by
  letI := LinearPost.quasicategory k
  let L := (N).δ 3 T
  have u : (N).δ 0 L = edge g := (cap T 0).trans
    ((congrArg ((N).δ 2) t0).trans (triangle_faces _ _).1)
  have v : (N).δ 1 L = edge a := (cap T 1).trans
    ((congrArg ((N).δ 2) t1).trans (triangle_faces _ _).1)
  obtain ⟨j,r,w⟩ := align_lift g a (short12 L) (first L) ((edge_arrow _).trans u)
    ((triangle_faces _ _).2.2.symm.trans ((long_eq L).trans v))
  obtain ⟨m,n,p⟩ := triple_faces j (start g) h
  rw [r] at n
  have b : (N).δ 0 (turn L) = (N).δ 3 E :=
    (bridge_faces L).1.trans ((congrArg PairRect.corner u).trans e3.symm)
  obtain ⟨z,y0,y1,y2,y4⟩ := fill43 E T _ (turn L) (t0.trans e0.symm)
    (m.trans e1.symm) b (n.trans t1.symm) (bridge_faces L).2.1
    ((bridge_faces L).2.2.1.trans (w.symm.trans p.symm))
  exact ⟨j,z,r,y0,y1,y2,y4⟩

end GLCFoundations.EqualRect
