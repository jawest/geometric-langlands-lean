import GLCEqualRectOuter
import GLCEqualRectHorns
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

theorem align {A B : Obj k} (h : Z ⟶ W) (g : A ⟶ B) (a : X ⟶ bundle g)
    (e : edge g = edge h) :
    ∃ b : X ⟶ bundle h, triangle b (proj h) = triangle a (proj g) ∧
      edge (b ≫ proj h) = edge (a ≫ proj g) := by
  have u : A = Z := congrArg (fun x => x.obj (edgePoint 0)) e
  have v : B = W := congrArg (fun x => x.obj (edgePoint 1)) e
  subst A B
  obtain rfl := edge_injective e
  exact ⟨a,rfl,rfl⟩

theorem project_face (T : N _⦋2⦌) :
    edge (first T ≫ proj (short12 T)) = (N).δ 2 T := by
  rw [(edges T).1]
  exact edge_arrow _

abbrev projected (r : N _⦋2⦌) := edge (proj (short12 r))

theorem outer_face (T : N _⦋3⦌) :
    ∃ x : N _⦋3⦌, (N).δ 0 x = (N).δ 3 (turn ((N).δ 0 T)) ∧
      (N).δ 1 x = (N).δ 3 (turn ((N).δ 1 T)) ∧ (N).δ 2 x = (N).δ 3 T ∧
      Tracks (projected ((N).δ 0 T)) ((N).δ 3 x) ((N).δ 3 T) := by
  let r := (N).δ 0 T
  let m := (N).δ 1 T
  have l : edge (short12 m) = edge (short12 r) :=
    (edge_arrow _).trans ((same T).trans (edge_arrow _).symm)
  obtain ⟨b,e,v⟩ := align _ _ (first m) l
  obtain ⟨x,a,w,c,q⟩ := outer (short12 r) (first r) b ((N).δ 3 T)
    ((cap T 0).trans (project_face r).symm)
    ((cap T 1).trans ((project_face m).symm.trans v.symm))
  exact ⟨x,a.trans (bridge_faces r).2.2.2.symm,
    w.trans (e.trans (bridge_faces m).2.2.2.symm),c,q⟩

/-- Duplicate the equalizing object. Both legs to it are replaced
before either of the two parallel arrows is changed. -/
theorem insert_target (T : N _⦋3⦌) :
    ∃ x : N _⦋4⦌, (N).δ 0 x = turn ((N).δ 0 T) ∧
      (N).δ 1 x = turn ((N).δ 1 T) ∧ (N).δ 2 x = T ∧
      Tracks (projected ((N).δ 0 T)) ((N).δ 3 ((N).δ 3 x)) ((N).δ 3 T) := by
  letI := LinearPost.quasicategory k
  obtain ⟨e,a,b,c,q⟩ := outer_face T
  have h : (N).δ 0 (turn ((N).δ 1 T)) = (N).δ 0 (turn ((N).δ 0 T)) :=
    (bridge_faces _).1.trans ((congrArg PairRect.corner (same T)).trans (bridge_faces _).1.symm)
  obtain ⟨x,u,v,w,r⟩ := fill43 _ _ _ e h (bridge_faces _).2.1.symm a
    (bridge_faces _).2.1.symm b c
  refine ⟨x,u,v,w,?_⟩
  have z : (N).δ 3 ((N).δ 3 x) = (N).δ 3 e :=
    ((N).δ_comp_δ_apply (i:=3) (j:=3) (by decide) x).symm.trans (congrArg ((N).δ 3) r)
  rw [z]
  exact q

end GLCFoundations.EqualRect
