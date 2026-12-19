import GLCEqualRectSquare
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
open DoubleRect (turn)

theorem prescribed (l : N _⦋2⦌) (g : Y ⟶ Z) (a : X ⟶ Z)
    (e : (N).δ 0 l = edge g) (v : (N).δ 1 l = edge a) :
    ∃ (f : X ⟶ Y) (p : (hom X Z) _⦋1⦌)
      (hp : (hom X Z).δ 0 p = homEquiv' _ _ (f ≫ g)),
      (hom X Z).δ 1 p = homEquiv' _ _ a ∧ withPath f g p hp = l := by
  obtain ⟨A,B,C,f,r,t,p,h,q,rfl⟩ : ∃ (A B C : Obj k) (f : A ⟶ B) (r : B ⟶ C)
      (t : A ⟶ C) (p : (hom A C) _⦋1⦌)
      (h : (hom A C).δ 0 p = homEquiv' _ _ (f ≫ r)),
      (hom A C).δ 1 p = homEquiv' _ _ t ∧ withPath f r p h = l :=
    ⟨_,_,_,_,_,_,_,_,trianglePath_src l,reconstruct l⟩
  rw [(withPath_faces f r p h t q).2.1] at e
  rw [(withPath_faces f r p h t q).2.2] at v
  have u : B = Y := congrArg (fun x => x.obj (edgePoint 0)) e
  have w : C = Z := congrArg (fun x => x.obj (edgePoint 1)) e
  have i : A = X := congrArg (fun x => x.obj (edgePoint 0)) v
  subst A B C
  obtain rfl := edge_injective e
  obtain rfl := edge_injective v
  exact ⟨f,p,h,q,rfl⟩

/-- The actual track in m projects to the original equality track in l.
The edge e records the projection, independently of the apex leg. -/
def Tracks (e : N _⦋1⦌) (m l : N _⦋2⦌) : Prop :=
  ∃ (A B : Obj k) (g : A ⟶ B) (s : (hom (m.obj (ULift.up 0)) A) _⦋1⦌),
    edge g = e ∧ HEq (trianglePath m) s ∧ HEq (trianglePath l) (Three.post g s)

theorem Tracks.unique {e : N _⦋1⦌} {m l l' : N _⦋2⦌}
    (a : Tracks e m l) (b : Tracks e m l') : HEq (trianglePath l) (trianglePath l') := by
  obtain ⟨A,B,g,s,rfl,v,w⟩ := a
  obtain ⟨C,D,h,t,u,x,y⟩ := b
  have i : C = A := congrArg (fun z => z.obj (edgePoint 0)) u
  have j : D = B := congrArg (fun z => z.obj (edgePoint 1)) u
  subst C D
  obtain rfl := edge_injective u
  obtain rfl := eq_of_heq (v.symm.trans x)
  exact w.trans y.symm

theorem outer (h : Z ⟶ W) (j : Y ⟶ bundle h) (a : X ⟶ bundle h)
    (l : N _⦋2⦌) (e : (N).δ 0 l = edge (j ≫ proj h))
    (v : (N).δ 1 l = edge (a ≫ proj h)) :
    ∃ x : N _⦋3⦌, (N).δ 0 x = triangle j (proj h) ∧
      (N).δ 1 x = triangle a (proj h) ∧ (N).δ 2 x = l ∧
      Tracks (edge (proj h)) ((N).δ 3 x) l := by
  obtain ⟨f,p,hp,q,rfl⟩ := prescribed _ _ _ e v
  have b : (hom X Z).δ 0 p = homEquiv' _ _ ((f ≫ j) ≫ proj h) := by rw [assoc]; exact hp
  obtain ⟨s,t⟩ := ends h a (f ≫ j) p q b
  obtain ⟨d,u,w,r⟩ := post_faces f j (proj h) _ t a s p hp (project _ _ _ _)
  refine ⟨_,d,u,w,?_⟩
  unfold Three.Diagram.face at r
  rw [r]
  refine ⟨_,_,proj h,adjust h a (f ≫ j) p,rfl,?_,?_⟩
  · exact heq_of_eq (trianglePath_withPath _ _ _ _)
  exact heq_of_eq ((trianglePath_withPath _ _ _ _).trans (project h a (f ≫ j) p).symm)

end GLCFoundations.EqualRect
