import GLCSignedCospanField
import GLCSquareTotalCriterion

/-! # Read both triangle paths with their actual common diagonal -/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex Simplicial SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SquareTotal
open CoherentNerve ConeRotation FiberCone
variable {k : Type u} [Field k]
local instance : SimplicialCategory (CochainComplex (ModuleCat.{u} k) ℤ) :=
  mappingSimplicialCategory k
abbrev Ch (k : Type u) [Field k] := CochainComplex (ModuleCat.{u} k) ℤ
local notation "K" => Ch k
variable {X A B Y : CochainComplex (ModuleCat.{u} k) ℤ}

theorem triangle_data {C : Type v} [Category.{u} C] [SimplicialCategory C]
    (t : (SimplicialNerve C) _⦋2⦌) :
    ∃ (P R S : C) (a : P ⟶ R) (b : R ⟶ S) (d : P ⟶ S) (x : (sHom P S) _⦋1⦌)
      (h : (sHom P S).δ 0 x = homEquiv' _ _ (a ≫ b)),
      (sHom P S).δ 1 x = homEquiv' _ _ d ∧ t = withPath a b x h :=
  ⟨_,_,_,short01 t,short12 t,long02 t,trianglePath t,trianglePath_tgt t,
    trianglePath_src t,(reconstruct t).symm⟩

structure Cell (f : X ⟶ A) (g : X ⟶ B) (i : A ⟶ Y) (j : B ⟶ Y) where
  d : X ⟶ Y
  l : (mappingModule k X Y) _⦋1⦌
  r : (mappingModule k X Y) _⦋1⦌
  ls : (sHom X Y).δ 1 l = homEquiv' _ _ d
  rs : (sHom X Y).δ 1 r = homEquiv' _ _ d
  lt : (sHom X Y).δ 0 l = homEquiv' _ _ (f ≫ i)
  rt : (sHom X Y).δ 0 r = homEquiv' _ _ (g ≫ j)

variable {f : X ⟶ A} {g : X ⟶ B} {i : A ⟶ Y} {j : B ⟶ Y}
  (c : Cell f g i j)

def Cell.lo := withPath f i c.l c.lt
def Cell.hi := withPath g j c.r c.rt

theorem present (Q : Square.Diagram (Square.FieldNerve k)) :
    ∃ (P L R S : K) (a : P ⟶ L) (b : P ⟶ R) (p : L ⟶ S) (q : R ⟶ S)
      (z : Cell a b p q), Square.lo Q = z.lo ∧ Square.hi Q = z.hi := by
  obtain ⟨P,L,S,a,p,d,x,hx,sx,ex⟩ := triangle_data (C := K) (Square.lo Q)
  obtain ⟨P',R,S',b,q,e,y,hy,sy,ey⟩ := triangle_data (C := K) (Square.hi Q)
  have H : edge d = edge e := by
    have w := Square.diagonal Q
    rw [ex,ey] at w
    exact (withPath_faces a p x hx d sx).2.2.symm.trans
      (w.trans (withPath_faces b q y hy e sy).2.2)
  have u : P = P' := congrArg (fun z : (SimplicialNerve K) _⦋1⦌ => z.obj (edgePoint 0)) H
  have v : S = S' := congrArg (fun z : (SimplicialNerve K) _⦋1⦌ => z.obj (edgePoint 1)) H
  subst P' S'
  obtain rfl := edge_injective H
  exact ⟨P,L,R,S,a,b,p,q,⟨d,x,y,sx,sy,hx,hy⟩,ex,ey⟩

def Cell.track : Cochain X Y (-1) :=
  (simplexRead k X Y 1).hom c.l - (simplexRead k X Y 1).hom c.r

theorem read_boundary (a b : X ⟶ Y) (x : (mappingModule k X Y) _⦋1⦌)
    (p : (sHom X Y).δ 1 x = homEquiv' _ _ a) (q : (sHom X Y).δ 0 x = homEquiv' _ _ b) :
    δ (-1) 0 ((simplexRead k X Y 1).hom x) = Cochain.ofHom b - Cochain.ofHom a := by
  rw [mappingSimplicialCategory_vertex k] at p q
  change ((mappingModule k X Y).δ 1).hom x = _ at p
  change ((mappingModule k X Y).δ 0).hom x = _ at q
  rw [FiberCone.edge_boundary,p,q,map_sub,simplexRead_vertex,simplexRead_vertex,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem Cell.track_d : δ (-1) 0 c.track = Cochain.ofHom (f ≫ i) - Cochain.ofHom (g ≫ j) := by
  rw [Cell.track,δ_sub,read_boundary _ _ c.l c.ls c.lt,read_boundary _ _ c.r c.rs c.rt,
    sub_sub_sub_cancel_right]

end GLCFoundations.SquareTotal
