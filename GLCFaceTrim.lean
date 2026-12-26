import GLCStageVary
import GLCFaceArrow

/-! Restriction in the diagram variable, retaining the marked terminal vertex. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.CoherentThree.Slice
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CochainComplex CochainComplex.HomComplex ConeTrack ConeRotation
variable {k : Type u} [Field k] {A B T P : Ch k} {f : A ⟶ B} {g : B ⟶ T} {l : A ⟶ T}

open HigherRight MonoidalCategory PathExtension EndpointPath
open CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open CoherentNerve.Span (reverse turn clock)
open SimplicialModule
open FieldStages.Mapping (Space)
variable {K L : SSet.{u+1}}

local instance : SimplicialCategory (Ch k) := mappingSimplicialCategory k
variable {U V W Q : Ch k} {w : Track f g l}


namespace Moving
variable {p n : ℕ}

namespace Frame
variable {m r : ℕ} {d : Frame T p} {e : Frame T n} {g : Frame T m}

structure Cut (d : Frame T p) (e : Frame T n) where
  arrow : Δ[n] ⟶ Δ[p]
  front : arrow ≫ d.base = e.base
  tip : finalPt n ≫ arrow = finalPt p

namespace Cut

def raw {x : Δ[p] ⟶ N k} {y : Δ[n] ⟶ N k} (a : Δ[n] ⟶ Δ[p])
    (h : a ≫ x = y) (U : Ch k) :
    reverse (fixedAt x (Right.point U)) ⟶ reverse (fixedAt y (Right.point U)) where
  app _ v := ⟨(Cocones.restrict a h).app _ v.val,v.property⟩
  naturality _ _ _ := rfl

theorem raw_comp {x : Δ[p] ⟶ N k} {y : Δ[n] ⟶ N k} {z : Δ[m] ⟶ N k}
    {a : Δ[n] ⟶ Δ[p]} {b : Δ[m] ⟶ Δ[n]} {c : Δ[m] ⟶ Δ[p]}
    (ha : a ≫ x = y) (hb : b ≫ y = z) (hc : c ≫ x = z)
    (h : b ≫ a = c) (U : Ch k) :
    raw a ha U ≫ raw b hb U = raw c hc U := by
  subst c
  rfl

def readLast (T : Ch k) (x : Δ[0] ⟶ N k)
    (h : SSet.yonedaEquiv x = Right.point T) (U : Ch k) :
    reverse (fixedAt x (Right.point U)) ≅ R T U :=
  singletonIso _ _ ≪≫
    (Reflection.mapsIso (Reflection.nerveIso (Ch k)) (Reflection.opposite_point U)
      (by rw [h]; exact Reflection.opposite_point T) :
        Cylinder.Inc (SSet.yonedaEquiv x) (Right.point U) ≅ Right.hom (op U) (op T)) ≪≫
    Right.flagsIso (op U) (op T) ≪≫ (rightIso k U T).symm

theorem last_eq {x : Δ[p] ⟶ N k} {y : Δ[0] ⟶ N k}
    {a : Δ[0] ⟶ Δ[p]} (ha : a ≫ x = y)
    (h : SSet.yonedaEquiv y = Right.point T)
    (h' : SSet.yonedaEquiv (a ≫ x) = Right.point T) (U : Ch k) :
    raw a ha U ≫ (readLast T y h U).hom =
      raw a (x:=x) rfl U ≫ (readLast T (a ≫ x) h' U).hom := by
  subst y
  rfl

def restrict (i : Cut d e) (U : Ch k) : d.space U ⟶ e.space U :=
  raw i.arrow i.front U

theorem observe (i : Cut d e) (U : Ch k) :
    i.restrict U ≫ e.observe U = d.observe U := by
  have a : finalPt p ≫ d.base = finalPt n ≫ e.base := by
    rw [← i.tip,assoc,i.front]
  have b := raw_comp i.front (rfl : finalPt n ≫ e.base = _) a i.tip U
  refine Eq.trans ?_ (last_eq a e.last d.last U)
  rw [← b,assoc]
  rfl

def thenCut (i : Cut d e) (j : Cut e g) : Cut d g where
  arrow := j.arrow ≫ i.arrow
  front := by rw [assoc,i.front,j.front]
  tip := by rw [← assoc,j.tip,i.tip]

theorem intersection {f : Frame T r} (i : Cut d e) (j : Cut d g)
    (l : Cut e f) (r : Cut g f) (h : l.arrow ≫ i.arrow = r.arrow ≫ j.arrow)
    (U : Ch k) :
    i.restrict U ≫ l.restrict U = j.restrict U ≫ r.restrict U :=
  raw_comp i.front l.front (j.thenCut r).front h U

end Cut
end Frame

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
