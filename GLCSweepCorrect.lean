import GLCSweepLinear
/-! # The correction keeping the projection to the end fixed -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q l r : ℕ}
variable (c : (fiber T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}

open PathExtension EndpointPath
variable (u v : (fiber T X) _⦋n⦌) (w : vectors X) (a : (BK.flag X w) _⦋n⦌)

theorem diagonal_affine :
    diagonalFamily T X (affine T X c u v) w a =
      Linear.sub (A := piece T X w) (diagonalFamily T X c w a)
        (Linear.sub (A := piece T X w) (diagonalFamily T X v w a) (diagonalFamily T X u w a)) := by
  apply Family.ext
  funext x
  apply NatTrans.ext
  funext t b
  let f := MappingFiber.restrict k T (leg (Outgoing.cell X) (node X w a x) (elt X w a x))
  let e := fun (z : (fiber T X) _⦋n⦌) =>
    read T X z (chain X w a) (i := x) (j := Span.flip x) (mirror b)
  change (f.app t).hom (e (affine T X c u v)) = (f.app t).hom (e c) -
    ((f.app t).hom (e v) - (f.app t).hom (e u))
  unfold e
  rw [affine_read,map_sub,map_add]
  abel

theorem oriented_affine :
    (show (piece T X w) _⦋n⦌ from oriented T X (affine T X c u v) w a) =
    (show (piece T X w) _⦋n⦌ from oriented T X c w a) -
      ((show (piece T X w) _⦋n⦌ from oriented T X v w a) -
        (show (piece T X w) _⦋n⦌ from oriented T X u w a)) := by
  let f := ((orient (piece T X w)).app (op ⦋n⦌)).hom
  let z := fun x => Linear.integral (A := piece T X w) (diagonalFamily T X x w a)
  change f (z (affine T X c u v)) = f (z c) - (f (z v) - f (z u))
  unfold z
  rw [diagonal_affine,Linear.integral_sub,Linear.integral_sub,map_sub,map_sub]

theorem agree_compare (h : toEnd T X c = toEnd T X v) :
    oriented T X c w a = oriented T X v w a := by
  have e := sample_toEnd T X (t := op ⦋n⦌) c w a
  rw [h,sample_toEnd] at e
  exact e.symm

theorem affine_over (h : toEnd T X c = toEnd T X v) :
    toEnd T X (affine T X c u v) = toEnd T X u := by
  apply BK.get_ext T X
  intro j
  rw [get_toEnd,get_toEnd]
  apply NatTrans.ext
  funext t b
  let θ := arr b.2.down
  let y := fun z => (fiber T X).map θ.op z
  have eq : toEnd T X (y c) = toEnd T X (y v) := by
    have r (w : (fiber T X) _⦋n⦌) : toEnd T X (y w) = (BK.total T X).map θ.op (toEnd T X w) :=
      congrArg ULift.down (congrFun ((compare T X).naturality θ.op) w)
    rw [r,r,h]
  change oriented T X (n := t.unop.len) ((fiber T X).map θ.op (affine T X c u v)) j b.1 =
    oriented T X (n := t.unop.len) (y u) j b.1
  rw [← affine_pull]
  have l := oriented_affine T X (n := t.unop.len) (y c) (y u) (y v) j b.1
  rw [agree_compare T X (n := t.unop.len) (y c) (y v) j b.1 eq,sub_sub_cancel] at l
  exact l

end GLCFoundations.FieldStages.Weights.Sweep
