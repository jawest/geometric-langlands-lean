import GLCOverlapTransport
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Overlap
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right ( tip extend arr)
open Lifting (BeforeLast Horn Kept)
open Cylinder (route route_start route_end)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {b q y : X _⦋0⦌} {e : X _⦋1⦌} {p : X ⟶ Y}
  {A : P.Subcomplex} {m : (A : SSet) ⟶ Right.space b y}
  {h : P ⟶ Right.space (p.app _ b) (p.app _ y)}
open Cylinder (revTime)

/-- Necessity uses ordinary precomposition on the full solution. -/
theorem necessary [SSet.Quasicategory X] (s : X.δ 1 e = q) (l : X.δ 0 e = b)
    (a : Solved p A m h) : ∃ N : P ⟶ Right.space q y, Match p e A m h N := by
  obtain ⟨H,rfl,rfl⟩ := a
  letI := Reflection.reverse_quasi X
  let z := Fixed.proj (W := X) y
  let f : reverse P ⟶ Fixed.SliceAt (W := X) y := {
    app t x := Fixed.pack (W := X) (H.app t x).val (H.app t x).property.2
    naturality := by
      intro t r φ
      funext x
      apply Subtype.ext
      change (H.app r (P.map (Cylinder.revMap φ) x)).val =
        X.map (Span.turn (Span.shift (arr φ.unop))).op (H.app t x).val
      rw [Fixed.moveIndex]
      exact congrArg Subtype.val (congrFun (H.naturality (Cylinder.revMap φ)) x) }
  have h₀ : (reverse X).δ 1 e = b := (Reflection.reverse_face 1 e).trans l
  have h₁ : (reverse X).δ 0 e = q := (Reflection.reverse_face 0 e).trans s
  have hf (t) (x : (reverse P).obj t) :
      z.app t (f.app t x) = Cylinder.point (X := reverse X) b t := by
    refine (Fixed.project (W := X) _).trans ((H.app t x).property.1.trans ?_)
    change _ = X.map (Span.turn (SimplexCategory.const _ _ 0)).op b
    rw [show Span.turn (SimplexCategory.const ⦋t.unop.len⦌ ⦋0⦌ 0) = SimplexCategory.const _ _ 0
      from by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _]
  obtain ⟨F,v,r⟩ := Cylinder.advance (Cylinder.out_left (X := reverse X) y) e h₀
    (Cylinder.inside f hf)
  let N := Probe.read (W := X) (M := P) (q := q) (z := y)
    (Cylinder.inside (PathExtension.endpoint _ 1 ≫ F)
      (fun t x => (v t x _).trans (route_end h₁)))
  let V := fromOpposite F
  have src (t) (x : P.obj t) (i) : (start y).app t (V.app t (x,i)) = route e i := by
    refine (Fixed.project (W := X) _).symm.trans ((v t x (revTime i)).trans ?_)
    change X.map (Span.turn (Span.turn (arr i.down))).op _ = _
    rw [Span.turn_turn]
    rfl
  refine ⟨N,(A.ι ▷ 𝕀) ≫ V,V ≫ changeBase p y,fun t x i => src t x.val i,
    fun _ _ => rfl,fun t x => congrArg Subtype.val (r t x.val),?_,fun _ _ => rfl,?_,
    fun _ _ _ => rfl⟩
  · exact fun t x i => (FunctorToTypes.naturality _ _ p (Right.initial _).op
      (V.app t (x,i)).val).symm.trans (congrArg (p.app _) (src t x i))
  exact fun t x => congrArg (fun a : (Fixed.SliceAt (W := X) y).obj t => p.app _ a.val) (r t x)

/-- The additional cylinder on the overlap is a sharp local criterion. -/
theorem match_iff [SSet.Quasicategory X] (hp : BeforeLast p)
    (s : X.δ 1 e = q) (l : X.δ 0 e = b) :
    Solved p A m h ↔ ∃ N : P ⟶ Right.space q y, Match p e A m h N :=
  ⟨necessary s l,fun ⟨_,w⟩ => restore hp s l w⟩

end GLCFoundations.FilteredField.Overlap
