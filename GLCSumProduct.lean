import GLCSumBuild
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sums
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
variable {J : Type u} (F : J → Ch k)

abbrev total := ∐ F
abbrev inj (j : J) : F j ⟶ total F := Sigma.ι F j

abbrev pre (f : X ⟶ Y) (Z : Ch k) : sHom Y Z ⟶ sHom X Z :=
  underlyingMap (restrict k Z f)

theorem pre_comp (f : X ⟶ Y) {T : Ch k}
    (x : (sHom Y Z).obj t) (y : (sHom Z T).obj t) :
    (pre f T).app t ((sHomComp Y Z T).app t (x,y)) =
      (sHomComp X Z T).app t ((pre f Z).app t x,y) := by
  rw [pre,pre,← ConeTrack.precomposition,← ConeTrack.precomposition]
  exact (congrFun (NatTrans.congr_app (e_assoc SSet X Y Z T) t)
    ((eHomEquiv SSet f).app t PUnit.unit,x,y)).symm

theorem glue (Y : Ch k) (z : ∀ j, (sHom (F j) Y).obj t) :
    ∃! x : (sHom (total F) Y).obj t, ∀ j, (pre (inj F j) Y).app t x = z j :=
  Outgoing.sum_glue Y (coproductIsCoproduct F) t.unop.len z

theorem detect (Y : Ch k) (x y : (sHom (total F) Y).obj t)
    (h : ∀ j, (pre (inj F j) Y).app t x = (pre (inj F j) Y).app t y) : x = y :=
  (glue F Y (t := t) (fun j => (pre (inj F j) Y).app t y)).unique h (fun _ => rfl)

def merge {K : SSet.{u}} (Y : Ch k) (z : ∀ j, K ⟶ sHom (F j) Y) :
    K ⟶ sHom (total F) Y where
  app t x := (glue F Y (fun j => (z j).app t x)).choose
  naturality t s θ := by
    funext x
    apply detect F Y (t := s)
    intro j
    refine ((glue F Y (fun j => (z j).app s (K.map θ x))).choose_spec.1 j).trans ?_
    refine (congrFun ((z j).naturality θ) x).trans ?_
    let a := glue F Y (fun j => (z j).app t x)
    exact (congrArg ((sHom _ _).map θ) (a.choose_spec.1 j).symm).trans
      (congrFun ((pre (inj F j) Y).naturality θ) a.choose).symm

theorem merge_pre {K : SSet.{u}} (Y : Ch k) (z : ∀ j, K ⟶ sHom (F j) Y)
    (x : K.obj t) (j : J) :
    (pre (inj F j) Y).app t ((merge F Y z).app t x) = (z j).app t x :=
  (glue F Y (fun j => (z j).app t x)).choose_spec.1 j

end GLCFoundations.FieldStages.Weights.Sums
