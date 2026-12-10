import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.Equivalence

/-!
# GLC I §1.6: the compact-stage factorization in ordinary categories

All categories and predicates are parameters. `K` models the automorphic
compact subcategory, `I` models IndCoh with nilpotent singular support, and
`Q` models QCoh. Neither compactness nor the boundedness predicates are
constructed here, and no Ind-extension is asserted.
-/

open CategoryTheory
set_option warningAsError true

namespace GLC1.CompactLift

variable {K I Q : Type*} [Category K] [Category I] [Category Q]
variable {P : ObjectProperty I} {B : ObjectProperty Q}
variable (Ψ : I ⥤ Q) (e : P.FullSubcategory ≌ B.FullSubcategory)
variable (F : K ⥤ Q) (hF : ∀ X, B (F.obj X))

/-- The lift before inclusion into the unbounded target. Boundedness
is supplied only for objects in the domain of the restricted functor. -/
def boundedLift : K ⥤ P.FullSubcategory :=
  B.lift F hF ⋙ e.inverse

/-- The lift on the compact-stage domain, valued in the ambient target. -/
def lift : K ⥤ I :=
  boundedLift e F hF ⋙ P.ι

/-- The comparison is natural, not merely a family of objectwise isomorphisms.
The square identifies the bounded equivalence with the restriction of coarsening. -/
def comparison (square : e.functor ⋙ B.ι ≅ P.ι ⋙ Ψ) :
    lift e F hF ⋙ Ψ ≅ F :=
  let G := B.lift F hF
  let J := boundedLift e F hF
  calc
    (J ⋙ P.ι) ⋙ Ψ ≅ J ⋙ (P.ι ⋙ Ψ) := Functor.associator _ _ _
    _ ≅ J ⋙ (e.functor ⋙ B.ι) := isoWhiskerLeft J square.symm
    _ ≅ (J ⋙ e.functor) ⋙ B.ι := (Functor.associator _ _ _).symm
    _ ≅ (G ⋙ (e.inverse ⋙ e.functor)) ⋙ B.ι :=
      isoWhiskerRight (Functor.associator _ _ _) _
    _ ≅ (G ⋙ 𝟭 _) ⋙ B.ι := isoWhiskerRight (isoWhiskerLeft G e.counitIso) _
    _ ≅ G ⋙ B.ι := isoWhiskerRight (Functor.rightUnitor G) _
    _ ≅ F := B.liftCompιIso F hF

/-- The isomorphism between any two bounded lifts with specified comparisons
is obtained by full faithfulness on functor categories. No global full
faithfulness of coarsening is required. -/
noncomputable def boundedLiftIso (square : e.functor ⋙ B.ι ≅ P.ι ⋙ Ψ)
    {L M : K ⥤ P.FullSubcategory}
    (l : (L ⋙ P.ι) ⋙ Ψ ≅ F) (m : (M ⋙ P.ι) ⋙ Ψ ≅ F) : L ≅ M :=
  let H := e.functor ⋙ B.ι
  let ff := (Functor.FullyFaithful.ofFullyFaithful H).whiskeringRight K
  ff.preimageIso
    (isoWhiskerLeft L square ≪≫ (Functor.associator _ _ _).symm ≪≫
      l ≪≫ m.symm ≪≫ Functor.associator _ _ _ ≪≫ isoWhiskerLeft M square.symm)

-- Smoke test: identity coarsening yields the original functor, naturally.
example (F : K ⥤ Q) (h : ∀ X, B (F.obj X)) :
    lift ((CategoryTheory.Equivalence.refl : B.FullSubcategory ≌ B.FullSubcategory)) F h ≅ F := by
  let e := (CategoryTheory.Equivalence.refl : B.FullSubcategory ≌ B.FullSubcategory)
  let square : e.functor ⋙ B.ι ≅ B.ι ⋙ 𝟭 Q :=
    Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm
  exact (Functor.rightUnitor (lift e F h)).symm ≪≫ comparison (𝟭 Q) e F h square

end GLC1.CompactLift
