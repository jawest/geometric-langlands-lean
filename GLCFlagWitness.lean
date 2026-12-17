import GLCFlagSubcomplex
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {J : Type u} {D : Finset J ⥤ Kan.{u}} {X Y Z : Kan.{u}}
variable {a : nerve.{u} _⦋n⦌} {b : nerve.{u} _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}

open FieldStages (leg)
open PerfectNerve (Good)
variable {k : Type u} [Field k] (F : J → Ch k) (A : Ch k)

open PathExtension EndpointPath
def atTime (i : Fin 2) : 𝟙_ SSet.{u} ⟶ I where
  app t _ := SSet.stdSimplex.const 1 i t
  naturality _ _ _ := rfl

theorem atTime_eq (H : X.val ⊗ I ⟶ Y.val) (i : Fin 2) (f : X ⟶ Y)
    (h : endpoint _ i ≫ H = f) :
    atTime i ≫ MonoidalClosed.curry H = eHomEquiv SSet f := by
  apply MonoidalClosed.uncurry_injective
  change MonoidalClosed.uncurry (atTime i ≫ MonoidalClosed.curry H) =
    MonoidalClosed.uncurry (MonoidalClosed.curry ((ρ_ _).hom ≫ (show X.val ⟶ Y.val from f)))
  rw [MonoidalClosed.uncurry_natural_left,MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry,← h,← Category.assoc]
  rfl

theorem hom_edge (H : X.val ⊗ I ⟶ Y.val) (f g : X ⟶ Y)
    (h : endpoint _ 0 ≫ H = f) (l : endpoint _ 1 ≫ H = g) :
    ∃ v : (sHom X Y) _⦋1⦌, (sHom X Y).δ 1 v = homEquiv' _ _ f ∧
      (sHom X Y).δ 0 v = homEquiv' _ _ g := by
  let e := MonoidalClosed.curry H
  refine ⟨e.app (op ⦋1⦌) (ULift.up (𝟙 ⦋1⦌)),?_,?_⟩
  · refine (congrFun (e.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      (ULift.up (𝟙 ⦋1⦌))).symm.trans ?_
    refine Eq.trans ?_ (congrFun (NatTrans.congr_app (atTime_eq H 0 f h) (op ⦋0⦌)) PUnit.unit)
    apply congrArg (e.app (op ⦋0⦌))
    apply ULift.ext
    apply (show ∀ {f g : ⦋0⦌ ⟶ ⦋1⦌}, (∀ i, f.toOrderHom i = g.toOrderHom i) → f = g by
      intro f g h;ext i : 3; exact h i)
    intro i
    fin_cases i
    rfl
  refine (congrFun (e.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      (ULift.up (𝟙 ⦋1⦌))).symm.trans ?_
  refine Eq.trans ?_ (congrFun (NatTrans.congr_app (atTime_eq H 1 g l) (op ⦋0⦌)) PUnit.unit)
  apply congrArg (e.app (op ⦋0⦌))
  apply ULift.ext
  apply (show ∀ {f g : ⦋0⦌ ⟶ ⦋1⦌}, (∀ i, f.toOrderHom i = g.toOrderHom i) → f = g by
    intro f g h;ext i : 3; exact h i)
  intro i
  fin_cases i
  rfl

abbrev inclusion : union F A ⟶ whole F A := FiniteSupport.comparison F A

theorem witness (a : Good A) : Cylinder.Witness nerve (edge (inclusion F A)) := by
  obtain ⟨H,L,h,g,l,r,_⟩ := FiniteSupport.perfect F a
  let f := inclusion F A
  let q : whole F A ⟶ union F A := FiniteSupport.inverse F A a
  obtain ⟨x,u,v⟩ := hom_edge L (𝟙 (union F A)) (f ≫ q) l r
  obtain ⟨y,s,t⟩ := hom_edge H (𝟙 (whole F A)) (q ≫ f) h g
  obtain ⟨b,c,d⟩ := withPath_faces f q x v _ u
  obtain ⟨i,j,m⟩ := withPath_faces q f y t _ s
  refine ⟨_,_,b,j,c.trans i.symm,d.trans ?_,m.trans ?_⟩
  · exact (ConeRotation.identity_edge _).trans (congrArg (nerve.σ 0) (qedge f).src_eq.symm)
  exact (ConeRotation.identity_edge _).trans (congrArg (nerve.σ 0) (qedge f).tgt_eq.symm)

end GLCFoundations.Spaces.Subsets
