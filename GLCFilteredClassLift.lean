import GLCFilteredWindow
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}
open Simplicial Opposite SimplicialCategory
open CoherentNerve CoherentNerve.Cocones
variable {n m : ℕ}

open FieldStages.Weights.Telescope.Idem

open FieldStages.Weights.Telescope
open FiniteSubcomplex
local notation "Q" => HomotopyCategory.quotient (FieldStages.Mod k) (ComplexShape.up ℤ)

theorem telescope_lift {F : ℕ → Ch k} (f : ∀ i, F i ⟶ F (i+1))
    (n : ℤ) (x : (telescope f).homology n) :
    ∃ i, ∃ y, (homologyMap (legMap f i) n).hom y = x := by
  obtain ⟨S,y,e⟩ := class_factor (telescope f) n x
  obtain ⟨i,m,p⟩ := Compact.factors f (FieldStages.support (ULift.{u} ℕ) (perfect S))
    ((Q).map (inc S))
  have h := HomotopyCategory.homotopyOfEq (Quot.out m ≫ legMap f i) (inc S) (by
    rw [Functor.map_comp,HomotopyCategory.quotient_map_out,p])
  refine ⟨i,(homologyMap (Quot.out m) n).hom y,?_⟩
  change (homologyMap (Quot.out m) n ≫ homologyMap (legMap f i) n).hom y = _
  rw [← homologyMap_comp,h.homologyMap_eq]
  exact e

/-- Passing through a specified intermediate cocone does not lose any
class arriving by an edge from an initial cocone. -/
theorem through {K : SSet.{u+1}} {d : K ⟶ ambient k}
    {a b : (under d) _⦋1⦌} (ha : IsColimitVertex d ((under d).δ 1 a))
    (end_eq : (under d).δ 0 a = (under d).δ 0 b)
    {f : X ⟶ Y} {g : A ⟶ Y} (hf : a.tip = edge f) (hg : b.tip = edge g) :
    ∃ r : X ⟶ A, Nonempty (Homotopy f (r ≫ g)) := by
  have h := Assembly.anchored_of_initial ha
  obtain ⟨u,l,r⟩ := h.edge ((under d).δ 1 b)
  obtain ⟨w,wu,wa,wb⟩ := Assembly.Frame.triangle u a b (l.symm ▸ h) l.symm end_eq r
  obtain ⟨p,t⟩ := Transfer.chain_of_edge (X := X) (Y := A) u.tip
    ((congrArg ConeData.tip l).trans ((congrArg ((ambient k).δ 1) hf).trans
      (simplicialNerveVertices.injective rfl)))
    ((congrArg ConeData.tip r).trans ((congrArg ((ambient k).δ 1) hg).trans
      (simplicialNerveVertices.injective rfl)))
  refine ⟨p,(mappingGen_eq_iff k _ _).mp ?_⟩
  rw [gen_comp]
  exact gen_triangle _ _ _ w.tip ⟨(congrArg ConeData.tip wu).trans t,
    (congrArg ConeData.tip wb).trans hg,(congrArg ConeData.tip wa).trans hf⟩

end GLCFoundations.FilteredField
