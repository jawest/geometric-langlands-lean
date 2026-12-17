import GLCAffineCartierChartSigned

/-! The functor to sheaves with operators is fully faithful. The base
map determines the map on forms by the signed tensor identity. -/

open CategoryTheory AlgebraicGeometry
open GLC1.ProjectiveLine.TwoChart (model)
namespace GLCAffineCartier.ChartAffine
open Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
  {A B : FlatSheaf k p}

def signedArrow (f : A ⟶ B) : operator A ⟶ operator B where
  base := f.val
  form := onForms (A := A) (B := B) f.val
  horizontal := (signed_iff (A := A) (B := B) f.val).mpr f.property

theorem operator_ext {f g : operator A ⟶ operator B} (h : f.base = g.base) : f = g :=
  OperatorMap.ext h (((form_forced (A := A) (B := B) f.base f.form f.horizontal).symm.trans
    (congrArg (onForms (A := A) (B := B)) h)).trans
      (form_forced (A := A) (B := B) g.base g.form g.horizontal))

theorem signed_arrow_iff (f : A.carrier ⟶ B.carrier) :
    (∃ g : A ⟶ B, g.val = f) ↔
      Commutes (operator A).op (operator B).op f (onForms (A := A) (B := B) f) := by
  rw [signed_iff]
  exact ⟨fun ⟨g, hg⟩ => hg ▸ g.property, fun h => ⟨⟨f, h⟩, rfl⟩⟩

variable (k p)

def signedFunctor : FlatSheaf k p ⥤ OperatorSheaf (model k) where
  obj := operator
  map f := signedArrow f
  map_id _ := operator_ext rfl
  map_comp _ _ := operator_ext rfl

instance signedFull : (signedFunctor k p).Full where
  map_surjective {A B} g := by
    have h := (signed_iff (A := A) (B := B) g.base).mp (by
      rw [form_forced (A := A) (B := B) _ _ g.horizontal]
      exact g.horizontal)
    exact ⟨⟨g.base, h⟩, operator_ext (A := A) (B := B) rfl⟩

instance signedFaithful : (signedFunctor k p).Faithful where
  map_injective {A B} _ _ h :=
    Subtype.ext (congrArg (fun a : operator A ⟶ operator B => a.base) h)

end
end GLCAffineCartier.ChartAffine
