import GLCAffineCartierHorizontal

/-!
# Natural Cartier round trips after sheaf realization

The source categories still remember both charts and their Laurent
frames. On the module side the unit is a natural sheaf isomorphism.
On the connection side the counit also intertwines the operators on
every open, using the separately glued form sheaves.
-/

open CategoryTheory Opposite AlgebraicGeometry
namespace GLCAffineCartier.Descent
open TwoChart Geometry Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

/-- The inverse lifts any given section, preserving its derivative under
the forward form map. In particular a nonzero derivative stays nonzero. -/
theorem operator_roundtrip {Z : Scheme.{u}} {A D : OperatorSheaf Z} (e : A ≅ D)
    (U : Z.Opens) (x : Sec D.source U) (h : D.op U x ≠ 0) :
    ∃ y : Sec A.source U, e.hom.base.val.app (op U) y = x ∧
      e.hom.form.val.app (op U) (A.op U y) = D.op U x ∧ A.op U y ≠ 0 := by
  let y := e.inv.base.val.app (op U) x
  have hy : e.hom.base.val.app (op U) y = x :=
    iso_cancel ((sourceFunctor Z).mapIso e).symm U x
  have hd := e.hom.horizontal U y
  rw [hy] at hd
  refine ⟨y, hy, hd, fun hz => h ?_⟩
  rw [← hd, hz, map_zero]

section
variable {A B D : Type*} [Category A] [Category B] [Category D] (e : A ≌ B)

private def afterUnit (L : A ⥤ D) : L ≅ (e.functor ⋙ e.inverse) ⋙ L :=
  isoWhiskerRight e.unitIso L

private def afterCounit (L : B ⥤ D) : (e.inverse ⋙ e.functor) ⋙ L ≅ L :=
  isoWhiskerRight e.counitIso L

private theorem unit_app (L : A ⥤ D) (a : A) :
    (afterUnit e L).hom.app a = L.map (e.unit.app a) := rfl

private theorem counit_app (L : B ⥤ D) (b : B) :
    (afterCounit e L).hom.app b = L.map (e.counit.app b) := rfl

end

variable (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p]
local notation "E" => matchingEquivalence k p
local notation "M" => realize (ordinary k)
local notation "R" => realizeConnections k p

def sheafUnit : M ≅ ((E).functor ⋙ (E).inverse) ⋙ M :=
  afterUnit E M

def sheafCounit : ((E).inverse ⋙ (E).functor) ⋙ R ≅ R :=
  afterCounit E R

local notation "η" => sheafUnit k p
local notation "ε" => sheafCounit k p
local notation "F" => GLCAffineCartier.equivalence k p
local notation "O" => ordinary k
local notation "T" => formFrame k

theorem unit_affine (A : Modules k) :
    ((E).unit.app A).zero.affine = (F).unit.app A.zero.affine ∧
    ((E).unit.app A).infinity.affine = (F).unit.app A.infinity.affine := ⟨rfl, rfl⟩

theorem counit_affine (P : Connections k p) :
    ((E).counit.app P).zero.affine = (F).counit.app P.zero.affine ∧
    ((E).counit.app P).infinity.affine = (F).counit.app P.infinity.affine := ⟨rfl, rfl⟩

/-- The unit glues the chart units. Apply `descend_fst` and
`descend_snd` to read its two projections. -/
theorem unit_map (A : Modules k) :
    (η).hom.app A = descend O ((E).unit.app A) :=
  unit_app E M A

/-- The same affine counits induce the source and form maps, with
different gluing frames. Horizontality on all opens is part of the
operator isomorphism. -/
theorem counit_map (P : Connections k p) :
    ((ε).hom.app P).base = descend O (forgetMap ((E).counit.app P)) ∧
    ((ε).hom.app P).form = descend T (forgetMap ((E).counit.app P)) := by
  dsimp only [sheafCounit, counit_app]
  exact ⟨base_map _, form_map _⟩

end
end GLCAffineCartier.Descent
