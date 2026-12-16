import GLCAffineCartierPresented
import GLCAffineCartierFaithful
import GLCAffineCartierTensorDescent

/-!
# Signed Cartier equivalence on presented sheaves

Both categories keep the chosen matching data. Arrows are actual
module sheaf maps admitting a lift. On the connection side the lift
condition is equivalent to an underlying matching lift and the intrinsic
horizontal equation with the signed canonical line on every open.
-/

open CategoryTheory AlgebraicGeometry Opposite
open GLC1.ProjectiveLine.TwoChart (model)
namespace GLCAffineCartier.Signed
open TwoChart Geometry Regular Forms Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

variable (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p]
local notation "F" => realize (ordinary k)
local notation "G" => forgetPairs k p ⋙ realize (ordinary k)

abbrev ModulesOnLine := Presented (realize (ordinary k))
abbrev ConnectionsOnLine := Presented (forgetPairs k p ⋙ realize (ordinary k))

def cartier : ModulesOnLine k ≌ ConnectionsOnLine k p :=
  onPresented F G (matchingEquivalence k p)

variable {k p}
local notation "Z" => model k
local notation "O" => ordinary k
local notation:max "S" A:max => sheaf (forgetPair A)

section
variable {P Q : Connections k p} (f : S P ⟶ S Q)

/-- The only sheaf map in the datum is the underlying map. The map
on one-forms is determined by the signed tensor universal property. -/
def signedHorizontal : Prop :=
  Commutes (nabla P) (nabla Q) f (tensorMap (P := P) (Q := Q) f)

theorem matching_horizontal (h : forgetPair P ⟶ forgetPair Q) :
    signedHorizontal (P := P) (Q := Q) (descend O h) ↔ ∃! a : P ⟶ Q, forgetMap a = h := by
  unfold signedHorizontal
  rw [tensor_descend]
  exact horizontal_iff h

theorem arrow_iff :
    (∃ a : (present G).obj P ⟶ (present G).obj Q, a.val = f) ↔
      (∃ b : forgetPair P ⟶ forgetPair Q, descend O b = f) ∧
        signedHorizontal (P := P) (Q := Q) f := by
  refine (present_iff G (X := P) (Y := Q) f).trans ?_
  change (∃ a : P ⟶ Q, descend O (forgetMap a) = f) ↔ _
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨⟨forgetMap b, rfl⟩, ?_⟩
    exact (matching_horizontal (P := P) (Q := Q) (forgetMap b)).mpr
      ⟨b, rfl, fun _ h => forget_injective h⟩
  · rintro ⟨⟨b, rfl⟩, hb⟩
    obtain ⟨a, ha, _⟩ := (matching_horizontal (P := P) (Q := Q) b).mp hb
    exact ⟨a, congrArg (fun t : forgetPair P ⟶ forgetPair Q => descend O t) ha⟩

end

/-- Realization in sheaves with operators. Its form map is determined
by tensoring the base map with the signed line, as proved below. -/
def signedRealization (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p] :
    ConnectionsOnLine k p ⥤ OperatorSheaf (model k) :=
  recover (forgetPairs k p ⋙ realize (ordinary k)) ⋙ realizeConnections k p

local notation "L" => signedRealization k p

theorem realized_arrow {P Q : Connections k p} (g : P ⟶ Q) :
    (L).map ((present G).map g) = (realizeConnections k p).map g := by
  exact congrArg (fun a : P ⟶ Q => (realizeConnections k p).map a) (recover_present G g)

theorem realized_tensor {X Y : ConnectionsOnLine k p} (a : X ⟶ Y) :
    ((L).map a).form = tensorMap (P := X.charts) (Q := Y.charts) a.val := by
  let g : X.charts ⟶ Y.charts := (recover G).map a
  have h : descend O (forgetMap g) = a.val := a.property.choose_spec
  exact (form_map g).trans ((tensor_descend (P := X.charts) (Q := Y.charts) (forgetMap g)).symm.trans
    (congrArg (tensorMap (P := X.charts) (Q := Y.charts)) h))

/-- The unit of `cartier` and its inverse agree with the previously
glued sheaf maps at every module presentation. -/
theorem signed_unit (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p] :
    UnitComparison (realize (ordinary k)) (forgetPairs k p ⋙ realize (ordinary k))
      (matchingEquivalence k p) (sheafUnit k p) :=
  unit_comparison _ _ _

/-- Both counit components are compared in the category of sheaves
with operators, including the map on forms on every open. -/
theorem signed_counit (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p] :
    CounitComparison (realize (ordinary k)) (forgetPairs k p ⋙ realize (ordinary k))
      (matchingEquivalence k p) (realizeConnections k p) (sheafCounit k p) :=
  counit_comparison _ _ _ _

end
end GLCAffineCartier.Signed
