import GLCAffineCartierRealization
import GLCAffineCartierOperatorSheaf

/-!
# Horizontal descent for matching maps on the glued line

The maps on sections and on form coefficients are induced by the same
pair, using the two different frames. Their square on every open commutes
exactly when that pair lifts uniquely to a map of connection data.
-/

open CategoryTheory Opposite AlgebraicGeometry
open GLCSchemeModulePullback
open GLC1.ProjectiveLine.TwoChart (model Side)
namespace GLCAffineCartier.Descent
open TwoChart Geometry Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

section
variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
  {P Q : Connections k p}
local notation "j₀" => GLC1.ProjectiveLine.TwoChart.chartMap k Side.zero
local notation "j₁" => GLC1.ProjectiveLine.TwoChart.chartMap k Side.infinity
local notation "H" => intersection k
local notation "O" => ordinary k
local notation "T" => formFrame k
local notation "U" => forgetPair P
local notation "V" => forgetPair Q

variable (f : forgetPair P ⟶ forgetPair Q)

def IsHorizontal : Prop :=
  Commutes (nabla P) (nabla Q) (descend O f) (descend T f)

theorem test_zero :
    After j₀ (nabla P) (nabla Q) (descend O f) (descend T f) (fst T V) ↔
    Horizontal (chartAction P.zero) (chartAction Q.zero) (chartArrow f.zero) :=
  after_iff j₀ (nabla P) (nabla Q) (descend O f) (descend T f)
    (fst O U) (fst T U) (fst O V) (fst T V) _ _ (chartArrow f.zero)
    (left_bijective H (zeroFrame U) (infinityFrame U))
    (nabla_zero P) (nabla_zero Q) (descend_fst O f) (descend_fst T f)

theorem test_infinity :
    After j₁ (nabla P) (nabla Q) (descend O f) (descend T f) (snd T V) ↔
    Horizontal (chartAction P.infinity) (chartAction Q.infinity) (chartArrow f.infinity) :=
  after_iff j₁ (nabla P) (nabla Q) (descend O f) (descend T f)
    (snd O U) (snd T U) (snd O V) (snd T V) _ _ (chartArrow f.infinity)
    (right_bijective H (zeroFrame U) (infinityFrame U))
    (nabla_infinity P) (nabla_infinity Q) (descend_snd O f) (descend_snd T f)

theorem horizontal_iff :
    IsHorizontal (P := P) (Q := Q) f ↔ ∃! g : P ⟶ Q, forgetMap g = f := by
  rw [lift_iff, ← chart_horizontal, ← chart_horizontal,
    ← test_zero (P := P) (Q := Q), ← test_infinity (P := P) (Q := Q)]
  constructor
  · exact fun h => ⟨fun W x => congrArg ((fst T V).val.app (op W)) (h W x),
      fun W x => congrArg ((snd T V).val.app (op W)) (h W x)⟩
  · rintro ⟨h₀, h₁⟩ W x
    exact section_ext H ((T).iso V) (infinityFrame V) W (h₀ W x) (h₁ W x)

end

private def bundle {D : Type*} [Category D] {Z : Scheme.{u}} (L N : D ⥤ Z.Modules)
    (d : ∀ A U, Sec (L.obj A) U →+ Sec (N.obj A) U)
    (res : ∀ A {W V : Z.Opens} (i : V ⟶ W) x,
      d A V ((L.obj A).val.map i.op x) = (N.obj A).val.map i.op (d A W x))
    (h : ∀ {A B : D} (g : A ⟶ B), Commutes (d A) (d B) (L.map g) (N.map g)) :
    D ⥤ OperatorSheaf Z where
  obj A := ⟨L.obj A, N.obj A, d A, res A⟩
  map g := ⟨L.map g, N.map g, h g⟩
  map_id A := OperatorMap.ext (L.map_id A) (N.map_id A)
  map_comp a b := OperatorMap.ext (L.map_comp a b) (N.map_comp a b)

def realizeConnections (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p] :
    Connections k p ⥤ OperatorSheaf (model k) :=
  bundle (forgetPairs k p ⋙ realize (ordinary k)) (forgetPairs k p ⋙ realize (formFrame k))
    (fun A => nabla A) (fun A => nabla_res A) (fun {A B} g => by
      dsimp only [Functor.comp_map, Functor.comp_obj, forgetPairs, realize]
      exact (horizontal_iff (P := A) (Q := B) (forgetMap g)).mpr
        ⟨g, rfl, fun _ h => forget_injective h⟩)

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
  {P Q : Connections k p} (g : P ⟶ Q)

theorem base_map :
    ((realizeConnections k p).map g).base = descend (ordinary k) (forgetMap g) := by
  dsimp only [realizeConnections, bundle, Functor.comp_map, Functor.comp_obj, forgetPairs, realize]

theorem form_map :
    ((realizeConnections k p).map g).form = descend (formFrame k) (forgetMap g) := by
  dsimp only [realizeConnections, bundle, Functor.comp_map, Functor.comp_obj, forgetPairs, realize]

end
end GLCAffineCartier.Descent
