import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! Ordinary limits of cosimplicial diagrams are determined by the first two cofaces. -/
open CategoryTheory CategoryTheory.Limits Simplicial
namespace GLCCosimplicialLimit
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
variable {C : Type u} [Category.{v} C]

abbrev vertex (n : SimplexCategory) (i : Fin (n.len+1)) : ⦋0⦌ ⟶ n :=
  SimplexCategory.const ⦋0⦌ n i

abbrev d₀ (X : CosimplicialObject C) := X.map (SimplexCategory.δ (n := 0) 0)
abbrev d₁ (X : CosimplicialObject C) := X.map (SimplexCategory.δ (n := 0) 1)

theorem δ₀_vertex : SimplexCategory.δ (n := 0) 0 = vertex ⦋1⦌ 1 := by
  apply SimplexCategory.Hom.ext_zero_left
  decide

theorem δ₁_vertex : SimplexCategory.δ (n := 0) 1 = vertex ⦋1⦌ 0 := by
  apply SimplexCategory.Hom.ext_zero_left
  decide

/-- A map equalizing the two cofaces induces the same map at every vertex. -/
theorem all_vertices {X : CosimplicialObject C} {V : C} (f : V ⟶ X.obj ⦋0⦌)
    (h : f ≫ d₀ X = f ≫ d₁ X) (n : SimplexCategory) (i : Fin (n.len+1)) :
    f ≫ X.map (vertex n i) = f ≫ X.map (vertex n 0) := by
  let e : ⦋1⦌ ⟶ n := SimplexCategory.mkOfLe (0 : Fin (n.len+1)) i (Fin.zero_le i)
  have h₀ : SimplexCategory.δ (n := 0) 0 ≫ e = vertex n i := by
    rw [δ₀_vertex, SimplexCategory.const_comp]
    rfl
  have h₁ : SimplexCategory.δ (n := 0) 1 ≫ e = vertex n 0 := by
    rw [δ₁_vertex, SimplexCategory.const_comp]
    rfl
  rw [← h₀, ← h₁, Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun a => a ≫ X.map e) h

/-- Every equalizing arrow extends to an ordinary cone over all simplex maps. -/
def coneOf {X : CosimplicialObject C} {V : C} (f : V ⟶ X.obj ⦋0⦌)
    (h : f ≫ d₀ X = f ≫ d₁ X) : Cone X where
  pt := V
  π :=
    { app n := f ≫ X.map (vertex n 0)
      naturality := by
        intro n m a
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc,
          ← Functor.map_comp, SimplexCategory.const_comp]
        exact (all_vertices f h m (a.toOrderHom 0)).symm }

@[simp] theorem coneOf_app_zero {X : CosimplicialObject C} {V : C} (f : V ⟶ X.obj ⦋0⦌)
    (h : f ≫ d₀ X = f ≫ d₁ X) :
    (coneOf f h).π.app ⦋0⦌ = f := by
  change f ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = f
  rw [SimplexCategory.const_eq_id, X.map_id, Category.comp_id]

variable (X : CosimplicialObject C)

/-- The equalizer of the first two cofaces, with its full canonical cone. -/
def equalizerCone [HasEqualizer (d₀ X) (d₁ X)] : Cone X :=
  coneOf (equalizer.ι (d₀ X) (d₁ X)) (equalizer.condition (d₀ X) (d₁ X))

private theorem cone_equalizes (s : Cone X) :
    s.π.app ⦋0⦌ ≫ d₀ X = s.π.app ⦋0⦌ ≫ d₁ X :=
  (s.w (SimplexCategory.δ (n := 0) 0)).trans (s.w (SimplexCategory.δ (n := 0) 1)).symm

/-- Universal property of the cone, for arbitrary diagrams in an ordinary category. -/
def equalizerIsLimit [HasEqualizer (d₀ X) (d₁ X)] : IsLimit (equalizerCone X) where
  lift s := equalizer.lift (s.π.app ⦋0⦌) (cone_equalizes X s)
  fac s n := by
    change equalizer.lift (s.π.app ⦋0⦌) _ ≫
      equalizer.ι (d₀ X) (d₁ X) ≫ X.map (vertex n 0) = s.π.app n
    rw [← Category.assoc, equalizer.lift_ι]
    exact s.w (vertex n 0)
  uniq s m hm := by
    apply (cancel_mono (equalizer.ι (d₀ X) (d₁ X))).mp
    rw [equalizer.lift_ι]
    simpa only [equalizerCone, coneOf_app_zero] using hm ⦋0⦌

theorem hasLimit_of_hasEqualizer [HasEqualizer (d₀ X) (d₁ X)] : HasLimit X :=
  HasLimit.mk ⟨equalizerCone X, equalizerIsLimit X⟩

/-- The actual Mathlib limit identifies with the actual coface equalizer. -/
def limitIsoEqualizer [HasLimit X] [HasEqualizer (d₀ X) (d₁ X)] :
    limit X ≅ equalizer (d₀ X) (d₁ X) :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit X) (equalizerIsLimit X)

end
end GLCCosimplicialLimit
