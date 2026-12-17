import GLCAffineCartierRecoveryTest

/-!
# Compatible p-flat operators on chart-affine sheaves

The carrier is a module sheaf on the glued line. Both operators live on
its actual chart pullbacks. Admissibility is a proposition, so neither
chart presentations nor algebraic lifts of sheaf maps are stored.
-/

open CategoryTheory AlgebraicGeometry GLCSchemeModulePullback
open GLC1.ProjectiveLine.TwoChart (model Side chartMap)
namespace GLCAffineCartier.ChartAffine
open Regular Recovery
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

variable (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p]

structure FlatSheaf where
  carrier : (model k).Modules
  zero : FlatChart k p ((pull (chartMap k Side.zero)).obj carrier)
  infinity : FlatChart k p ((pull (chartMap k Side.infinity)).obj carrier)
  compatible : Admissible zero infinity

variable {k p}
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity

def Preserves (A B : FlatSheaf k p) (f : A.carrier ⟶ B.carrier) : Prop :=
  Horizontal A.zero.D B.zero.D ((pull j₀).map f) ∧
  Horizontal A.infinity.D B.infinity.D ((pull j₁).map f)

theorem preserves_id (A : FlatSheaf k p) : Preserves A A (𝟙 _) := by
  unfold Preserves
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem preserves_comp {A B C : FlatSheaf k p}
    {f : A.carrier ⟶ B.carrier} {g : B.carrier ⟶ C.carrier}
    (hf : Preserves A B f) (hg : Preserves B C g) : Preserves A C (f ≫ g) := by
  unfold Preserves
  rw [Functor.map_comp, Functor.map_comp]
  exact ⟨horizontal_comp hf.1 hg.1, horizontal_comp hf.2 hg.2⟩

instance flatCategory : Category (FlatSheaf k p) where
  Hom A B := {f : A.carrier ⟶ B.carrier // Preserves A B f}
  id A := ⟨𝟙 _, preserves_id A⟩
  comp f g := ⟨f.val ≫ g.val, preserves_comp f.property g.property⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

def forgetFlat (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p] :
    FlatSheaf k p ⥤ (model k).Modules where
  obj A := A.carrier
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

def forgetToCharts (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p] :
    FlatSheaf k p ⥤ (OnCharts k).FullSubcategory :=
  (OnCharts k).lift (forgetFlat k p) (fun A => admissible_onCharts _ _ A.compatible)

def flatIso {A B : FlatSheaf k p} (e : A.carrier ≅ B.carrier) (h : Preserves A B e.hom) :
    A ≅ B where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, horizontal_inv ((pull j₀).mapIso e) h.1,
    horizontal_inv ((pull j₁).mapIso e) h.2⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

end
end GLCAffineCartier.ChartAffine
