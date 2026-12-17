import GLCProjectiveCartierTotalContraction

/-! On a nonzero function mode, the signed overlap homotopy inverts the vertical map with a minus sign. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
namespace GLC1.ProjectiveLine.Cartier.Pushed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000
open TwoChart
variable (k : Type u) [Field k]
local notation "Z" => model k

open FormSum
attribute [local instance] FormSum.exists_biproduct PowerSum.exists_biproduct
variable (p : ℕ) [NeZero p] [CharP k p]
local notation "T" => contraction k p
local notation "D" => Global.pushD k p

def column (i : Fin p) : PowerSum.line k p i ⟶ Global.term k p 1 :=
  biproduct.ι (PowerSum.line k p) i ≫ (source k p).inv

omit [CharP k p] in
theorem column_injective (i : Fin p) : Function.Injective (edge (column k p i)) := by
  have h : column k p i ≫ (source k p).hom ≫ biproduct.π (PowerSum.line k p) i = 𝟙 _ := by
    rw [column, Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self]
  exact Function.LeftInverse.injective
    (show Function.LeftInverse (edge ((source k p).hom ≫ biproduct.π (PowerSum.line k p) i))
      (edge (column k p i)) from fun x => congrArg (fun l => edge l x) h)

theorem column_inverse (i : Fin p) (hi : i.val ≠ 0) :
    column k p i ≫ D ≫ (T).h = column k p i := by
  change _ ≫ D ≫ (splitting k p).hom ≫ biproduct.map (back k p) ≫ (source k p).inv = _
  rw [column, Category.assoc, ← Category.assoc D, ← Category.assoc (source k p).inv,
    differential_matrix, biproduct.ι_map_assoc, biproduct.ι_map_assoc, ← Category.assoc,
    entry_back k p i hi, Category.id_comp]

theorem signed_inverse (i : Fin p) (hi : i.val ≠ 0) (x : C₁ k (PowerSum.line k p i)) :
    (T).h₂ (edge D (edge (column k p i) x)) = (-edge (column k p i) x, 0) := by
  change (-edge (T).h (edge D (edge (column k p i) x)), 0) = _
  exact congrArg (fun l => (-edge l x, (0 : C₀ k (Global.term k p X)))) (column_inverse k p i hi)

end
end GLC1.ProjectiveLine.Cartier.Pushed
