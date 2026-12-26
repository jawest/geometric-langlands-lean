import GLCTerminalFace

/-! The three terminal triangles, their pairwise edges and the common last point. -/
open CategoryTheory CategoryTheory.Category Simplicial
set_option warningAsError true
namespace GLCFoundations.FilteredField.CoherentThree.Slice.Moving.Marked
open SimplexCategory (δ)
def f013 : Marked 3 := ⟨2,δ 2,inferInstance,rfl⟩
def f023 : Marked 3 := ⟨2,δ 1,inferInstance,rfl⟩
def f123 : Marked 3 := ⟨2,δ 0,inferInstance,rfl⟩
def e03 : Marked 3 := ⟨1,δ 1 ≫ δ 2,inferInstance,rfl⟩
def e13 : Marked 3 := ⟨1,δ 0 ≫ δ 2,inferInstance,rfl⟩
def e23 : Marked 3 := ⟨1,δ 0 ≫ δ 1,inferInstance,rfl⟩

def a03 : f013 ⟶ e03 := ⟨δ 1,rfl⟩
def b03 : f023 ⟶ e03 := ⟨δ 1,SimplexCategory.δ_comp_δ_self (i:=(1 : Fin 3))⟩
def a13 : f013 ⟶ e13 := ⟨δ 0,rfl⟩
def c13 : f123 ⟶ e13 := ⟨δ 1,(SimplexCategory.δ_comp_δ (i:=(0 : Fin 3))
  (j:=(1 : Fin 3)) (by decide)).symm⟩
def b23 : f023 ⟶ e23 := ⟨δ 0,rfl⟩
def c23 : f123 ⟶ e23 := ⟨δ 0,SimplexCategory.δ_comp_δ_self (i:=(0 : Fin 3))⟩

end GLCFoundations.FilteredField.CoherentThree.Slice.Moving.Marked
