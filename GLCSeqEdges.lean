import GLCOrdTest
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Coherent
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly SimplicialCategory CoherentNerve.Corner
open Ordinal (interval adjacent_index)
variable {k : Type u} [Field k] (D : naturals ⟶ ambient k) {a b : ℕ}

/-- Choose the actual vertex of the diagram at each natural number. -/
abbrev node (a : ℕ) : naturals.{u} _⦋0⦌ :=
  naturals.δ 1 (interval (Nat.le_add_right a 1))

def obj (a : ℕ) : Ch k := (D.app _ (node a)).obj (pt (first 0))

theorem vertex_eq (a : ℕ) : D.app _ (node a) = Right.point (obj D a) :=
  simplicialNerveVertices.injective rfl

abbrev image (h : a ≤ b) := D.app _ (interval h)

theorem source (h : a ≤ b) : (image D h).obj (edgePoint 0) = obj D a := by
  have e : (ambient k).δ 1 (image D h) = D.app _ (node a) :=
    (congrFun (D.naturality (SimplexCategory.δ (1 : Fin 2)).op) (interval h)).symm.trans
      (congrArg (D.app _) (Ordinal.left_vertex h))
  exact congrArg (fun z => z.obj (pt (first 0))) e

theorem targetObj (h : a ≤ b) : (image D h).obj (edgePoint 1) = obj D b := by
  have e : (ambient k).δ 0 (image D h) = D.app _ (node b) :=
    (congrFun (D.naturality (SimplexCategory.δ (0 : Fin 2)).op) (interval h)).symm.trans
      (congrArg (D.app _) (Ordinal.right_vertex h))
  exact congrArg (fun z => z.obj (pt (first 0))) e

/-- Use the given edge for each comparable pair. No composition
identity on these chain maps is required. -/
def arrowAt (h : a ≤ b) : obj D a ⟶ obj D b :=
  eqToHom (source D h).symm ≫ CoherentNerve.arrow (image D h) ≫ eqToHom (targetObj D h)

theorem edge_cast {X Y X' Y' : Ch k} (l : X' = X) (r : Y' = Y) (g : X' ⟶ Y') :
    edge (eqToHom l.symm ≫ g ≫ eqToHom r) = edge g := by
  subst X Y
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]

theorem image_eq (h : a ≤ b) : image D h = edge (arrowAt D h) := by
  exact ((edge_cast (source D h) (targetObj D h) (CoherentNerve.arrow (image D h))).trans
    (edge_arrow _)).symm

def stepMap (a : ℕ) : obj D a ⟶ obj D (a+1) := arrowAt D (Nat.le_add_right a 1)

theorem spine_eq : inclusion ≫ D = sequence (stepMap D) := by
  apply spine_ext
  intro j
  rw [sequence_gen,NatTrans.comp_app,types_comp_apply,← adjacent_index]
  exact image_eq D _

theorem same_spine : inclusion ≫ D = inclusion ≫ extended (stepMap D) :=
  (spine_eq D).trans (restriction _).symm

end GLCFoundations.FieldStages.Weights.Telescope.Coherent
