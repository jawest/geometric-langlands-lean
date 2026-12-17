import GLCBKDecomposition

/-! # The augmentation and evaluation at singleton flags -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Opposite Simplicial MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.BK
open scoped Classical
open SimplicialModule Outgoing MappingFiber PathExtension
variable {k : Type u} [Field k] (T X : CochainComplex (ModuleCat.{u} k) ℤ)
variable {m n t : SimplexCategoryᵒᵖ}

abbrev total := holim (spaces T X)
abbrev forward : whole T X ⟶ total T X := augment (strictCone T X)
abbrev flag (j : vectors X) := flags ({j} : Finset (vectors X))

abbrev get (x : (total T X).obj n) (j : vectors X) :
    flag X j ⊗ param n ⟶ coord T X j := read T X (P := domain (Idx X) n) x j

theorem get_map (θ : n ⟶ m) (x : (total T X).obj n) (j : vectors X) :
    get T X ((total T X).map θ x) j =
      (flag X j ◁ SSet.stdSimplex.map θ.unop) ≫ get T X x j :=
  read_pre T X (resize _ θ) x j

theorem get_forward (x : (whole T X).obj n) (j : vectors X) :
    get T X ((forward T X).app n x) j =
      snd _ _ ≫ SSet.yonedaEquiv.symm x ≫ proj T X j := by
  change (_ ≫ _ ≫ (strictCone T X).π.app (atom X j)) ≫ part T X _ (member X j) = _
  rw [assoc,assoc,part_inc]
  rfl

theorem proj_ext {x y : (whole T X).obj n}
    (h : ∀ j, (proj T X j).app n x = (proj T X j).app n y) : x = y := by
  have e := cell_glue T X n.unop.len (fun j => (proj T X j).app n y)
  exact e.unique (y₁ := x) (y₂ := y) h (fun _ => rfl)

def assemble (z : ∀ j, (coord T X j).obj n) : (whole T X).obj n :=
  (cell_glue T X n.unop.len z).choose

theorem assemble_proj (z : ∀ j, (coord T X j).obj n) (j : vectors X) :
    (proj T X j).app n (assemble T X z) = z j :=
  (cell_glue T X n.unop.len z).choose_spec.1 j

abbrev value (x : (total T X).obj n) (j : vectors X) : (coord T X j).obj n :=
  (get T X x j).app n (tip {j} n,ULift.up (𝟙 n.unop))

theorem value_map (θ : n ⟶ m) (x : (total T X).obj n) (j : vectors X) :
    value T X ((total T X).map θ x) j = (coord T X j).map θ (value T X x j) := by
  unfold value
  rw [get_map,← FunctorToTypes.naturality]
  change (get T X x j).app m (tip {j} m,ULift.up (𝟙 _ ≫ θ.unop)) =
    (get T X x j).app m (tip {j} m,ULift.up (θ.unop ≫ 𝟙 _))
  rw [id_comp,comp_id]

def back : total T X ⟶ whole T X where
  app _ x := assemble T X (value T X x)
  naturality := by
    intro n m θ
    funext x
    apply proj_ext T X
    intro j
    change (proj T X j).app m (assemble T X _) =
      (proj T X j).app m ((whole T X).map θ (assemble T X _))
    rw [assemble_proj,FunctorToTypes.naturality,assemble_proj,value_map]

theorem back_proj (x : (total T X).obj n) (j : vectors X) :
    (proj T X j).app n ((back T X).app n x) = value T X x j :=
  assemble_proj T X _ j

theorem forward_back : forward T X ≫ back T X = 𝟙 _ := by
  apply NatTrans.ext
  funext n x
  apply proj_ext T X
  intro j
  change (proj T X j).app n ((back T X).app n ((forward T X).app n x)) = _
  rw [back_proj,value,get_forward]
  change (proj T X j).app n ((whole T X).map (𝟙 n.unop).op x) = (proj T X j).app n x
  rw [op_id,CategoryTheory.Functor.map_id]
  rfl

end GLCFoundations.FieldStages.BK
