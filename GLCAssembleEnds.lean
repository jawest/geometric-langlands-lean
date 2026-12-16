import GLCAssembleAdjoin

/-! # Empty and exhaustive stages of a cell filtration -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

open scoped Classical
open Cylinder (Cell)
open Cylinder.Part (enlarge)
variable {K : SSet.{u}} {A : K.Subcomplex} {t : SimplexCategoryᵒᵖ}

open Span.Under (RightInitial)
variable (d : K ⟶ S)

theorem colimit_of_iso [SSet.Quasicategory S] (p : under d ≅ X)
    {x : X _⦋0⦌} (hx : RightInitial x) : HasColimit d := by
  refine ⟨p.inv.app _ x,under_quasi d,fun y => ?_⟩
  have e : p.hom.app _ (p.inv.app _ x) = x := congrFun (NatTrans.congr_app p.inv_hom_id _) x
  exact Reflection.contracts_of_iso (Reflection.mapsIso p e rfl) (hx.2 _)

def emptyIso : under ((⊥ : K.Subcomplex).ι ≫ d) ≅ S where
  hom := target _
  inv := {
    app := fun t x => {
      tip := x
      cells := {
        app := fun _ z => False.elim z.property
        naturality := fun _ _ _ => funext (fun z => False.elim z.property) }
      base := by apply NatTrans.ext; funext _ z; exact False.elim z.property
      tail := by apply NatTrans.ext; funext _ z; exact False.elim z.property }
    naturality := by
      intro t s φ
      funext _
      apply ConeData.ext
      · rfl
      apply NatTrans.ext; funext _ z; exact False.elim z.property }
  hom_inv_id := by
    apply NatTrans.ext; funext t x
    apply ConeData.ext
    · rfl
    apply NatTrans.ext; funext _ z; exact False.elim z.property
  inv_hom_id := rfl

def backToStage (h : ∀ t x, x ∈ A.obj t) : K ⟶ (A : SSet) where
  app t x := ⟨x,h t x⟩
  naturality _ _ _ := rfl

def fullIso (h : ∀ t x, x ∈ A.obj t) : under d ≅ under (A.ι ≫ d) where
  hom := restrict A.ι rfl
  inv := restrict (backToStage h) rfl
  hom_inv_id := by
    apply NatTrans.ext; funext t x
    apply ConeData.ext
    · rfl
    apply NatTrans.ext; funext _ z; rfl
  inv_hom_id := by
    apply NatTrans.ext; funext t x
    apply ConeData.ext
    · rfl
    apply NatTrans.ext; funext _ z; rfl

def Through (A : K.Subcomplex) (n : ℕ) := ∀ {m : ℕ}, m < n → ∀ x : K _⦋m⦌, x ∈ A.obj _

theorem complete [SSet.Quasicategory S] (small : Through A n)
    (bound : ∀ m, ∀ _ : K.nonDegenerate m, m < n)
    (h : HasColimit (A.ι ≫ d)) : HasColimit d := by
  have all (t) (x : K.obj t) : x ∈ A.obj t := by
    obtain ⟨m,f,_,y,e⟩ := K.exists_nonDegenerate (n := t.unop.len) x
    exact e.symm ▸ A.map f.op (small (bound m y) y.val)
  obtain ⟨_,v⟩ := h
  exact colimit_of_iso d (fullIso d all) v

end GLCFoundations.CoherentNerve.Cocones.Assembly
