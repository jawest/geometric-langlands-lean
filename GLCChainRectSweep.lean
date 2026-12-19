import GLCChainRectGrid
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChainRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open FieldStages.Weights.Telescope.Ordinal
open FieldStages.Weights.Telescope (naturals)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {A B U : Finset ℕ} {p j q w : ℕ}

variable {m : ℕ}

abbrev Box (n : ℕ) := (Δ[n+1] ⊗ Δ[1] : SSet.{u})

def slide (m i : ℕ) (a : Fin 2) := if a = 0 then label (m+1) i else label m i

theorem slide_mono (m : ℕ) {i j : ℕ} {a b : Fin 2} (h : i ≤ j) (l : a ≤ b) :
    slide m i a ≤ slide m j b := by
  unfold slide label
  split_ifs <;> omega

def sweep (m : ℕ) (x : (Box.{u} n).obj t) : Word.{0} t :=
  let f := fun i => slide m (x.1.down.toOrderHom i).val (x.2.down.toOrderHom i)
  have h : Monotone f := fun _ _ h => slide_mono m
    (x.1.down.toOrderHom.monotone h) (x.2.down.toOrderHom.monotone h)
  ULift.up { obj := f
             map := fun v => homOfLE (h (leOfHom v))
             map_id := fun _ => Subsingleton.elim _ _
             map_comp := fun _ _ => Subsingleton.elim _ _ }

abbrev panel (n m : ℕ) := insert (2*m+1) (row n m).support

theorem sweep_sub (m : ℕ) (x : (Box.{u} n).obj t) :
    nodes (sweep m x) ⊆ panel n m := by
  intro a h
  obtain ⟨i,rfl⟩ := (mem_nodes _ _).mp h
  change slide m _ _ ∈ _
  unfold slide
  split
  · exact row_sub (in_row.mpr ⟨x.1.down.toOrderHom i,rfl⟩)
  exact Finset.mem_insert_of_mem (in_row.mpr ⟨x.1.down.toOrderHom i,rfl⟩)

def prism (L : Family S) (h : L.dom (panel n m)) : Box n ⟶ S where
  app _ x := L.val (sweep m x) (L.down h (sweep_sub m x))
  naturality t s f := by
    funext x
    have e : sweep m ((Box n).map f x) = naturals.map f (sweep m x) :=
      ULift.ext _ _ (ComposableArrows.ext (fun _ => rfl) (fun _ _ => Subsingleton.elim _ _))
    exact (L.val_eq _ _ e).trans (L.nat f _ _)

def atTime (n : ℕ) (a : Fin 2) : Δ[n+1] ⟶ Box.{u} n where
  app t x := (x,SSet.stdSimplex.const 1 a t)
  naturality _ _ _ := rfl

def column (i : Fin (n+2)) : Δ[1] ⟶ Box.{u} n where
  app t x := (SSet.stdSimplex.const (n+1) i t,x)
  naturality _ _ _ := rfl

theorem ends (L : Family S) (h : L.dom (panel n m)) :
    atTime n 0 ≫ prism L h = SSet.yonedaEquiv.symm
      (L.val (row n (m+1)).y (L.down h row_sub)) ∧
    atTime n 1 ≫ prism L h = SSet.yonedaEquiv.symm
      (L.val (row n m).y (L.down h (Finset.subset_insert _ _))) := by
  constructor <;> apply SSet.yonedaEquiv.injective <;> rw [Equiv.apply_symm_apply]
  · exact L.val_eq _ _ (show sweep m ((atTime n 0).app _
      (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋n+1⦌))) = _ from
      ULift.ext _ _ (ComposableArrows.ext (fun _ => rfl) (fun _ _ => Subsingleton.elim _ _)))
  exact L.val_eq _ _ (show sweep m ((atTime n 1).app _
      (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋n+1⦌))) = _ from
      ULift.ext _ _ (ComposableArrows.ext (fun _ => rfl) (fun _ _ => Subsingleton.elim _ _)))

end GLCFoundations.ChainRect
