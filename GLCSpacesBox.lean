import GLCSpacesCylinder
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces
open CoherentNerve.Span (turn reverse turn_turn turn_comp clock)
open CoherentNerve.Right (arr)
open Cylinder (revTime revTime_map revTime_clock)
open EndpointPath (I)
open scoped Classical
variable {X Y Z : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}

variable (A : X.Subcomplex) (k : Fin (n+2))

/-- The domain of the pushout product of a subcomplex with a horn. -/
def box : (X ⊗ Δ[n+1] : SSet).Subcomplex where
  obj t z := z.1 ∈ A.obj t ∨ z.2 ∈ Λ[n+1,k].obj t
  map φ _ h := h.imp (fun a => A.map φ a) (fun b => Λ[n+1,k].map φ b)

theorem apex_mem (t : SimplexCategoryᵒᵖ) :
    SSet.stdSimplex.const.{u} _ k t ∈ Λ[n+1,k].obj t := by
  intro h
  rw [Set.eq_univ_iff_forall] at h
  have e (i) : k = i := (h i).elim (fun ⟨_,r⟩ => r) Eq.symm
  exact zero_ne_one ((e 0).symm.trans (e 1))

/-- Both homotopies start at the pointwise minimum with the missing vertex.
One goes to the vertex, the other to the original simplex. -/
def swing (toVertex : Bool) (x : (Δ[n+1] : SSet.{u}).obj t) (a : I.{u}.obj t) :
    (Δ[n+1] : SSet.{u}).obj t :=
  ULift.up (SimplexCategory.Hom.mk {
    toFun j := if a.down.toOrderHom j = 0 then min k (x.down.toOrderHom j)
      else if toVertex then k else x.down.toOrderHom j
    monotone' := by
      intro i j hij
      have hx := x.down.toOrderHom.monotone hij
      have ha := a.down.toOrderHom.monotone hij
      dsimp only
      split
      · split
        · exact min_le_min le_rfl hx
        split
        · exact min_le_left _ _
        exact (min_le_right _ _).trans hx
      next h =>
        rw [if_neg (fun e => h (le_antisymm (ha.trans_eq e) (Fin.zero_le _)))]
        split <;> first | exact hx | exact le_rfl })

theorem swing_mem (b : Bool) (x : (Δ[n+1] : SSet.{u}).obj t) (a : I.{u}.obj t)
    (h : x ∈ Λ[n+1,k].obj t) : swing k b x a ∈ Λ[n+1,k].obj t := by
  intro g
  apply h
  rw [Set.eq_univ_iff_forall] at g ⊢
  intro j
  rcases g j with ⟨l,rfl⟩|e
  · have e : (swing k b x a).down.toOrderHom l = k ∨
        (swing k b x a).down.toOrderHom l = x.down.toOrderHom l := by
      change (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
      split
      · exact min_choice _ _
      split <;> simp
    exact e.symm.imp (fun he => ⟨l,he.symm⟩) id
  exact .inr e

def tilt (b : Bool) : (box A k : SSet) ⊗ I ⟶ (box A k : SSet) where
  app _ z := ⟨(z.1.val.1,swing k b z.1.val.2 z.2),
    z.1.property.imp id (swing_mem k b _ _)⟩
  naturality _ _ _ := by funext x; exact Subtype.ext rfl

def apex : X ⊗ Δ[n+1] ⟶ (box A k : SSet) where
  app t z := ⟨(z.1,SSet.stdSimplex.const _ k t),Or.inr (apex_mem k t)⟩
  naturality _ _ _ := by funext x; exact Subtype.ext rfl

/-- Horn pushout-product extension in every dimension, for arbitrary A. -/
theorem extend_box [SSet.KanComplex Y] (f : (box A k : SSet) ⟶ Y) :
    ∃ g : X ⊗ Δ[n+1] ⟶ Y, (box A k).ι ≫ g = f := by
  obtain ⟨H,_,h⟩ := backward (box A k) (apex A k ≫ f) (tilt A k true ≫ f)
    (fun _ _ => rfl)
  obtain ⟨G,_,g⟩ := forward (box A k) (PathExtension.endpoint _ 0 ≫ H) (tilt A k false ≫ f)
    (fun t x => (h t x (clock t 0)).symm)
  refine ⟨PathExtension.endpoint _ 1 ≫ G,NatTrans.ext (funext fun t => funext fun x =>
    (g t x (clock t 1)).trans ?_)⟩
  apply congrArg (f.app t)
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change swing k false x.val.2 (clock t 1) = x.val.2
  apply SSet.stdSimplex.objEquiv.injective
  ext j : 3
  rfl

end GLCFoundations.Spaces
