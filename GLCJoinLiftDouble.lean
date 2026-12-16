import GLCJoinLiftFirst

/-! # Colimits for a simplex doubled along the whole boundary

Restriction is injective when all maps out of the first object are forced.
In this case the fold induces an isomorphism on the entire cocone spaces.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Cocones.Lifting
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}


open SimplicialCategory Corner

theorem skip_zero :
    both (SimplexCategory.δ (0 : Fin (p+2))) (𝟙 ⦋n⦌) =
      SimplexCategory.δ (0 : Fin (n+p+1+2)) := by
  ext i : 3
  change val (both (SimplexCategory.δ (0 : Fin (p+2))) (𝟙 ⦋n⦌)) i =
    (0 : Fin (n+p+1+2)).succAbove i
  rw [Fin.succAbove_zero]
  rcases blocks (p := p) (n := n) i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [both_front,show val (SimplexCategory.δ (0 : Fin (p+2))) j = j.succ from
      congrFun Fin.succAbove_zero j]
    rfl
  rw [both_back]
  apply Fin.ext
  change p+1+1+j.val = p+1+j.val+1
  omega

def Rigid (d : Δ[p] ⟶ S) : Prop :=
  ∀ t, Function.Injective ((rim d).app t)

theorem rigid_of_first {C : Type v} [Category.{u} C] [SimplicialCategory C]
    (d : Δ[p+1] ⟶ SimplicialNerve C)
    (h : ∀ (Y : C) (t : SimplexCategoryᵒᵖ),
      Subsingleton ((sHom ((SSet.yonedaEquiv d).obj (pt (first _))) Y).obj t)) :
    Rigid d := by
  intro t x y e
  let n := t.unop.len
  have start (z : ConeData d n) :
      (read z).obj (pt (first _)) = (SSet.yonedaEquiv d).obj (pt (first _)) :=
    congrArg (fun a : (SimplicialNerve C) _⦋p+1⦌ => a.obj (pt (first _))) (read_base z)
  apply read_inj (d := d) (n := n)
  apply first_ext (n := n+p+1) ((start x).trans (start y).symm)
  · rw [start y]; exact h
  change (SimplicialNerve C).map (SimplexCategory.δ (0 : Fin (n+p+1+2))).op (read (d := d) (n := n) x) =
    (SimplicialNerve C).map (SimplexCategory.δ (0 : Fin (n+p+1+2))).op (read (d := d) (n := n) y)
  rw [← skip_zero (p := p) (n := n),read_face,read_face]
  exact congrFun (NatTrans.congr_app (congrArg ConeData.cells e) _) (SimplicialModule.Boundary.face 0)

abbrev bd (p : ℕ) := (SSet.boundary.{u} p).ι
abbrev doubled (p : ℕ) := Limits.pushout (bd.{u} p) (bd p)

def fold (p : ℕ) : doubled.{u} p ⟶ Δ[p] :=
  Limits.pushout.desc (𝟙 _) (𝟙 _) rfl

variable (d : Δ[p] ⟶ S)

def duplicate : doubled p ⟶ S := Limits.pushout.desc d d rfl

theorem left_eq : Limits.pushout.inl (bd p) (bd p) ≫ duplicate d = d :=
  Limits.pushout.inl_desc _ _ _

theorem right_eq : Limits.pushout.inr (bd p) (bd p) ≫ duplicate d = d :=
  Limits.pushout.inr_desc _ _ _

theorem fold_eq : fold p ≫ d = duplicate d := by
  apply (IsPushout.of_hasPushout (bd p) (bd p)).hom_ext
  · rw [left_eq,fold,Limits.pushout.inl_desc_assoc,Category.id_comp]
  rw [right_eq,fold,Limits.pushout.inr_desc_assoc,Category.id_comp]

abbrev proj := restrict _ (left_eq d)
abbrev sectionMap := restrict _ (fold_eq d)

theorem section_proj : sectionMap d ≫ proj d = 𝟙 _ := by
  apply NatTrans.ext
  funext t x
  apply ConeData.ext
  · rfl
  change Limits.pushout.inl (bd p) (bd p) ≫ fold p ≫ x.cells = x.cells
  rw [fold,Limits.pushout.inl_desc_assoc,Category.id_comp]

theorem agree (h : Rigid d) (t : SimplexCategoryᵒᵖ) (x : (under (duplicate d)).obj t) :
    (proj d).app t x = (restrict _ (right_eq d)).app t x := by
  apply h t
  apply ConeData.ext
  · rfl
  change bd p ≫ Limits.pushout.inl (bd p) (bd p) ≫ x.cells =
    bd p ≫ Limits.pushout.inr (bd p) (bd p) ≫ x.cells
  rw [← Category.assoc,← Category.assoc,Limits.pushout.condition]

def doubleIso (h : Rigid d) : under (duplicate d) ≅ under d where
  hom := proj d
  inv := sectionMap d
  inv_hom_id := section_proj d
  hom_inv_id := by
    apply NatTrans.ext
    funext t x
    apply ConeData.ext
    · rfl
    change fold p ≫ ((proj d).app t x).cells = x.cells
    apply (IsPushout.of_hasPushout (bd p) (bd p)).hom_ext
    · rw [fold,Limits.pushout.inl_desc_assoc,Category.id_comp]; rfl
    rw [fold,Limits.pushout.inr_desc_assoc,Category.id_comp,agree d h t x]; rfl

def glued : (under (duplicate d)) _⦋0⦌ := (sectionMap d).app _ (lastCone d)

theorem double_colimit [SSet.Quasicategory S] (h : Rigid d) :
    IsColimitVertex (duplicate d) (glued d) := by
  refine ⟨?_,fun y => ?_⟩
  · letI : SSet.Quasicategory (under (Limits.pushout.inl (bd p) (bd p) ≫ duplicate d)) :=
      simplex_quasi _
    exact attachment_quasi (IsPushout.of_hasPushout (bd p) (bd p)) _
  have e : (proj d).app _ (glued d) = lastCone d :=
    congrFun (NatTrans.congr_app (section_proj d) _) (lastCone d)
  exact Reflection.contracts_of_iso (Reflection.mapsIso (doubleIso d h) e rfl)
    (out_contractible d _)

end GLCFoundations.CoherentNerve.Cocones.Lifting
