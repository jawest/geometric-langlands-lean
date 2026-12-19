import GLCRungsExhaust
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.Rungs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FilteredField
open FieldStages.Weights.Telescope (naturals inclusion generator spine_ext assemble_gen)
variable {K S : SSet.{u+1}} {n m l : ℕ}

open FieldStages.Weights.Telescope (spine assemble)
open FieldStages.Weights.Telescope.Ordinal (extend inner_of_horn Inner)

/-- Any vertex labelling on a subcomplex extends over an already
specified simplex family in the base. -/
theorem lift (A : S.Subcomplex) (p : (A : SSet) ⟶ colored K) (q : S ⟶ K)
    (e : p ≫ forget K = A.ι ≫ q) : ∃ z : S ⟶ colored K, p = A.ι ≫ z := by
  let w (x : S _⦋0⦌) : ℕ :=
    if h : x ∈ A.obj _ then (p.app _ ⟨x,h⟩).2 0 else 0
  let z : S ⟶ colored K := {
    app t x := (q.app _ x,fun i => w (S.map (SimplexCategory.const ⦋0⦌ _ i).op x))
    naturality := by
      intro t s θ
      funext x
      refine Prod.ext (congrFun (q.naturality θ) x) ?_
      funext i
      change w (S.map (SimplexCategory.const ⦋0⦌ _ i).op (S.map θ x)) =
        w (S.map (SimplexCategory.const ⦋0⦌ _ (θ.unop.toOrderHom i)).op x)
      rw [← FunctorToTypes.map_comp_apply];rfl }
  refine ⟨z,?_⟩
  apply NatTrans.ext
  funext t x
  refine Prod.ext (congrFun (NatTrans.congr_app e _) x) ?_
  funext i
  let f := (SimplexCategory.const ⦋0⦌ t.unop i).op
  change (p.app t x).2 i = w (S.map f x.val)
  rw [show w (S.map f x.val) = (p.app _ ((A : SSet).map f x)).2 0 from
    dif_pos (show S.map f x.val ∈ A.obj _ from A.map f x.property)]
  exact congrArg (fun a => a.2 0) (congrFun (p.naturality f) x).symm

theorem colored_quasi [SSet.Quasicategory K] : SSet.Quasicategory (colored K) where
  hornFilling' n i a l r := by
    obtain ⟨b,h⟩ := SSet.Quasicategory.hornFilling l r (a ≫ forget K)
    exact lift _ a b h

theorem extend_spine [SSet.Quasicategory K] (e : spine ⟶ K) :
    ∃ a : naturals ⟶ K, inclusion ≫ a = e := by
  let p := ChosenFiniteProducts.toUnit K
  have h : Inner p := by
    apply inner_of_horn
    intro n i l r
    constructor
    intro f g sq
    obtain ⟨b,h⟩ := SSet.Quasicategory.hornFilling l r f
    exact ⟨⟨b,h.symm,NatTrans.ext (funext fun _ => funext fun _ => Subsingleton.elim (α:=PUnit) _ _)⟩⟩
  obtain ⟨a,u,_⟩ := extend (b:=ChosenFiniteProducts.toUnit _) h e rfl
  exact ⟨a,u⟩

variable {T : Tower K} (c : ∀ i, EndCap (𝟙 (T.dom i : SSet)))

theorem head (i) :
    K.δ 1 (Stairs.key c i) = (T.dom i).ι.app _ (c i).top := by
  rw [show K.δ (1 : Fin 2) = K.map (Right.initial 0).op from by
    rw [show Right.initial 0 = SimplexCategory.δ (1 : Fin 2) from by ext j : 3;fin_cases j;rfl];rfl]
  exact congrArg Subtype.val ((c (i+1)).head ((T.inc i).app _ (c i).top))

theorem tail (i) :
    K.δ 0 (Stairs.key c i) = (T.dom (i+1)).ι.app _ (c (i+1)).top := by
  rw [show K.δ (0 : Fin 2) = K.map (Right.tip 0).op from by
    rw [show Right.tip 0 = SimplexCategory.δ (0 : Fin 2) from by ext j : 3;fin_cases j;rfl];rfl]
  exact congrArg Subtype.val ((c (i+1)).tail ((T.inc i).app _ (c i).top))

theorem thread [SSet.Quasicategory K] :
    ∃ a : naturals ⟶ K, ∀ i, a.app _ (inclusion.app _ (generator i)) = Stairs.key c i := by
  let h := fun i => (tail c i).trans (head c (i+1)).symm
  obtain ⟨a,l⟩ := extend_spine (assemble (Stairs.key c) h)
  exact ⟨a,fun i => (congrFun (NatTrans.congr_app l _) (generator i)).trans
    (assemble_gen (Stairs.key c) h i)⟩

end GLCFoundations.Rungs
