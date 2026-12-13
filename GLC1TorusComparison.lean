import GLC1TorusAssociated

/-!
# Comparing coadjoint sections on framed covers

For a split torus, the coadjoint matching families of a framed cover of X
form a module over O(X). Gluing identifies this module canonically with
the global coordinate sections. We compute the comparison on every
triangle of charts over X, allowing unrelated choices of torsor frames.
-/

set_option warningAsError true

open CategoryTheory Opposite

namespace GLC1.Torus

noncomputable section

universe u v w z

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{u}} {ι : Type u}

local notation "Γ" Y => O.val.obj (op Y)

/-- A specified covering family with one torus frame on each chart. -/
structure FramedCover (T : TorusAction O ι) (X : C) where
  I : Type v
  U : I → C
  f : ∀ i, U i ⟶ X
  covers : Sieve.ofArrows U f ∈ J X
  frame : ∀ i, T.P.val.obj (op (U i))

namespace FramedCover

variable {T : TorusAction O ι} {X : C} (D : FramedCover.{u,v} T X)

/-- Global scalars act on each covector through the chart's restriction map. -/
def chart (i : D.I) : ModuleCat.{u} (Γ X) :=
  (ModuleCat.restrictScalars (O.val.map (D.f i).op).hom).obj
    (ModuleCat.of (Γ (D.U i)) ((ι → Γ (D.U i)) →ₗ[Γ (D.U i)] Γ (D.U i)))

variable [Fintype ι] [DecidableEq ι]

/-- Restriction to local linear covectors is O(X)-linear. -/
def toCharts : (coordinateSheaf O ι).val.obj (op X) →ₗ[Γ X] (∀ i, D.chart i) where
  toFun s i := coadjointFrame O ι (D.U i) ((coordinateSheaf O ι).val.map (D.f i).op s)
  map_add' s t := by
    funext i
    dsimp
    rw [map_add, map_add]
  map_smul' r s := by
    funext i
    let e := coadjointFrame O ι (D.U i)
    exact (congrArg e ((coordinateSheaf O ι).val.map_smul (D.f i).op r s)).trans
      (map_smul e (O.val.map (D.f i).op r) _)

theorem toCharts_injective : Function.Injective D.toCharts := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro s hs
  apply (restrictions_zero_iff (coordinateSheaf O ι) D.f D.covers s).mp
  intro i
  exact (coadjointFrame O ι (D.U i)).map_eq_zero_iff.mp (congrFun hs i)

/-- The actual coadjoint overlap equations cut out the image of restriction. -/
theorem matches_iff_mem_range (A : ∀ i, D.chart i) :
    T.Matches D.f D.frame A ↔ A ∈ LinearMap.range D.toCharts := by
  rw [T.matches_iff_existsUnique D.f D.covers, LinearMap.mem_range]
  constructor
  · rintro ⟨s, hs, _⟩
    exact ⟨s, funext hs⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, fun _ => rfl, fun _ ht => D.toCharts_injective (funext ht)⟩

/-- The submodule whose elements satisfy the twisted matching condition. -/
def matching : Submodule (Γ X) (∀ i, D.chart i) :=
  (LinearMap.range D.toCharts).copy {A | T.Matches D.f D.frame A}
    (Set.ext fun A => D.matches_iff_mem_range A)

/-- The inverse of restriction glues matching covectors linearly. -/
def sectionEquiv : (coordinateSheaf O ι).val.obj (op X) ≃ₗ[Γ X] D.matching :=
  (LinearEquiv.ofInjective D.toCharts D.toCharts_injective).trans
    (LinearEquiv.ofEq _ _ (Submodule.copy_eq _ _ _).symm)

theorem sectionEquiv_apply (s : (coordinateSheaf O ι).val.obj (op X)) (i : D.I) :
    (D.sectionEquiv s).val i =
      coadjointFrame O ι (D.U i) ((coordinateSheaf O ι).val.map (D.f i).op s) := rfl

variable (E : FramedCover.{u,w} T X) (F : FramedCover.{u,z} T X)

/-- Glue in D and read the section in E. No relation between the frames is required. -/
def changeCover : D.matching ≃ₗ[Γ X] E.matching :=
  D.sectionEquiv.symm.trans E.sectionEquiv

theorem changeCover_sectionEquiv (s : (coordinateSheaf O ι).val.obj (op X)) :
    D.changeCover E (D.sectionEquiv s) = E.sectionEquiv s :=
  congrArg E.sectionEquiv (D.sectionEquiv.symm_apply_apply s)

theorem glue_changeCover (A : D.matching) :
    E.sectionEquiv.symm (D.changeCover E A) = D.sectionEquiv.symm A :=
  E.sectionEquiv.symm_apply_apply _

theorem changeCover_self (A : D.matching) : D.changeCover D A = A :=
  D.sectionEquiv.apply_symm_apply _

theorem changeCover_trans (A : D.matching) :
    E.changeCover F (D.changeCover E A) = D.changeCover F A :=
  congrArg F.sectionEquiv (D.glue_changeCover E A)

/-- On a refinement, comparison just restricts along the chosen chart arrow.
In particular the result is independent of the choice of factorization. -/
theorem changeCover_refine (A : D.matching) (i : D.I) (j : E.I)
    (a : E.U j ⟶ D.U i) (ha : a ≫ D.f i = E.f j) :
    (D.changeCover E A).val j = restrictCovector O a (A.val i) := by
  obtain ⟨s, rfl⟩ := D.sectionEquiv.surjective A
  rw [D.changeCover_sectionEquiv, E.sectionEquiv_apply, D.sectionEquiv_apply,
    coadjointFrame_restrict]
  apply congrArg (coadjointFrame O ι (E.U j))
  let G := (coordinateSheaf O ι).val.presheaf ⋙ forget AddCommGrp
  change G.map (E.f j).op s = G.map a.op (G.map (D.f i).op s)
  rw [← FunctorToTypes.map_comp_apply, ← op_comp, ha]

/-- Replace every local frame without changing the covering family. -/
def reframe (q : ∀ i, T.P.val.obj (op (D.U i))) : FramedCover.{u,v} T X :=
  { D with frame := q }

/-- A change of torus frames keeps all the covectors unchanged. -/
theorem changeCover_reframe (q : ∀ i, T.P.val.obj (op (D.U i))) (A : D.matching) :
    (D.changeCover (D.reframe q) A).val = A.val := by
  obtain ⟨s, rfl⟩ := D.sectionEquiv.surjective A
  rw [D.changeCover_sectionEquiv]
  funext i
  rw [(D.reframe q).sectionEquiv_apply, D.sectionEquiv_apply]
  rfl

end FramedCover

end

end GLC1.Torus
