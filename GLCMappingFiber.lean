import GLCConnectivePullback
import GLCMappingSSet
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Mapping out of a cone as a pullback against based paths

All corners use the existing simplicial mapping modules or the inverse
Dold–Kan image of a connective based-path complex. The square is an
ordinary pullback, also after forgetting to simplicial sets. The
nullhomotopy is specified on normalized chains.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.MappingFiber
open ConnectiveFiber TruncatedHom
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
variable (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ}
variable (f : F ⟶ G) [HasHomotopyCofiber f]
local notation "P" => precompose (R := k) (G := T) f
local notation "I" => precompose (R := k) (G := T) (mappingCone.inr f)
local notation "N" => Abelian.DoldKan.N
local notation "Γ" => Abelian.DoldKan.Γ

/-- The signed comparison carries restriction along the cone inclusion
to the first projection before truncation. -/
theorem raw_projection : (linearHomSourceConeIso k T f).hom ≫ proj P = I := by
  ext1 i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact congrArg Prod.fst (linearHomSourceConeIso_apply k T f i z)

/-- The actual simplicial map induced by an ordinary source arrow. -/
abbrev restrict (a : F ⟶ G) : mappingModule k G T ⟶ mappingModule k F T :=
  (simplicialMapping k).map (a.op, 𝟙 T)

theorem restrict_eq (a : F ⟶ G) :
    restrict k T a = (Γ).map (tr.map (precompose (R := k) (G := T) a)) := by
  change (Γ).map (tr.map (precompose (R := k) (G := T) a ≫ postcompose (𝟙 T))) = _
  rw [postcompose_id, Category.comp_id]

abbrev normal (X : CochainComplex A ℤ) :
    (N).obj (mappingModule k X T) ≅ tr.obj (linearHomComplex k X T) :=
  (simplicialMappingNormalization k).app (op X, T)

/-- Normalized chains of the mapping module out of the cone. -/
def comparison : (N).obj (mappingModule k (mappingCone f) T) ≅ fiber P :=
  normal k T (mappingCone f) ≪≫ tr.mapIso (linearHomSourceConeIso k T f)

theorem normal_restrict (a : F ⟶ G) :
    (N).map (restrict k T a) ≫ (normal k T F).hom =
      (normal k T G).hom ≫ tr.map (precompose (R := k) (G := T) a) := by
  rw [restrict_eq]
  exact (Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).counitIso.hom.naturality _

theorem comparison_projection :
    (comparison k T f).hom ≫ projection P =
      (N).map (restrict k T (mappingCone.inr f)) ≫ (normal k T G).hom := by
  rw [normal_restrict, comparison, Iso.trans_hom, Category.assoc]
  change _ ≫ tr.map _ ≫ tr.map _ = _
  rw [← tr.map_comp, raw_projection]

/-- The simplicial counterpart, before normalizing. -/
def simplicialIso :
    mappingModule k (mappingCone f) T ≅ (Γ).obj (fiber P) :=
  (Γ).mapIso (tr.mapIso (linearHomSourceConeIso k T f))

theorem simplicial_projection :
    (simplicialIso k T f).hom ≫ (Γ).map (projection P) =
      restrict k T (mappingCone.inr f) := by
  rw [restrict_eq]
  change (Γ).map (tr.map (linearHomSourceConeIso k T f).hom) ≫ (Γ).map (tr.map (proj P)) = _
  rw [← (Γ).map_comp, ← tr.map_comp, raw_projection]

/-- This leg remembers the chosen nullhomotopy, including its sign. -/
def witness : mappingModule k (mappingCone f) T ⟶
    (Γ).obj (fiber (𝟙 (linearHomComplex k F T))) :=
  (simplicialIso k T f).hom ≫ (Γ).map (toPath P)

theorem simplicial_pullback :
    IsPullback (restrict k T (mappingCone.inr f)) (witness k T f)
      (restrict k T f) ((Γ).map (projection (𝟙 (linearHomComplex k F T)))) := by
  refine (gamma_pullback P).of_iso (simplicialIso k T f).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom,
      ← simplicial_projection, Iso.inv_hom_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, witness, Iso.inv_hom_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, Iso.refl_hom, Category.id_comp, restrict_eq]
  · simp

theorem sset_pullback :
    let U := SimplicialModule.forgetToSSet k
    IsPullback (U.map (restrict k T (mappingCone.inr f))) (U.map (witness k T f))
      (U.map (restrict k T f)) (U.map ((Γ).map (projection (𝟙 (linearHomComplex k F T))))) := by
  unfold SimplicialModule.forgetToSSet
  haveI : PreservesLimitsOfSize.{0,0} (forget (ModuleCat.{u} k)) :=
    ModuleCat.forget_preservesLimitsOfSize.{0,0,u,u}
  haveI : PreservesLimitsOfShape WalkingCospan (forget (ModuleCat.{u} k)) := inferInstance
  haveI := whiskeringRight_preservesLimitsOfShape (C := SimplexCategoryᵒᵖ)
    (J := WalkingCospan) (forget (ModuleCat.{u} k))
  exact IsPullback.map _ (simplicial_pullback k T f)

/-- Normalize the simplicial path leg and then read its homotopy coordinate. -/
theorem witness_path (i : ℕ) :
    ((N).map (witness k T f) ≫
      (Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).counitIso.hom.app
        (fiber (𝟙 (linearHomComplex k F T)))).f i ≫
      path (𝟙 (linearHomComplex k F T)) i =
    (comparison k T f).hom.f i ≫ path P i := by
  let e := (Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).counitIso
  let a := tr.map (linearHomSourceConeIso k T f).hom
  have h : (N).map (witness k T f) ≫ e.hom.app _ =
      (comparison k T f).hom ≫ toPath P := by
    change (N).map ((Γ).map a ≫ (Γ).map (toPath P)) ≫ _ = _
    rw [← (Γ).map_comp]
    exact (e.hom.naturality (a ≫ toPath P)).trans (Category.assoc _ _ _).symm
  rw [h, comp_f, Category.assoc, toPath_path]

/-- The chain homotopy on normalization with values in the good
truncation of Hom(F,T), via the Dold–Kan counit. -/
def nullhomotopy :
    Homotopy ((N).map (restrict k T (mappingCone.inr f)) ≫
      (N).map (restrict k T f) ≫ (normal k T F).hom) 0 where
  hom := ((null P).compLeft (comparison k T f).hom).hom
  zero := ((null P).compLeft (comparison k T f).hom).zero
  comm i := by
    have e := ((null P).compLeft (comparison k T f).hom).comm i
    conv_rhs at e => arg 2; rw [comp_zero]
    conv_lhs at e => rw [← Category.assoc, comparison_projection, Category.assoc, ← normal_restrict]
    exact e

theorem nullhomotopy_hom (i : ℕ) :
    (nullhomotopy k T f).hom i (i + 1) = (comparison k T f).hom.f i ≫ path P i := by
  change _ ≫ (null P).hom i (i + 1) = _
  rw [null_hom]

/-- The comparison is natural in the opposite arrow and in T. -/
def naturalComparison [HasBinaryBiproducts A] :
    (cochainConeFunctor A).op.prod (𝟭 (CochainComplex A ℤ)) ⋙
        simplicialMapping (A := A) k ⋙ (N) ≅
      precomposeArrowProd (A := A) k ⋙ cochainConeFunctor (ModuleCat.{u} k) ⋙
        CategoryTheory.shiftFunctor _ (-1 : ℤ) ⋙ tr :=
  NatIso.ofComponents (fun X => comparison k X.2 X.1.unop.hom) (by
    intro X Y s
    let t := ((cochainConeFunctor A).op.prod (𝟭 (CochainComplex A ℤ))).map s
    have h₁ := (simplicialMappingNormalization (A := A) k).hom.naturality t
    have h₂ := congrArg (tr.map) ((linearHomSourceConeProdNatIso (A := A) k).hom.naturality s)
    rw [tr.map_comp, tr.map_comp] at h₂
    let e := (linearHomSourceConeProdNatIso (A := A) k).hom
    let d := (simplicialMappingNormalization (A := A) k).hom
    refine (Category.assoc _ (d.app _) (tr.map (e.app Y))).symm.trans ?_
    refine (congrArg (· ≫ tr.map (e.app Y)) h₁).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (d.app _ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

/-- Insert a cochain in positive degree into the actual normalized complex. -/
def insert (X : CochainComplex A ℤ) (i : ℕ) :
    (linearHomComplex k X T).X (-((i + 1 : ℕ) : ℤ)) ⟶ ((N).obj (mappingModule k X T)).X (i + 1) :=
  (atSucc (linearHomComplex k X T) i).inv ≫ (normal k T X).inv.f (i + 1)

/-- The normalized homotopy recovers minus the signed second projection. -/
theorem insert_null (i : ℕ) :
    insert k T (mappingCone f) i ≫ (nullhomotopy k T f).hom (i + 1) (i + 2) ≫
      read (linearHomComplex k F T) (i + 2) =
    (linearHomSourceConeIso k T f).hom.f (-((i + 1 : ℕ) : ℤ)) ≫
      hcoord P (-((i + 1 : ℕ) : ℤ)) (-((i + 2 : ℕ) : ℤ)) (by omega) := by
  rw [nullhomotopy_hom, Category.assoc _ (path _ _), path_read, comparison,
    Iso.trans_hom, comp_f, insert, Category.assoc, Category.assoc,
    ← Category.assoc ((normal k T (mappingCone f)).inv.f _), ← comp_f, Iso.inv_hom_id,
    id_f, Category.id_comp]
  change _ ≫ (tr.map (linearHomSourceConeIso k T f).hom).f _ ≫ _ ≫ _ = _
  rw [← Category.assoc ((tr.map _).f _), read_map, Category.assoc, TruncatedHom.read,
    Iso.inv_hom_id_assoc]

end GLCFoundations.MappingFiber
