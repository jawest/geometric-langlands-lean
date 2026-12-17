import GLCProjectiveAugmentRead
import GLCProjectiveAugmentResolution
import GLCProjectiveAugmentEvaluate
import GLCProjectiveCartierTotalComplex

/-! The total section maps are the previously defined maps of the signed Čech complex, after forgetting scalars. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open TopologicalSpace Cohomology
open AlgebraicGeometry TwoChart GLCSchemeModulePullback
open scoped Pushed
variable (k : Type u) [Field k]
local notation "Z" => model k
local notation "U₀" => Pushed.chart k Side.zero
local notation "U₁" => Pushed.chart k Side.infinity

variable {k} {M N : (model k).Modules} (d : M ⟶ N)
abbrev abMap : underlying M ⟶ underlying N := (SheafOfModules.toSheaf (Z).ringCatSheaf).map d
abbrev data := rows U₀ U₁ (abMap d)
abbrev signed := total (C := Ab (Z).carrier) (R := row U₀ U₁ (underlying M))
  (S := row U₀ U₁ (underlying N)) (rows U₀ U₁ (abMap d))
abbrev forgetK (k : Type u) [Field k] := forget₂ (ModuleCat.{u} k) AddCommGrp.{u}

def readZero (M : (Z).Modules) : Cohomology.Global (row U₀ U₁ (underlying M)).X₂ ≃+
    Pushed.C₀ k M := readPair (underlying M) U₀ U₁

def readOne (M : (Z).Modules) : Cohomology.Global (row U₀ U₁ (underlying M)).X₃ ≃+
    Pushed.C₁ k M := readCut (underlying M) (U₀ ⊓ U₁)

def readMid : Cohomology.Global (signed d).X₂ ≃+ Pushed.Mid k M N :=
  (pair _ _ ⊤).trans ((readOne M).prodCongr (readZero N))

theorem first_map (x : Cohomology.Global (signed d).X₁) :
    readMid d (app (signed d).f ⊤ x) = Pushed.d₀ d (readZero M x) := by
  apply Prod.ext
  · change readOne M (app ((signed d).f ≫ biprod.fst) ⊤ x) = _
    have h : (signed d).f ≫ biprod.fst = (row U₀ U₁ (underlying M)).g :=
      biprod.lift_fst _ _
    rw [h]
    exact read_row x
  · change readZero N (app ((signed d).f ≫ biprod.snd) ⊤ x) = _
    have h : (signed d).f ≫ biprod.snd = (data d).τ₂ := biprod.lift_snd _ _
    rw [h]
    exact read_rows (abMap d) x

theorem last_map (x : Cohomology.Global (signed d).X₂) :
    readOne N (app (signed d).g ⊤ x) = Pushed.d₁ d (readMid d x) := by
  change readOne N (app (row U₀ U₁ (underlying N)).g ⊤ (app biprod.snd ⊤ x) -
    app (data d).τ₃ ⊤ (app biprod.fst ⊤ x)) = _
  rw [map_sub]
  exact congrArg₂ (· - ·)
    (read_row (U := U₀) (V := U₁) (F := underlying N) (app biprod.snd ⊤ x))
    (read_cutMap (U := U₀ ⊓ U₁) (abMap d) (app biprod.fst ⊤ x))

def sectionIso :
    (signed d).map (sections (Z).carrier) ≅ (Pushed.total d).map (forgetK k) :=
  ShortComplex.isoMk
    (AddEquiv.toAddCommGrpIso (readZero M))
    (AddEquiv.toAddCommGrpIso (readMid d))
    (AddEquiv.toAddCommGrpIso (readOne N))
    (by apply ConcreteCategory.hom_ext; exact fun x => (first_map d x).symm)
    (by apply ConcreteCategory.hom_ext; exact fun x => (last_map d x).symm)

abbrev evaluated :=
  ((sections (Z).carrier).mapHomologicalComplex (ComplexShape.up ℤ)).obj (window (signed d))

def globalIso : evaluated d ≅ window ((Pushed.total d).map (forgetK k)) :=
  evaluate _ (sectionIso d)

end
end GLC1.ProjectiveLine.Cartier.Augmentation
