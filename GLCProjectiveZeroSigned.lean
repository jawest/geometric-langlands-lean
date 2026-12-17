import GLCProjectiveZeroCompare
import GLCProjectiveZeroResolution

/-! Taking global sections of the two-row resolution gives the signed total complex on the original two charts. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.RegularDR
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open AlgebraicGeometry TwoChart Cartier Cartier.Direct Cartier.Augmentation Cohomology
variable (k : Type u) [Field k]
local notation "Z" => model k
local notation "U₀" => Pushed.chart k Side.zero
local notation "U₁" => Pushed.chart k Side.infinity
local notation "O₀" => downstairs k 1
local notation "Ω₁" => downstairs k Polynomial.X
local notation "F" => underlying (Data.glued O₀)
local notation "G" => underlying (Data.glued Ω₁)
local notation "r₀" => rows U₀ U₁ (differential k)
local notation "T" => total r₀
local notation "f₀" => Pushed.functionLine k
local notation "ω₁" => FormSum.signedLine k
local notation "S" => ShortComplex.map (DeRham.total k) (forgetK k)

open scoped Pushed Cech

def first : Cohomology.Global (T).X₁ ≃+ DeRham.Pairs k :=
  (readZero (O₀).glued).trans (readPair k f₀).toAddEquiv

def middle : Cohomology.Global (T).X₂ ≃+ DeRham.Middle k :=
  (pair _ _ ⊤).trans (((readOne (O₀).glued).trans (readEdge k f₀).toAddEquiv).prodCongr
    ((readZero (Ω₁).glued).trans (readPair k ω₁).toAddEquiv))

def last : Cohomology.Global (T).X₃ ≃+ Cech.Intersection k :=
  (readOne (Ω₁).glued).trans (readEdge k ω₁).toAddEquiv

theorem first_map (x : Cohomology.Global (T).X₁) :
    middle k (app (T).f ⊤ x) = DeRham.dZero k (first k x) := by
  apply Prod.ext
  · change readEdge k f₀ (readOne (O₀).glued (app ((T).f ≫ biprod.fst) ⊤ x)) = _
    have h : (T).f ≫ biprod.fst = (row U₀ U₁ F).g := biprod.lift_fst _ _
    rw [h]
    refine (congrArg (readEdge k f₀) ?_).trans (read_square k f₀ (readZero (O₀).glued x))
    exact read_row x
  · change readPair k ω₁ (readZero (Ω₁).glued (app ((T).f ≫ biprod.snd) ⊤ x)) = _
    have h : (T).f ≫ biprod.snd = (r₀).τ₂ := biprod.lift_snd _ _
    rw [h]
    refine (congrArg (readPair k ω₁) ?_).trans (chart_comparison k (readZero (O₀).glued x))
    exact read_rows (differential k) x

theorem last_map (x : Cohomology.Global (T).X₂) :
    last k (app (T).g ⊤ x) = DeRham.dOne k (middle k x) := by
  change last k (app (row U₀ U₁ G).g ⊤ (app biprod.snd ⊤ x) -
    app (r₀).τ₃ ⊤ (app biprod.fst ⊤ x)) = _
  rw [map_sub, DeRham.dOne_apply]
  apply congrArg₂ (· - ·)
  · refine (congrArg (readEdge k ω₁) ?_).trans
      (read_square k ω₁ (readZero (Ω₁).glued (app biprod.snd ⊤ x)))
    exact read_row (U := U₀) (V := U₁) («F» := G) (app biprod.snd ⊤ x)
  · refine (congrArg (readEdge k ω₁) ?_).trans
      (edge_comparison k (readOne (O₀).glued (app biprod.fst ⊤ x)))
    exact read_cutMap (U := U₀ ⊓ U₁) (differential k) (app biprod.fst ⊤ x)

def shortIso : (T).map (sections (Z).carrier) ≅ S :=
  ShortComplex.isoMk
    (AddEquiv.toAddCommGrpIso (first k))
    (AddEquiv.toAddCommGrpIso (middle k))
    (AddEquiv.toAddCommGrpIso (last k))
    (by apply ConcreteCategory.hom_ext; exact fun x => (first_map k x).symm)
    (by apply ConcreteCategory.hom_ext; exact fun x => (last_map k x).symm)

def signedChain : (RGamma.gamma (Z).carrier).obj (replacement k) ≅ window S :=
  evaluate _ (shortIso k)

end
end GLC1.ProjectiveLine.RegularDR
