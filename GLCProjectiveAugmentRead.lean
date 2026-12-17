import GLCProjectiveAugmentExact

/-! Recovery of the two chart sections and their intersection under evaluation at the terminal open. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open TopologicalSpace Cohomology
variable {X : TopCat.{u}} {F G : Ab X} {U V W : Opens X}

def sections (X : TopCat.{u}) : Ab X ⥤ AddCommGrp.{u} :=
  sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrp.{u} ⋙
    (CategoryTheory.evaluation (Opens X)ᵒᵖ AddCommGrp.{u}).obj (op ⊤)

instance sections_zero (X : TopCat.{u}) : (sections X).PreservesZeroMorphisms := by
  unfold sections
  infer_instance

def readCut (F : Ab X) (U : Opens X) : Global (cut U F) ≃+ Sec F U :=
  AddEquiv.ofBijective (res F (show U ≤ ⊤ ⊓ U from le_inf le_top le_rfl)).hom
    (sameOpen F _ inf_le_right)

def readPair (F : Ab X) (U V : Opens X) :
    Global (cut U F ⊞ cut V F) ≃+ Sec F U × Sec F V :=
  (pair _ _ ⊤).trans ((readCut F U).prodCongr (readCut F V))

theorem read_narrow (e : V ≤ U) (x : Global (cut U F)) :
    readCut F V (app (narrow F e) ⊤ x) = res F e (readCut F U x) :=
  (res_res F (le_inf le_top le_rfl) (inf_le_inf_left ⊤ e) x).trans
    (res_res F e (le_inf le_top le_rfl) x).symm

theorem read_row (x : Global (cut U F ⊞ cut V F)) :
    readCut F (U ⊓ V) (app (row U V F).g ⊤ x) =
    res F inf_le_left (readPair F U V x).1 -
      res F inf_le_right (readPair F U V x).2 := by
  change readCut F (U ⊓ V) (app (narrow F inf_le_left) ⊤ (app biprod.fst ⊤ x) -
    app (narrow F inf_le_right) ⊤ (app biprod.snd ⊤ x)) = _
  rw [map_sub, read_narrow, read_narrow]
  rfl

theorem read_cutMap (f : F ⟶ G) (x : Global (cut U F)) :
    readCut G U (app (cutMap U f) ⊤ x) = app f U (readCut F U x) :=
  natural f (le_inf le_top le_rfl) x

theorem read_rows (f : F ⟶ G) (x : Global (cut U F ⊞ cut V F)) :
    readPair G U V (app (rows U V f).τ₂ ⊤ x) =
      (app f U (readPair F U V x).1, app f V (readPair F U V x).2) := by
  apply Prod.ext
  · change readCut G U (app (biprod.map (cutMap U f) (cutMap V f) ≫ biprod.fst) ⊤ x) = _
    rw [biprod.map_fst]
    exact read_cutMap f (app biprod.fst ⊤ x)
  · change readCut G V (app (biprod.map (cutMap U f) (cutMap V f) ≫ biprod.snd) ⊤ x) = _
    rw [biprod.map_snd]
    exact read_cutMap f (app biprod.snd ⊤ x)

end
end GLC1.ProjectiveLine.Cartier.Augmentation
