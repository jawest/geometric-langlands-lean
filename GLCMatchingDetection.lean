import GLCMatchingFlags
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Matching
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (reverse clock)
open CoherentNerve.Right (arr extend)
open FiniteSubcomplex.Envelope
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Windows (Bounds part)
local notation "𝕀" => EndpointPath.I
variable {X Y S K L P : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {d : K ⟶ S} {b y : ConeData d 0} {A : P.Subcomplex}
  {a : (A : SSet) ⟶ Out b y} {α : P ⟶ Right.space b.tip y.tip}
variable {ι : Type u} {W : K.Subcomplex} {U : ι → K.Subcomplex}

/-- Every solution distinguishes indexing cells distinguished by the
diagram. Read the front face of each mixed cell. -/
theorem detect {z z' : (W : SSet) _⦋n⦌}
    (e : d.app _ z.val ≠ d.app _ z'.val)
    (H : P ⟶ Out (seen W b) (seen W y)) (t) (x : P.obj t) :
    (H.app t x).val.cells.app _ z ≠ (H.app t x).val.cells.app _ z' := by
  intro eq
  apply e
  have f := NatTrans.congr_app (H.app t x).val.base (op ⦋n⦌)
  exact (congrFun f z).symm.trans ((congrArg ((Cocones.diagram S _).app (op ⦋n⦌)) eq).trans
    (congrFun f z'))

/-- A concrete nonempty family of prescriptions, in any parameter. -/
def unit (b : X _⦋0⦌) : (Right.space b b) _⦋0⦌ :=
  ⟨X.map (down 1).op b,by
    change X.map (Right.initial 0).op _ = _
    rw [← FunctorToTypes.map_comp_apply]; rfl,by
    change X.map (Right.tip 0).op _ = _
    rw [← FunctorToTypes.map_comp_apply]
    exact Assembly.point_zero b⟩

def identity (A : P.Subcomplex) (b : ConeData d 0) (U : ι → K.Subcomplex) :
    Data (A.ι ≫ Assembly.constant P (unit (X := under d) b)) U where
  val i := Assembly.constant P (unit (X := under d) b) ≫ cut (U i) b b
  rel _ := rfl
  agree _ _ _ _ _ _ _ _ := rfl

/-- With the fixed identity boundary, a simultaneous solution exists and
must keep the two distinguished mixed cells separate. -/
theorem control [SSet.Quasicategory S] [Nonempty ι] {c : EndCap (𝟙 (W : SSet))}
    (h : ∀ i, Stable c (U i)) {z z' : (W : SSet) _⦋2⦌}
    (b : ConeData d 0) (e : d.app _ z.val ≠ d.app _ z'.val) :
    ∃ H : (Δ[2] : SSet) ⟶ Out (seen W b) (seen W b),
      (∂Δ[2]).ι ≫ H = (∂Δ[2]).ι ≫ Assembly.constant _ (unit (X := under d) b) ≫ cut W b b ∧
      (∀ i, H ≫ shrink b b (h i).sub = (identity (P := (Δ[2] : SSet)) (∂Δ[2]) b U).val i) ∧
      ∀ t x, (H.app t x).val.cells.app _ z ≠ (H.app t x).val.cells.app _ z' := by
  obtain ⟨H,l,g⟩ := simultaneous h (identity (P := (Δ[2] : SSet)) (∂Δ[2]) b U)
  exact ⟨H,l,g,detect (z := z) (z' := z') e H⟩

end GLCFoundations.FilteredField.Matching
