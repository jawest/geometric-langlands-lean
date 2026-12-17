import GLCProjectiveCartierSummandMaps
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Sum the coordinate projectors as morphisms of sheaves. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.PowerSum
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct PowerCover
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k
local notation "U" => upstairs k p 1
local notation "D" i => mode k p i

omit [NeZero p] in
private theorem frame_total {R : Type u} [CommRing R]
    (V : Frame R) (N : Fin p → Frame R)
    (a : ∀ i, V.M →ₗ[R] (N i).M) (b : ∀ i, (N i).M →ₗ[R] V.M)
    (h : ∀ x, ∑ i, b i (a i x) = x) :
    ∑ i, Frame.arrow («U» := V) (V := N i) (a i) ≫
      Frame.arrow («U» := N i) (V := V) (b i) = 𝟙 _ := by
  apply Frame.ext («U» := V)
  intro x
  let ev : (V.sheaf ⟶ V.sheaf) →+ V.sheaf.val.obj (op ⊤) :=
    ⟨⟨fun t => t.val.app (op ⊤) (V.sectionOf x), rfl⟩, fun _ _ => rfl⟩
  let sec : V.M →+ V.sheaf.val.obj (op ⊤) :=
    ⟨⟨V.sectionOf, map_zero (GLCAffineTildeHomEquiv.numeratorMap V.M ≫
      GLCAffineTildeHomEquiv.globalMap V.iso.hom).hom⟩, Frame.section_add⟩
  change ev (∑ i, Frame.arrow («U» := V) (V := N i) (a i) ≫
    Frame.arrow («U» := N i) (V := V) (b i)) = sec x
  rw [map_sum]
  refine Eq.trans ?_ ((map_sum sec (fun i => b i (a i x)) Finset.univ).symm.trans
    (congrArg sec (h x)))
  apply Finset.sum_congr rfl
  intro i _
  change (Frame.arrow («U» := N i) (V := V) (b i)).val.app (op ⊤)
    ((Frame.arrow («U» := V) (V := N i) (a i)).val.app (op ⊤) (V.sectionOf x)) = _
  rw [Frame.arrow_section, Frame.arrow_section]
  rfl

omit [NeZero p] in
private theorem push_sum {S B : Scheme.{u}} (l : S ⟶ B) {V : S.Modules}
    (f : Fin p → (V ⟶ V)) :
    (push l).map (∑ i, f i) = ∑ i, (push l).map (f i) := by
  let g : (V ⟶ V) →+ ((push l).obj V ⟶ (push l).obj V) :=
    ⟨⟨fun t => (push l).map t, rfl⟩, fun _ _ => rfl⟩
  exact map_sum g f _

omit [NeZero p] in
theorem totalOf (M : Data k) (N : Fin p → Data k)
    (a : ∀ i, Data.Arrow M (N i)) (b : ∀ i, Data.Arrow (N i) M)
    (h : ∀ s x, ∑ i, (b i).poly s ((a i).poly s x) = x) :
    ∑ i : Fin p, (a i).globalMap ≫ (b i).globalMap = 𝟙 _ := by
  apply Data.ext
  intro s
  let f (i : Fin p) := (a i).localMap s ≫ (b i).localMap s
  have h : ∑ i, f i = 𝟙 _ :=
    frame_total p M.chart (fun i => (N i).chart) (fun i => (a i).poly s)
      (fun i => (b i).poly s) (h s)
  rw [Preadditive.sum_comp, Category.id_comp]
  have h' : ∑ i, (push (chartMap k s)).map (f i) = 𝟙 _ := by
    rw [← push_sum, h, (push (chartMap k s)).map_id]
  refine Eq.trans ?_ ((Preadditive.comp_sum Finset.univ (M.proj s) (fun i => (push (chartMap k s)).map (f i))).symm.trans ?_)
  · apply Finset.sum_congr rfl
    intro i _
    rw [Category.assoc, Data.Arrow.proj_map, ← Category.assoc, Data.Arrow.proj_map,
      Category.assoc, ← CategoryTheory.Functor.map_comp]
  · rw [h', Category.comp_id]

theorem total :
    ∑ i : Fin p, (project k p i).globalMap ≫ (insert k p i).globalMap = 𝟙 _ :=
  totalOf k p U (mode k p) (project k p) (insert k p) (reconstruction k p)

end
end GLC1.ProjectiveLine.Cartier.PowerSum
