import GLCProjectiveCartierFormSumDerivative
import GLCProjectiveCartierFormSumSplit

/-! Read the differential on the inclusions of the original twist
equalizers. Multiplication by an integer is the additive action on Hom. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.FormSum
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct PowerCover
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k
local notation "F₀" => upstairs k p 1
local notation "F₁" => upstairs k p X

private theorem local_scalar {R : Type u} [CommRing R] (A B C : Frame R)
    (a : A.M →ₗ[R] B.M) (d : B.M →ₗ[R] C.M) (b : A.M →ₗ[R] C.M)
    (n : ℕ) (h : ∀ x, d (a x) = n • b x) :
    Frame.arrow (U := A) (V := B) a ≫ Frame.arrow (U := B) (V := C) d =
      n • Frame.arrow (U := A) (V := C) b := by
  apply Frame.ext (U := A)
  intro x
  let ev : (A.sheaf ⟶ C.sheaf) →+ C.sheaf.val.obj (op ⊤) :=
    ⟨⟨fun t => t.val.app (op ⊤) (A.sectionOf x), rfl⟩, fun _ _ => rfl⟩
  let sec : C.M →+ C.sheaf.val.obj (op ⊤) :=
    ⟨⟨C.sectionOf, map_zero (GLCAffineTildeHomEquiv.numeratorMap C.M ≫
      GLCAffineTildeHomEquiv.globalMap C.iso.hom).hom⟩, Frame.section_add⟩
  change (Frame.arrow (U := B) (V := C) d).val.app (op ⊤)
    ((Frame.arrow (U := A) (V := B) a).val.app (op ⊤) (A.sectionOf x)) =
    ev (n • Frame.arrow (U := A) (V := C) b)
  rw [Frame.arrow_section, Frame.arrow_section, h, map_nsmul]
  exact (map_nsmul sec n (b x)).trans (congrArg (n • ·)
    (Frame.arrow_section (U := A) (V := C) b x).symm)

private theorem global_scalar {k : Type u} [Field k] {A B C : Data k}
    (a : Data.Arrow A B) (d : Data.Arrow B C) (b : Data.Arrow A C)
    (n : ℕ) (h : ∀ s x, d.poly s (a.poly s x) = n • b.poly s x) :
    a.globalMap ≫ d.globalMap = n • b.globalMap := by
  apply C.ext
  intro s
  have e : a.localMap s ≫ d.localMap s = n • b.localMap s :=
    local_scalar A.chart B.chart C.chart _ _ _ n (h s)
  let l := push (chartMap k s)
  let g : (A.chart.sheaf ⟶ C.chart.sheaf) →+
      (l.obj A.chart.sheaf ⟶ l.obj C.chart.sheaf) :=
    ⟨⟨fun t => l.map t, rfl⟩, fun _ _ => rfl⟩
  have q : (push (chartMap k s)).map (n • b.localMap s) =
      n • (push (chartMap k s)).map (b.localMap s) := map_nsmul g n _
  rw [Category.assoc, Data.Arrow.proj_map, ← Category.assoc, Data.Arrow.proj_map,
    Category.assoc, ← CategoryTheory.Functor.map_comp, e, q, Preadditive.comp_nsmul,
    Preadditive.nsmul_comp, Data.Arrow.proj_map]

variable [CharP k p]
local notation "d₀" => Data.Arrow.globalMap (differential k p)

omit [NeZero p] in
private theorem same_weight {z w : ℤ} (hz : z ≤ 0) (hw : w ≤ 0) (e : z = w)
    (a : Data.Arrow (PowerSum.modeAt k z) F₀) (b : Data.Arrow (PowerSum.modeAt k w) F₁)
    (n : ℕ) (h : ∀ s (x : k[X]), (differential k p).poly s (a.poly s x) = n • b.poly s x) :
    (PowerSum.twistIso k z hz).hom ≫ a.globalMap ≫ d₀ =
      (n • eqToHom (congrArg (Equalizer.sheaf k) e)) ≫
        (PowerSum.twistIso k w hw).hom ≫ b.globalMap := by
  subst w
  rw [global_scalar _ _ b n h, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
    eqToHom_refl, Category.id_comp]

omit [NeZero p] [CharP k p] in
theorem weight_eq (i : Fin p) (hi : i.val ≠ 0) : PowerSum.weight p i = weight p i := by
  rw [PowerSum.weight, weight, if_neg hi, if_neg hi]

def entry (i : Fin p) : PowerSum.line k p i ⟶ line k p i :=
  if hi : i.val = 0 then 0
  else i.val • eqToHom (congrArg (Equalizer.sheaf k) (weight_eq p i hi))

theorem column (i : Fin p) :
    (PowerSum.lineIso k p i).hom ≫ (PowerSum.insert k p i).globalMap ≫ d₀ =
      entry k p i ≫ (lineIso k p i).hom ≫ ((family k p).insert i).globalMap := by
  by_cases hi : i.val = 0
  · have h : (PowerSum.insert k p i).globalMap ≫ d₀ = 0 := by
      apply Data.Arrow.comp_zero
      intro s x
      have e := derivative_column k p s i x
      rw [hi, zero_smul] at e
      exact e
    rw [entry, dif_pos hi, h, Limits.comp_zero, Limits.zero_comp]
  · rw [entry, dif_neg hi]
    exact same_weight k p (by unfold PowerSum.weight; split <;> decide)
      (by unfold weight; split <;> decide) (weight_eq p i hi)
      (PowerSum.insert k p i) ((family k p).insert i) i.val
      (fun s x => derivative_column k p s i x)

end
end GLC1.ProjectiveLine.Cartier.FormSum
