import GLCAffineCartierNaturality

/-!
# Functorial gluing of the module and form sheaves

The two realizations differ only in their first comparison, by the unit
−X² converting dX into the dY frame. The common construction lifts the
two chart arrows through the existing equalizer square.
-/

open CategoryTheory Opposite AlgebraicGeometry ModuleCat Polynomial GLCAffineOperator
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineTildeFunctor
open GLC1.ProjectiveLine.Equalizer (boundary)
open GLC1.ProjectiveLine.TwoChart (model Side)
namespace GLCAffineCartier.Descent
open TwoChart Punctured Geometry Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

section
variable {X Y Z : Scheme.{u}} (j : Y ⟶ Z) (p : X ⟶ Y) (i : X ⟶ Z) (h : p ≫ j = i)
  {M N : Y.Modules} {U V : X.Modules}

private theorem boundary_natural (a : (pull p).obj M ⟶ U) (b : (pull p).obj N ⟶ V)
    (f : M ⟶ N) (g : U ⟶ V)
    (s : f ≫ (schemeAdj p).homEquiv _ _ b = (schemeAdj p).homEquiv _ _ a ≫ (push p).map g) :
    (push j).map f ≫ boundary j p i h N V b =
      boundary j p i h M U a ≫ (push i).map g := by
  subst i
  change (push j).map f ≫ (push j).map ((schemeAdj p).homEquiv _ _ b) = _
  rw [← Functor.map_comp, s, Functor.map_comp]
  rfl

private theorem cone_square {C : Type*} [Category C]
    {W X Y U X' Y' U' : C} {u : W ⟶ X} {v : W ⟶ Y}
    {a : X ⟶ U} {b : Y ⟶ U} {a' : X' ⟶ U'} {b' : Y' ⟶ U'}
    {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : U ⟶ U'}
    (h : u ≫ a = v ≫ b) (ha : α ≫ a' = a ≫ γ) (hb : β ≫ b' = b ≫ γ) :
    (u ≫ α) ≫ a' = (v ≫ β) ≫ b' := by
  rw [Category.assoc, Category.assoc, ha, hb, ← Category.assoc, h, Category.assoc]

private theorem lift_glue {Y' : Scheme.{u}} (q : X ⟶ Y') (j' : Y' ⟶ Z)
    (H : IsPullback p q j j') {M' N' : Y'.Modules}
    (a : (pull p).obj M ≅ U) (a' : (pull p).obj N ≅ V)
    (b : (pull q).obj M' ≅ U) (b' : (pull q).obj N' ≅ V)
    (f : M ⟶ N) (f' : M' ⟶ N') (g : U ⟶ V)
    (s : f ≫ (schemeAdj p).homEquiv _ _ a'.hom =
      (schemeAdj p).homEquiv _ _ a.hom ≫ (push p).map g)
    (t : f' ≫ (schemeAdj q).homEquiv _ _ b'.hom =
      (schemeAdj q).homEquiv _ _ b.hom ≫ (push q).map g) :
    ∃ u : glue H a b ⟶ glue H a' b',
      u ≫ left H a' b' = left H a b ≫ (push j).map f ∧
      u ≫ right H a' b' = right H a b ≫ (push j').map f' := by
  have h₀ := boundary_natural j p (p ≫ j) rfl a.hom a'.hom f g s
  have h₁ := boundary_natural j' q (p ≫ j) H.w.symm b.hom b'.hom f' g t
  have hc : (left H a b ≫ (push j).map f) ≫ firstMap j a' =
      (right H a b ≫ (push j').map f') ≫ secondMap H b' :=
    cone_square (square H a b).w h₀ h₁
  let r := square H a' b'
  exact ⟨r.lift _ _ hc, r.lift_fst _ _ hc, r.lift_snd _ _ hc⟩

end

variable {k : Type u} [Field k]

structure Frame (k : Type u) [Field k] where
  iso : ∀ P : Modules k, (pull (zeroMap k)).obj (chartSheaf P.zero) ≅ common P
  natural : ∀ {P Q : Modules k} (f : P ⟶ Q),
    chartArrow f.zero ≫ (schemeAdj (zeroMap k)).homEquiv _ _ (iso Q).hom =
      (schemeAdj (zeroMap k)).homEquiv _ _ (iso P).hom ≫ (push (zeroMap k)).map (commonArrow f)

def ordinary (k : Type u) [Field k] : Frame k := ⟨zeroFrame, zero_square⟩

def factorIso (P : Modules k) := scaleIso (common P) (factor k) (factor_unit k)

theorem factor_natural {P Q : Modules k} (f : P ⟶ Q) :
    commonArrow f ≫ (factorIso Q).hom = (factorIso P).hom ≫ commonArrow f := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (((commonArrow f).val.app (op U)).hom.map_smul
    (StructureSheaf.toOpen (AwayX k) U (factor k)) x).symm

def formFrame (k : Type u) [Field k] : Frame k where
  iso P := zeroFrame P ≪≫ factorIso P
  natural {P Q} f := by
    simp only [Iso.trans_hom, Adjunction.homEquiv_naturality_right]
    rw [← Category.assoc, zero_square, Category.assoc, ← Functor.map_comp, factor_natural,
      Functor.map_comp, Category.assoc]

local notation "H" => intersection k
local notation "j₀" => GLC1.ProjectiveLine.TwoChart.chartMap k Side.zero
local notation "j₁" => GLC1.ProjectiveLine.TwoChart.chartMap k Side.infinity
variable (A : Frame k) {P Q R : Modules k} (f : P ⟶ Q)

abbrev realization (P : Modules k) := glue H (A.iso P) (infinityFrame P)
abbrev fst (P : Modules k) := left H (A.iso P) (infinityFrame P)
abbrev snd (P : Modules k) := right H (A.iso P) (infinityFrame P)

private theorem exists_arrow :
    ∃ u : realization A P ⟶ realization A Q,
      u ≫ fst A Q = fst A P ≫ (push j₀).map (chartArrow f.zero) ∧
      u ≫ snd A Q = snd A P ≫ (push j₁).map (chartArrow f.infinity) :=
  lift_glue j₀ (zeroMap k) (infinityMap k) j₁ H (A.iso P) (A.iso Q)
    (infinityFrame P) (infinityFrame Q) (chartArrow f.zero) (chartArrow f.infinity)
    (commonArrow f) (A.natural f) (infinity_square f)

def descend : realization A P ⟶ realization A Q := (exists_arrow A f).choose

theorem descend_fst :
    descend A f ≫ fst A Q = fst A P ≫ (push j₀).map (chartArrow f.zero) :=
  (exists_arrow A f).choose_spec.1

theorem descend_snd :
    descend A f ≫ snd A Q = snd A P ≫ (push j₁).map (chartArrow f.infinity) :=
  (exists_arrow A f).choose_spec.2

private theorem chart_id (C : Chart (baseOpen k)) : chartArrow (𝟙 C) = 𝟙 _ :=
  (tildeFunctor k[X]).map_id _

private theorem chart_comp {C D E : Chart (baseOpen k)} (u : C ⟶ D) (v : D ⟶ E) :
    chartArrow (u ≫ v) = chartArrow u ≫ chartArrow v :=
  (tildeFunctor k[X]).map_comp _ _

def realize : Modules k ⥤ (model k).Modules where
  obj P := realization A P
  map f := descend A f
  map_id P := by
    apply (square H (A.iso P) (infinityFrame P)).hom_ext
    · change descend A (𝟙 P) ≫ fst A P = 𝟙 _ ≫ fst A P
      rw [descend_fst, Category.id_comp, show MatchingMap.zero (𝟙 P) = 𝟙 _ from rfl,
        chart_id, CategoryTheory.Functor.map_id, Category.comp_id]
    · change descend A (𝟙 P) ≫ snd A P = 𝟙 _ ≫ snd A P
      rw [descend_snd, Category.id_comp, show MatchingMap.infinity (𝟙 P) = 𝟙 _ from rfl,
        chart_id, CategoryTheory.Functor.map_id, Category.comp_id]
  map_comp {P Q R} f g := by
    apply (square H (A.iso R) (infinityFrame R)).hom_ext
    · change descend A (f ≫ g) ≫ fst A R = _ ≫ fst A R
      rw [descend_fst, Category.assoc, descend_fst, ← Category.assoc, descend_fst,
        show MatchingMap.zero (f ≫ g) = f.zero ≫ g.zero from rfl, chart_comp, Functor.map_comp, Category.assoc]
    · change descend A (f ≫ g) ≫ snd A R = _ ≫ snd A R
      rw [descend_snd, Category.assoc, descend_snd, ← Category.assoc, descend_snd,
        show MatchingMap.infinity (f ≫ g) = f.infinity ≫ g.infinity from rfl, chart_comp, Functor.map_comp,
        Category.assoc]

end
end GLCAffineCartier.Descent
