import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Category.ModuleCat.Basic

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
noncomputable section
namespace UnitCut
universe v

section
variable {C D : Type*} [Category.{v} C] [Category D] {e : C ⥤ D} {c : D ⥤ C} {X : C}

/-- The representing isomorphism need not be the one given by the unit.
    Compare the proof in FieldPoints.KeptMaps, lines 77–102 at 4934c65. -/
theorem extract (a : e ⊣ c)
    (h : Nonempty ((e ⋙ c) ⋙ coyoneda.obj (op X) ≅ coyoneda.obj (op X))) :
    ∃ w : X ⟶ X, Epi w ∧ ∀ Y : C,
      Function.Bijective (e.map : (X ⟶ Y) → _) ↔
      Function.Bijective (fun f : X ⟶ Y => w ≫ f) := by
  obtain ⟨ψ⟩ := h
  let t (Y : C) : (X ⟶ Y) ≃ (X ⟶ c.obj (e.obj Y)) := (ψ.app Y).toEquiv.symm
  have ht {Y : C} (f : X ⟶ Y) : t Y f = t X (𝟙 X) ≫ c.map (e.map f) := by
    exact (congrArg (t Y) (Category.id_comp f)).symm.trans
      (ConcreteCategory.congr_hom (ψ.inv.naturality f) (𝟙 X))
  obtain ⟨w, hw⟩ := (t X).surjective (a.unit.app X)
  have he {Y : C} (f : X ⟶ Y) :
      a.homEquiv X (e.obj Y) (e.map f) = t Y (w ≫ f) := by
    rw [a.homEquiv_apply, ← hw, ht w, ht (w ≫ f), e.map_comp, c.map_comp, Category.assoc]
  refine ⟨w, ⟨?_⟩, fun Y => ?_⟩
  · intro Y f g hfg
    have eq := (a.homEquiv X (e.obj Y)).injective
      ((he f).trans ((congrArg (t Y) hfg).trans (he g).symm))
    exact (t Y).injective (by rw [ht f, ht g, eq])
  · rw [← Function.Bijective.of_comp_iff' (a.homEquiv X (e.obj Y)).bijective
          (e.map : (X ⟶ Y) → _)]
    rw [show a.homEquiv X (e.obj Y) ∘ e.map = t Y ∘ (fun f : X ⟶ Y => w ≫ f)
          from funext he]
    exact Function.Bijective.of_comp_iff' (t Y).bijective _

theorem point {B : Type*} [Category B] {V : C ⥤ B} {G : B ⥤ C}
    (a : V ⊣ G) (w : X ⟶ X) [Epi w] [IsIso (V.map w)] (M : B) :
    Function.Bijective (fun f : X ⟶ G.obj M => w ≫ f) := by
  refine ⟨fun _ _ h => (cancel_epi w).mp h, fun f => ?_⟩
  obtain ⟨g, rfl⟩ := (a.homEquiv X M).surjective f
  exact ⟨a.homEquiv X M (inv (V.map w) ≫ g), by
    dsimp only
    rw [← a.homEquiv_naturality_left, IsIso.hom_inv_id_assoc]⟩
end

section
variable {C : Type*} [Category C] [Preadditive C] {K A : C}

theorem silent (b : A ⟶ A) (i : K ⟶ A) (p : A ⟶ K)
    (ip : i ≫ p = 𝟙 K) (ib : i ≫ b = 0) {Z : C}
    (h : Function.Surjective (fun g : A ⟶ Z => b ≫ g)) (f : K ⟶ Z) : f = 0 := by
  obtain ⟨g, hg⟩ := h (p ≫ f)
  change b ≫ g = p ≫ f at hg
  rw [← Category.id_comp f, ← ip, Category.assoc, ← hg, ← Category.assoc, ib, zero_comp]

theorem splitTest {I : Type*} (U : I → C) (b s : A ⟶ A) (i : K ⟶ A) (p : A ⟶ K)
    (sb : s ≫ b = 𝟙 A) (ip : i ≫ p = 𝟙 K) (ib : i ≫ b = 0)
    (decomp : (b ≫ s) + (p ≫ i) = 𝟙 A)
    (h : ∀ n, Function.Surjective (fun g : A ⟶ U n => b ≫ g))
    (detect : (∀ n, ∀ f : K ⟶ U n, f = 0) → IsZero K) : IsIso b := by
  have hk := detect fun n => silent b i p ip ib (h n)
  rw [hk.eq_of_src i 0, comp_zero, add_zero] at decomp
  exact ⟨s, decomp, sb⟩

variable [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

theorem triangleTest (U : C) (b : A ⟶ A) [Epi b] (i : K ⟶ A) (d : A ⟶ K⟦(1 : ℤ)⟧)
    (ht : Triangle.mk i b d ∈ distTriang C)
    (h : ∀ n : ℤ, Function.Surjective (fun g : A ⟶ U⟦n⟧ => b ≫ g))
    (detect : (∀ n : ℤ, ∀ f : K ⟶ U⟦n⟧, f = 0) → IsZero K) : IsIso b := by
  have hm : Mono i := Triangle.mono₁ _ ht (Triangle.mor₃_eq_zero_of_epi₂ _ ht (inferInstanceAs (Epi b)))
  have := isSplitMono_of_mono i
  exact (Triangle.isZero₁_iff_isIso₂ _ ht).mp (detect fun n =>
    silent b i (retraction i) (IsSplitMono.id i) (comp_distTriang_mor_zero₁₂ _ ht) (h n))
end

section
variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An explicit induction principle for the compact complement.
    Its application to any particular perfect category is separate. -/
def Generated (U K : C) : Prop :=
  ∀ P : C → Prop, P U →
    (∀ Z, IsZero Z → P Z) →
    (∀ X Y, ∀ i : X ⟶ Y, ∀ p : Y ⟶ X, i ≫ p = 𝟙 X → P Y → P X) →
    (∀ X, P X → ∀ n : ℤ, P (X⟦n⟧)) →
    (∀ T : Triangle C, (T ∈ distTriang C) → P T.obj₁ → P T.obj₃ → P T.obj₂) → P K

theorem detect {U K : C} (g : Generated U K)
    (h : ∀ n : ℤ, ∀ f : K ⟶ U⟦n⟧, f = 0) : IsZero K := by
  have hs := g (fun Y => ∀ n : ℤ, ∀ f : K ⟶ Y⟦n⟧, f = 0) h
    (fun _ hz n f => ((shiftFunctor C n).map_isZero hz).eq_of_tgt f _)
    (fun X Y i p hip hy n f => by
      have he := hy n (f ≫ i⟦n⟧')
      simpa [← Functor.map_comp, hip] using congrArg (· ≫ p⟦n⟧') he)
    (fun X hx m n f => by
      rw [← cancel_mono ((shiftFunctorAdd C m n).inv.app X), zero_comp]
      exact hx _ _)
    (fun T ht h₁ h₃ n f => by
      obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T ht n)
        f (h₃ n _)
      rw [ha, h₁ n a, zero_comp])
  rw [IsZero.iff_id_eq_zero]
  simpa using congrArg (· ≫ (shiftFunctorZero C ℤ).hom.app K)
    (hs 0 ((shiftFunctorZero C ℤ).inv.app K))
end

section
variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

theorem fibre (R : Type*) [CommRing R] [Linear R C] {U A : C} (g : Generated U A)
    (fin : ∀ n : ℤ, IsArtinian R (A ⟶ U⟦n⟧)) (b : A ⟶ A) [Epi b] : IsIso b := by
  obtain ⟨K, i, d, ht⟩ := distinguished_cocone_triangle₁ b
  have : Mono i := Triangle.mono₁ _ ht (Triangle.mor₃_eq_zero_of_epi₂ _ ht (inferInstanceAs (Epi b)))
  have := isSplitMono_of_mono i
  have hk : Generated U K := fun P u z r s t =>
    r K A i (retraction i) (IsSplitMono.id i) (g P u z r s t)
  refine triangleTest U b i d ht (fun n => ?_) (detect hk)
  have := fin n
  exact IsArtinian.surjective_of_injective_endomorphism (Linear.leftComp R (U⟦n⟧) b)
    fun _ _ h => (cancel_epi b).mp h

/-- No modules on Hom in B and no colimit hypothesis on G. -/
theorem viaFibre {B D' : Type*} [Category B] [Category D'] {X : B}
    {e : B ⥤ D'} {c : D' ⥤ B} (a : e ⊣ c)
    (h : Nonempty ((e ⋙ c) ⋙ coyoneda.obj (op X) ≅ coyoneda.obj (op X)))
    {V : B ⥤ C} {G : C ⥤ B} (p : V ⊣ G) (R : Type*) [CommRing R] [Linear R C]
    {U : C} (g : Generated U (V.obj X))
    (fin : ∀ n : ℤ, IsArtinian R (V.obj X ⟶ U⟦n⟧)) (M : C) :
    Function.Bijective (e.map : (X ⟶ G.obj M) → _) := by
  obtain ⟨w, hw, eq⟩ := extract a h
  have : Epi (V.map w) := ⟨fun {Y} f f' he => (p.homEquiv _ _).injective
    ((cancel_epi w).mp (by rw [← p.homEquiv_naturality_left,
      ← p.homEquiv_naturality_left, he]))⟩
  have := fibre R g fin (V.map w)
  exact (eq _).2 (point p w M)
end

open scoped ZeroObject
abbrev V := ModuleCat.{0} ℚ
abbrev D := CochainComplex V ℤ
abbrev Q := ModuleCat.of ℚ ℚ
abbrev S := HomologicalComplex.single V (ComplexShape.up ℤ) 0
abbrev U : D := S.obj Q
abbrev L : D := U⟦(-2 : ℤ)⟧

theorem sign : (-𝟙 L : L ⟶ L) ≠ 𝟙 L := by
  intro h
  have e : (-𝟙 Q : Q ⟶ Q) = 𝟙 Q := S.map_injective
    ((shiftFunctor D (-2 : ℤ)).map_injective (by
      rw [S.map_neg, S.map_id, Functor.map_neg, CategoryTheory.Functor.map_id]
      exact h))
  have c := ConcreteCategory.congr_hom e (1 : ℚ)
  change (-1 : ℚ) = 1 at c
  exact (by decide : (-1 : ℚ) ≠ 1) c

theorem signed :
    (∀ n : ℤ, Function.Bijective (fun g : L ⟶ U⟦n⟧ => (-𝟙 L) ≫ g)) ∧
    IsIso (-𝟙 L) := by
  have h (n : ℤ) : Function.Bijective (fun g : L ⟶ U⟦n⟧ => (-𝟙 L) ≫ g) := by
    apply Function.Involutive.bijective
    intro g
    simp
  refine ⟨h, splitTest (fun n : ℤ => U⟦n⟧) (-𝟙 L) (-𝟙 L) (0 : (0 : D) ⟶ L) 0
    (by simp) ((isZero_zero _).eq_of_src _ _) (by simp) (by simp)
    (fun n => (h n).2) (fun _ => isZero_zero _)⟩

/-- A non-injective split epi invisible to a family of nonzero probes. -/
abbrev Streams := ModuleCat.of ℚ (ℕ → ℚ)
def drop : Streams ⟶ Streams := ModuleCat.ofHom
  { toFun := fun a n => a (n+1)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
def pad : Streams ⟶ Streams := ModuleCat.ofHom
  { toFun := fun a n => Nat.casesOn n 0 a
    map_add' := fun a b => by funext n; cases n <;> simp
    map_smul' := fun c a => by funext n; cases n <;> simp }

abbrev A := (Streams, L)
abbrev tests (n : ℤ) := ((0 : V), U⟦n⟧)
def bad : A ⟶ A := (drop, 𝟙 L)
def sec : A ⟶ A := (pad, 𝟙 L)

theorem invisible : sec ≫ bad = 𝟙 A ∧ ¬ IsIso bad ∧
    (∀ n : ℤ, Function.Bijective (fun f : A ⟶ tests n => bad ≫ f)) ∧
    ∃ g h : A ⟶ tests (-2), g ≠ h := by
  have es : sec ≫ bad = 𝟙 A := Prod.ext rfl (Category.id_comp _)
  refine ⟨es, ?_, ?_, ⟨(0, -𝟙 L), (0, 𝟙 L), fun eq => sign (congrArg Prod.snd eq)⟩⟩
  · intro hi
    have e : bad ≫ sec = 𝟙 A := (cancel_mono bad).mp (by rw [Category.assoc, es]; simp)
    have f : drop ≫ pad = 𝟙 Streams := congrArg Prod.fst e
    have c := congrFun (ConcreteCategory.congr_hom f (fun _ => (1 : ℚ))) 0
    exact zero_ne_one (α := ℚ) c
  · intro n
    have e : (fun f : A ⟶ tests n => bad ≫ f) = id :=
      funext fun f => Prod.ext ((isZero_zero V).eq_of_tgt _ _) (Category.id_comp _)
    rw [e]
    exact Function.bijective_id
end UnitCut
end
