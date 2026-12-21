/-
Adapted from Mathlib.CategoryTheory.Abelian.Projective.Resolution
(2022 Jujian Zhang; authors Markus Himmel, Kim Morrison, Jakob von Raumer,
Joël Riou), Apache 2.0. The recursion is generalized to a source which need
not be exact or augmented.
-/
import GLCIdealResolution

/-! Homotopy uniqueness of augmentation-compatible maps from an arbitrary
nonnegative termwise projective chain complex. -/
noncomputable section
universe v u
set_option autoImplicit false
set_option warningAsError true
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
namespace GLCProjectiveHomotopy

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An auxiliary definition for `nullLift`. -/
def nullLiftZero {Z : C} {P : ChainComplex C ℕ} [∀ n, Projective (P.X n)] {Q : ProjectiveResolution Z}
    (f : P ⟶ Q.complex) (comm : f ≫ Q.π = 0) : P.X 0 ⟶ Q.complex.X 1 :=
  Q.exact₀.liftFromProjective (f.f 0) (congr_fun (congr_arg HomologicalComplex.Hom.f comm) 0)

@[reassoc (attr := simp)]
lemma nullLiftZero_comp {Z : C} {P : ChainComplex C ℕ} [∀ n, Projective (P.X n)] {Q : ProjectiveResolution Z}
    (f : P ⟶ Q.complex) (comm : f ≫ Q.π = 0) :
    nullLiftZero f comm ≫ Q.complex.d 1 0 = f.f 0 :=
  Q.exact₀.liftFromProjective_comp  _ _

/-- An auxiliary definition for `nullLift`. -/
def nullLiftOne {Z : C} {P : ChainComplex C ℕ} [∀ n, Projective (P.X n)] {Q : ProjectiveResolution Z}
    (f : P ⟶ Q.complex) (comm : f ≫ Q.π = 0) :
    P.X 1 ⟶ Q.complex.X 2 :=
  (Q.exact_succ 0).liftFromProjective (f.f 1 - P.d 1 0 ≫ nullLiftZero f comm)
    (by rw [Preadditive.sub_comp, assoc, HomologicalComplex.Hom.comm,
              nullLiftZero_comp, sub_self])

@[reassoc (attr := simp)]
lemma nullLiftOne_comp {Z : C} {P : ChainComplex C ℕ} [∀ n, Projective (P.X n)] {Q : ProjectiveResolution Z}
    (f : P ⟶ Q.complex) (comm : f ≫ Q.π = 0) :
    nullLiftOne f comm ≫ Q.complex.d 2 1 =
      f.f 1 - P.d 1 0 ≫ nullLiftZero f comm :=
  (Q.exact_succ 0).liftFromProjective_comp _ _

/-- An auxiliary definition for `nullLift`. -/
def nullLiftSucc {Z : C} {P : ChainComplex C ℕ} [∀ n, Projective (P.X n)] {Q : ProjectiveResolution Z}
    (f : P ⟶ Q.complex) (n : ℕ) (g : P.X n ⟶ Q.complex.X (n + 1))
    (g' : P.X (n + 1) ⟶ Q.complex.X (n + 2))
    (w : f.f (n + 1) = P.d (n + 1) n ≫ g + g' ≫ Q.complex.d (n + 2) (n + 1)) :
    P.X (n + 2) ⟶ Q.complex.X (n + 3) :=
  (Q.exact_succ (n + 1)).liftFromProjective (f.f (n + 2) - P.d _ _ ≫ g') (by simp [w])

@[reassoc (attr := simp)]
lemma nullLiftSucc_comp {Z : C} {P : ChainComplex C ℕ} [∀ n, Projective (P.X n)] {Q : ProjectiveResolution Z}
    (f : P ⟶ Q.complex) (n : ℕ) (g : P.X n ⟶ Q.complex.X (n + 1))
    (g' : P.X (n + 1) ⟶ Q.complex.X (n + 2))
    (w : f.f (n + 1) = P.d (n + 1) n ≫ g + g' ≫ Q.complex.d (n + 2) (n + 1)) :
    nullLiftSucc f n g g' w ≫ Q.complex.d (n + 3) (n + 2) =
      f.f (n + 2) - P.d _ _ ≫ g' :=
  (Q.exact_succ (n+1)).liftFromProjective_comp  _ _

/-- Any lift of the zero morphism is homotopic to zero. -/
def nullLift {Z : C} {P : ChainComplex C ℕ} [∀ n, Projective (P.X n)] {Q : ProjectiveResolution Z}
    (f : P ⟶ Q.complex) (comm : f ≫ Q.π = 0) : Homotopy f 0 :=
  Homotopy.mkInductive _ (nullLiftZero f comm) (by simp )
    (nullLiftOne f comm) (by simp) fun n ⟨g, g', w⟩ =>
    ⟨nullLiftSucc f n g g' w, by simp⟩

/-- No resolution or exactness hypothesis on the source. -/
def compare {Z : C} {P : ChainComplex C ℕ} [∀ n, Projective (P.X n)]
    {Q : ProjectiveResolution Z} (f g : P ⟶ Q.complex)
    (h : f.f 0 ≫ Q.π.f 0 = g.f 0 ≫ Q.π.f 0) : Homotopy f g :=
  Homotopy.equivSubZero.invFun (nullLift (f-g) (by
    ext
    simpa [Preadditive.sub_comp] using sub_eq_zero.mpr h))

/-- Homotopic maps of zero-differential complexes coincide strictly. -/
theorem eq_of_zero_d {P Q : ChainComplex C ℕ} {f g : P ⟶ Q} (h : Homotopy f g)
    (hp : ∀ i j, P.d i j = 0) (hq : ∀ i j, Q.d i j = 0) : f = g := by
  ext i
  simpa [dNext, prevD, hp, hq] using h.comm i

variable {D : Type*} [Category D] [Preadditive D]

/-- Any additive reduction with zero source and target differentials makes
the compared lifts equal, not only homotopic. -/
theorem map_eq {Z : C} {P : ChainComplex C ℕ} [∀ n, Projective (P.X n)]
    {Q : ProjectiveResolution Z} (f g : P ⟶ Q.complex)
    (h : f.f 0 ≫ Q.π.f 0 = g.f 0 ≫ Q.π.f 0)
    (F : C ⥤ D) [F.Additive]
    (hp : ∀ i j, F.map (P.d i j) = 0)
    (hq : ∀ i j, F.map (Q.complex.d i j) = 0) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map g := by
  ext i
  have hh := F.mapHomotopy (compare f g h)
  simpa [dNext, prevD, hp, hq] using hh.comm i

/-- For a chain complex over the natural numbers it suffices to check adjacent
differentials. This form is convenient for residue tensor functors. -/
theorem map_eq_succ {Z : C} {P : ChainComplex C ℕ} [∀ n, Projective (P.X n)]
    {Q : ProjectiveResolution Z} (f g : P ⟶ Q.complex)
    (h : f.f 0 ≫ Q.π.f 0 = g.f 0 ≫ Q.π.f 0)
    (F : C ⥤ D) [F.Additive]
    (hp : ∀ i, F.map (P.d (i+1) i) = 0)
    (hq : ∀ i, F.map (Q.complex.d (i+1) i) = 0) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map g := by
  apply map_eq f g h F
  · intro i j
    by_cases e : i = j+1
    · subst i; exact hp j
    · rw [P.shape i j (by simpa [eq_comm] using e), F.map_zero]
  · intro i j
    by_cases e : i = j+1
    · subst i; exact hq j
    · rw [Q.complex.shape i j (by simpa [eq_comm] using e), F.map_zero]

end GLCProjectiveHomotopy

namespace GLCProjectiveHomotopy.Regression
open GLCSpectral.LaurentUnit.Derived
open GLCIdealResolution
open scoped ZeroObject

/-- Zero differential in degrees 1 and 0: the source has positive homology. -/
abbrev source := two (0 : ℚ →ₗ[ℚ] ℚ)

theorem source_projective (n : ℕ) : Projective (source.X n) := by
  have a : Projective (ModuleCat.of ℚ ℚ) := IsProjective.iff_projective.mp inferInstance
  rcases n with _|_|n
  · exact a
  · exact a
  · exact (isZero_zero _).projective

local instance sourceProjectiveInstance : ∀ n, Projective (source.X n) := source_projective

theorem source_not_exact : ¬ source.ExactAt 1 := by
  intro h
  have h' := (HomologicalComplex.exactAt_iff' source 2 1 0 (by simp) (by simp)).mp h
  have hm := (ShortComplex.exact_iff_mono _ (higher (0 : ℚ →ₗ[ℚ] ℚ) 0)).mp h'
  have hm' : Mono (ModuleCat.ofHom (0 : ℚ →ₗ[ℚ] ℚ)) := by
    rw [← first]
    exact hm
  have hi := (ModuleCat.mono_iff_injective _).mp hm'
  exact one_ne_zero (hi (show (0 : ℚ →ₗ[ℚ] ℚ) 1 = 0 from rfl))

/-- A nonzero chain map from the non-resolution source to the contractible
two-term resolution of the zero ideal. -/
def nonzeroMap : source ⟶ bottomResolution.complex :=
  ChainComplex.ofHom (terms ℚ) (arrow 0) (fun _ => zero_comp)
    (terms ℚ) (arrow LinearMap.id) (fun _ => zero_comp) (fun n => match n with
    | 0 => 𝟙 (ModuleCat.of ℚ ℚ)
    | _+1 => 0) (by
      intro n
      cases n <;> simp [arrow]
      rfl)

theorem augmentation_equal :
    nonzeroMap.f 0 ≫ bottomResolution.π.f 0 =
      (0 : source ⟶ bottomResolution.complex).f 0 ≫ bottomResolution.π.f 0 := by
  apply (show IsZero (ModuleCat.of ℚ (⊥ : Ideal ℚ)) from
    ModuleCat.isZero_of_subsingleton _).eq_of_tgt

def comparison : Homotopy nonzeroMap 0 :=
  compare nonzeroMap 0 augmentation_equal

theorem nonzeroMap_ne_zero : nonzeroMap ≠ 0 := by
  intro h
  have e := congrArg (fun f : source ⟶ bottomResolution.complex => f.f 0) h
  have e' : (𝟙 (ModuleCat.of ℚ ℚ)) = 0 := by simpa [nonzeroMap] using e
  exact one_ne_zero (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e') 1)

theorem homotopy_nonzero : comparison.hom 0 1 ≠ 0 := by
  intro h
  have e := comparison.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, h, zero_comp] at e
  have eq : nonzeroMap.f 0 = 0 := by
    simpa using e
  have eq' : (𝟙 (ModuleCat.of ℚ ℚ)) = 0 := by simpa [nonzeroMap] using eq
  exact one_ne_zero (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom eq') 1)

end GLCProjectiveHomotopy.Regression
