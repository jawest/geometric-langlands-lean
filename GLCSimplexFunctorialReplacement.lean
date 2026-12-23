import GLCCosimplicialPointwiseTotal
import GLCCosimplicialResolutionBicomplex
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import GLCCosimplicialRightDerivedLimit
import GLCSimplexCofreeEffacement
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.QuasiIso
import GLCAmitsurTotal

open CategoryTheory CategoryTheory.Limits Simplicial
open GLCCosimplicialResolutionBicomplex
noncomputable section
universe u
namespace GLCFirstQuadrantMapTotalEval
variable (A : Type u) [CommRing A]
local notation "up" => ComplexShape.up ℕ
abbrev coeff (A : Type u) [CommRing A] := SimplexCategory ⥤ ModuleCat.{u} A
attribute [local instance] GLCAmitsurTotal.upNatSigns
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option autoImplicit false

def evalDouble (p : ℕ) :
    HomologicalComplex₂ (coeff A) up up ⥤ HomologicalComplex₂ (ModuleCat.{u} A) up up :=
  (((valueAt (R := A) p).mapHomologicalComplex up).mapHomologicalComplex up)

variable (p : ℕ) (D : HomologicalComplex₂ (coeff A) up up)

def evalAtTotalIndex (n : ℕ) :
    (((evalDouble A p).obj D).total up).X n ≅
      (valueAt (R := A) p).obj ((D.total up).X n) := by
  let F := valueAt (R := A) p
  let f := D.toGradedObject.mapObjFun (ComplexShape.π up up up) n
  exact (PreservesCoproduct.iso F f).symm

@[reassoc]
theorem compareTerm_ι (i j n : ℕ) (h : i+j=n) :
    ((evalDouble A p).obj D).ιTotal up i j n h ≫ (evalAtTotalIndex A p D n).hom =
      (valueAt (R := A) p).map (D.ιTotal up i j n h) := by
  exact ι_comp_sigmaComparison (valueAt (R := A) p)
    (D.toGradedObject.mapObjFun (ComplexShape.π up up up) n) ⟨(i,j),h⟩

theorem from_ι {E : Type*} [Category E] [Preadditive E]
    (K : HomologicalComplex₂ E up up) [K.HasTotal up] (i j : ℕ) :
    K.ιTotal up i j (i+j) rfl ≫ (K.total up).d (i+j) (i+j+1) =
      (K.d i (i+1)).f j ≫ K.ιTotal up (i+1) j (i+j+1) (by change i+1+j=i+j+1; omega) +
      ((-1 : ℤˣ)^i) • ((K.X i).d j (j+1) ≫ K.ιTotal up i (j+1) (i+j+1) rfl) := by
  change _ ≫ (K.D₁ up (i+j) (i+j+1) + K.D₂ up (i+j) (i+j+1)) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (show (up).Rel i (i+1) from rfl) j _
      (by change i+1+j=i+j+1; omega),
    HomologicalComplex₂.d₂_eq K up i
      (show (up).Rel j (j+1) from rfl) (i+j+1) (by change i+(j+1)=i+j+1; omega)]
  change (1 : ℤˣ) • _ + ((-1 : ℤˣ)^i) • _ = _
  rw [one_smul]

def totalEvalIso :
    ((evalDouble A p).obj D).total up ≅
      ((valueAt (R := A) p).mapHomologicalComplex up).obj (D.total up) :=
  HomologicalComplex.Hom.isoOfComponents (evalAtTotalIndex A p D) (by
    intro n m h
    change n+1=m at h
    subst m
    let E := (evalDouble A p).obj D
    let F := valueAt (R := A) p
    apply E.toGradedObject.mapObj_ext (ComplexShape.π up up up)
    rintro ⟨i,j⟩ h
    change i+j=n at h
    subst n
    change E.ιTotal up i j (i+j) rfl ≫
        (evalAtTotalIndex A p D (i+j)).hom ≫ F.map ((D.total up).d (i+j) (i+j+1)) =
      E.ιTotal up i j (i+j) rfl ≫
        (E.total up).d (i+j) (i+j+1) ≫ (evalAtTotalIndex A p D (i+j+1)).hom
    rw [compareTerm_ι_assoc, ← F.map_comp, from_ι,
      ← Category.assoc _ ((E.total up).d _ _), from_ι]
    simp only [Functor.map_add, Units.smul_def, Functor.map_zsmul, Functor.map_comp,
      Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc]
    have hh := compareTerm_ι A p D (i+1) j (i+j+1) (by omega)
    have hv := compareTerm_ι A p D i (j+1) (i+j+1) rfl
    change E.ιTotal up (i+1) j (i+j+1) _ ≫ (evalAtTotalIndex A p D (i+j+1)).hom = _ at hh
    change E.ιTotal up i (j+1) (i+j+1) _ ≫ (evalAtTotalIndex A p D (i+j+1)).hom = _ at hv
    rw [hh,hv]
    rfl)

end GLCFirstQuadrantMapTotalEval


/-! Functorial cofree effacement and its cokernel for cosimplicial modules. -/
open CategoryTheory CategoryTheory.Limits Simplicial

namespace GLCSimplexFunctorialEffacement
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

variable (A : Type u) [CommRing A]
abbrev Coeff := SimplexCategory ⥤ ModuleCat.{u} A
local notation "C" => Coeff A
open GLCSimplexCofreeCochains

/-- Cofree on the evaluations, with coefficientwise postcomposition. -/
def T : C ⥤ C where
  obj X := family (fun Δ => X.obj Δ)
  map f :=
    { app := fun _ => ModuleCat.ofHom {
        toFun := fun x Δ a => f.app Δ (x Δ a)
        map_add' := fun x y => by funext Δ a; exact map_add (f.app Δ).hom _ _
        map_smul' := fun r x => by funext Δ a; exact map_smul (f.app Δ).hom _ _ }
      naturality := fun _ _ _ => rfl }
  map_id X := by
    apply NatTrans.ext
    funext Θ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  map_comp f g := by
    apply NatTrans.ext
    funext Θ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- The effacement unit is natural in the whole cosimplicial diagram. -/
def η : 𝟭 C ⟶ T A where
  app := efface
  naturality := by
    intro X Y f
    apply NatTrans.ext
    funext Θ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext Δ a
    exact (CategoryTheory.congr_fun (f.naturality a) x).symm

theorem eta_mono (X : C) : Mono ((η A).app X) :=
  efface_mono X

/-- Next cokernel in the functorial cofree resolution. -/
def Q : C ⥤ C where
  obj X := cokernel ((η A).app X)
  map {X Y} f := cokernel.desc _ ((T A).map f ≫ cokernel.π ((η A).app Y)) (by
    rw [← Category.assoc, ← (η A).naturality f, Category.assoc, cokernel.condition, comp_zero])
  map_id X := by
    apply (cancel_epi (cokernel.π ((η A).app X))).mp
    rw [cokernel.π_desc, (T A).map_id, Category.id_comp, Category.comp_id]
  map_comp {X Y Z} f g := by
    apply (cancel_epi (cokernel.π ((η A).app X))).mp
    simp only [cokernel.π_desc_assoc, cokernel.π_desc, Functor.map_comp, Category.assoc]

/-- The cokernel projections form a natural transformation. -/
def π : T A ⟶ Q A where
  app X := cokernel.π ((η A).app X)
  naturality := fun _ _ _ => (cokernel.π_desc _ _ _).symm

theorem eta_pi (X : C) : (η A).app X ≫ (π A).app X = 0 :=
  cokernel.condition _

/-- Successive cokernels of the canonical cofree effacement. -/
def iter : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n+1 => iter n ⋙ Q A

abbrev term (n : ℕ) (X : C) : C :=
  (T A).obj ((iter A n).obj X)

def step (n : ℕ) (X : C) : term A n X ⟶ term A (n+1) X :=
  (π A).app ((iter A n).obj X) ≫ (η A).app ((iter A (n+1)).obj X)

theorem step_sq (n : ℕ) (X : C) : step A n X ≫ step A (n+1) X = 0 := by
  dsimp only [step]
  rw [Category.assoc, ← Category.assoc ((η A).app ((iter A (n+1)).obj X)),
    eta_pi, zero_comp, comp_zero]

/-- The actual cochain resolution by cofree families. -/
def resolution (X : C) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => term A n X) (fun n => step A n X) (fun n => step_sq A n X)

theorem step_natural {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    (T A).map ((iter A n).map f) ≫ step A n Y =
      step A n X ≫ (T A).map ((iter A (n+1)).map f) := by
  dsimp only [step]
  rw [← Category.assoc, (π A).naturality, Category.assoc]
  have h := (η A).naturality ((iter A (n+1)).map f)
  change (Q A).map ((iter A n).map f) ≫ (η A).app ((iter A (n+1)).obj Y) =
    (η A).app ((iter A (n+1)).obj X) ≫ (T A).map ((iter A (n+1)).map f) at h
  rw [h, Category.assoc]

def resolutionFunctor : C ⥤ CochainComplex C ℕ where
  obj := resolution A
  map f := CochainComplex.ofHom _ _ _ _ _ _ (fun n => (T A).map ((iter A n).map f))
    (step_natural A f)
  map_id X := by
    apply HomologicalComplex.hom_ext
    intro n
    change (T A).map ((iter A n).map (𝟙 X)) = 𝟙 (term A n X)
    rw [(iter A n).map_id, (T A).map_id]
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    simp only [CochainComplex.ofHom_f, Functor.map_comp, HomologicalComplex.comp_f]

/-- Positive resolution degrees are exact, by factoring adjacent
differentials through the cokernels and cofree monomorphisms. -/
theorem resolution_exact_succ (X : C) (n : ℕ) : (resolution A X).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2)
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)]
  let Y := (iter A (n+1)).obj X
  let Z := (iter A (n+2)).obj X
  haveI : Mono ((η A).app Z) := eta_mono A Z
  haveI : Epi ((π A).app ((iter A n).obj X)) :=
    inferInstanceAs (Epi (cokernel.π ((η A).app ((iter A n).obj X))))
  let S₁ := ShortComplex.mk ((η A).app Y) ((π A).app Y) (eta_pi A Y)
  let S₂ := ShortComplex.mk (step A n X) ((π A).app Y)
    (by unfold step; rw [Category.assoc, eta_pi, comp_zero])
  let S₃ := ShortComplex.mk (step A n X) (step A (n+1) X) (step_sq A n X)
  let p : S₂ ⟶ S₁ := { τ₁ := (π A).app ((iter A n).obj X)
                       τ₂ := 𝟙 _
                       τ₃ := 𝟙 _
                       comm₁₂ := by simp [S₁, S₂, step, Y]
                       comm₂₃ := by simp [S₁, S₂] }
  let j : S₂ ⟶ S₃ := { τ₁ := 𝟙 _
                       τ₂ := 𝟙 _
                       τ₃ := (η A).app Z
                       comm₁₂ := by simp [S₂, S₃]
                       comm₂₃ := by simp [S₂, S₃, step, Y, Z] }
  haveI : Epi p.τ₁ := inferInstanceAs (Epi ((π A).app ((iter A n).obj X)))
  haveI : IsIso p.τ₂ := inferInstanceAs (IsIso (𝟙 S₂.X₂))
  haveI : Mono p.τ₃ := inferInstanceAs (Mono (𝟙 S₂.X₃))
  haveI : Epi j.τ₁ := inferInstanceAs (Epi (𝟙 S₂.X₁))
  haveI : IsIso j.τ₂ := inferInstanceAs (IsIso (𝟙 S₂.X₂))
  haveI : Mono j.τ₃ := inferInstanceAs (Mono ((η A).app Z))
  have h₁ : S₁.Exact := ShortComplex.exact_cokernel ((η A).app Y)
  have h₃ := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono j).1
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono p).2 h₁)
  have h₁d : (resolution A X).d n (n+1) = step A n X := CochainComplex.of_d _ _ _ _
  have h₂d : (resolution A X).d (n+1) (n+2) = step A (n+1) X := CochainComplex.of_d _ _ _ _
  simpa only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', h₁d, h₂d, S₃] using h₃

theorem eta_d_zero (X : C) : (η A).app X ≫ (resolution A X).d 0 1 = 0 := by
  have h : (resolution A X).d 0 (0+1) = step A 0 X := CochainComplex.of_d _ _ _ _
  rw [h]
  unfold step
  change (η A).app ((iter A 0).obj X) ≫
    ((π A).app ((iter A 0).obj X) ≫ (η A).app ((iter A 1).obj X)) = 0
  rw [← Category.assoc, eta_pi, zero_comp]

/-- The canonical augmentation from a diagram in degree zero. -/
def augment (X : C) : (CochainComplex.single₀ C).obj X ⟶ resolution A X :=
  (CochainComplex.fromSingle₀Equiv (resolution A X) X).symm
    ⟨(η A).app X, eta_d_zero A X⟩

theorem augment_f_zero (X : C) : (augment A X).f 0 = (η A).app X :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

def augmentNat : CochainComplex.single₀ C ⟶ resolutionFunctor A where
  app := augment A
  naturality := by
    intro X Y f
    apply (CochainComplex.fromSingle₀Equiv (resolution A Y) X).injective
    apply Subtype.ext
    change ((CochainComplex.single₀ C).map f).f 0 ≫ (augment A Y).f 0 =
      (augment A X).f 0 ≫ ((resolutionFunctor A).map f).f 0
    rw [CochainComplex.single₀_map_f_zero, augment_f_zero, augment_f_zero]
    exact (η A).naturality f

theorem term_positive_exact (X : C) (n p : ℕ) :
    (AlgebraicTopology.AlternatingCofaceMapComplex.obj (term A n X)).ExactAt (p+1) :=
  family_exact_succ (fun Δ => ((iter A n).obj X).obj Δ) p

/-- The augmentation is the actual kernel of the first differential. -/
def augmentIsKernel (X : C) :
    IsLimit (KernelFork.ofι ((η A).app X) (eta_d_zero A X)) := by
  let S := ShortComplex.mk ((η A).app X) ((π A).app X) (eta_pi A X)
  let S' := ShortComplex.mk ((η A).app X) ((resolution A X).d 0 1) (eta_d_zero A X)
  have h : (resolution A X).d 0 1 = step A 0 X := CochainComplex.of_d _ _ _ _
  let φ : S ⟶ S' :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := (η A).app ((iter A 1).obj X)
      comm₁₂ := by simp [S, S']
      comm₂₃ := by
        change (π A).app X ≫ (η A).app ((iter A 1).obj X) =
          𝟙 (term A 0 X) ≫ (resolution A X).d 0 1
        rw [Category.id_comp, h]
        rfl }
  haveI : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 S.X₁))
  haveI : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 S.X₂))
  haveI : Mono φ.τ₃ := eta_mono A ((iter A 1).obj X)
  haveI : Mono S'.f := eta_mono A X
  have hS : S.Exact := ShortComplex.exact_cokernel ((η A).app X)
  exact ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 hS).fIsKernel

/-- The canonical resolution is genuinely quasi-isomorphic to its source. -/
theorem augmentQuasiIso (X : C) : QuasiIso (augment A X) := by
  constructor
  intro n
  cases n with
  | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · change (ShortComplex.mk ((augment A X).f 0) ((resolution A X).d 0 1) _).Exact ∧
          Mono ((augment A X).f 0)
        simpa only [augment_f_zero] using
          And.intro (ShortComplex.exact_of_f_is_kernel _ (augmentIsKernel A X)) (eta_mono A X)
      all_goals rfl
  | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact resolution_exact_succ A X n
      · exact CochainComplex.exactAt_succ_single_obj X n

/-- Cofree replacement is additive in the coefficient maps. -/
instance tAdditive : (T A).Additive where
  map_add := by
    intro X Y f g
    apply NatTrans.ext
    funext Θ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

theorem q_map_read {X Y : C} (f : X ⟶ Y) :
    (π A).app X ≫ (Q A).map f = (T A).map f ≫ (π A).app Y :=
  ((π A).naturality f).symm

/-- The actual cokernel functor is additive, by cancellation of its projections. -/
instance qAdditive : (Q A).Additive where
  map_add := by
    intro X Y f g
    apply (cancel_epi (cokernel.π ((η A).app X))).mp
    change (π A).app X ≫ (Q A).map (f + g) =
      (π A).app X ≫ ((Q A).map f + (Q A).map g)
    simp only [Preadditive.comp_add, q_map_read, Functor.map_add, Preadditive.add_comp]

instance iterAdditive (n : ℕ) : (iter A n).Additive := by
  induction n with
  | zero => exact inferInstanceAs (𝟭 C).Additive
  | succ n ih =>
      letI : (iter A n).Additive := ih
      exact inferInstanceAs (iter A n ⋙ Q A).Additive

/-- The functorial resolution sends sums to sums in every chain degree. -/
instance resolutionAdditive : (resolutionFunctor A).Additive where
  map_add := by
    intro X Y f g
    apply HomologicalComplex.hom_ext
    intro n
    change (T A).map ((iter A n).map (f + g)) =
      (T A).map ((iter A n).map f) + (T A).map ((iter A n).map g)
    rw [Functor.map_add, Functor.map_add]

local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns

/-- Apply the cofree resolution to each term of the input complex. -/
def doubleFunctor : CochainComplex C ℕ ⥤ HomologicalComplex₂ C up up :=
  (resolutionFunctor A).mapHomologicalComplex up

/-- The target of the replacement, without imposing any unbounded totalization. -/
def totalReplacement : CochainComplex C ℕ ⥤ CochainComplex C ℕ :=
  doubleFunctor A ⋙ HomologicalComplex₂.totalFunctor C up up up

/-- Resolution-degree q in column p is the q-th cofree term of the input in degree p. -/
theorem double_bidegree (K : CochainComplex C ℕ) (p q : ℕ) :
    (((doubleFunctor A).obj K).X p).X q = term A q (K.X p) := rfl

theorem double_vertical (K : CochainComplex C ℕ) (p q : ℕ) :
    (((doubleFunctor A).obj K).X p).d q (q+1) = step A q (K.X p) :=
  CochainComplex.of_d (fun n => term A n (K.X p)) (fun n => step A n (K.X p))
    (fun n => step_sq A n (K.X p)) q

theorem double_horizontal (K : CochainComplex C ℕ) (p q : ℕ) :
    (((doubleFunctor A).obj K).d p (p+1)).f q =
      (T A).map ((iter A q).map (K.d p (p+1))) := rfl

/-- The resolution and input differentials carry the actual Mathlib total signs. -/
theorem double_total_d_read (K : CochainComplex C ℕ) (p q : ℕ) :
    ((doubleFunctor A).obj K).ιTotal up p q (p+q) rfl ≫
      ((totalReplacement A).obj K).d (p+q) (p+q+1) =
    (T A).map ((iter A q).map (K.d p (p+1))) ≫
      ((doubleFunctor A).obj K).ιTotal up (p+1) q (p+q+1) (by change p+1+q=p+q+1; omega) +
    ((-1 : ℤˣ)^p) • (step A q (K.X p) ≫
      ((doubleFunctor A).obj K).ιTotal up p (q+1) (p+q+1) rfl) := by
  change _ ≫ (((doubleFunctor A).obj K).D₁ up (p+q) (p+q+1) +
    ((doubleFunctor A).obj K).D₂ up (p+q) (p+q+1)) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (show (up).Rel p (p+1) from rfl) q _
      (by change p+1+q=p+q+1; omega),
    HomologicalComplex₂.d₂_eq ((doubleFunctor A).obj K) up p
      (show (up).Rel q (q+1) from rfl) (p+q+1) (by change p+(q+1)=p+q+1; omega),
    double_horizontal, double_vertical]
  change (1 : ℤˣ) • _ + ((-1 : ℤˣ)^p) • _ = _
  rw [one_smul]

open GLCCosimplicialResolutionBicomplex
open GLCCosimplicialResolutionLimitComparison GLCCosimplicialRightDerivedLimit

local instance : EnoughInjectives C := GLCSimplexCofreeCochains.enoughInjectives
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The indexing fiber in the actual total is finite, degree by degree. -/
theorem totalIndexFinite (n : ℕ) :
    Finite ((ComplexShape.π up up up) ⁻¹' ({n} : Set ℕ)) := by
  let f : ((ComplexShape.π up up up) ⁻¹' ({n} : Set ℕ)) → Fin (n+1) := fun i =>
    ⟨i.val.1, by
      have hi := i.property
      change i.val.1 + i.val.2 = n at hi
      omega⟩
  apply Finite.of_injective f
  intro i j h
  have h₁ : i.val.1 = j.val.1 := congrArg Fin.val h
  have hi := i.property
  have hj := j.property
  change i.val.1 + i.val.2 = n at hi
  change j.val.1 + j.val.2 = n at hj
  exact Subtype.ext (Prod.ext h₁ (by omega))

/-- Every term of the actual signed replacement is acyclic for positive right-derived limits. -/
theorem totalReplacement_rightDerived_isZero (K : CochainComplex C ℕ) (n p : ℕ) :
    IsZero (((cosimplicialLim (R := A)).rightDerived (p+1)).obj
      (((totalReplacement A).obj K).X n)) := by
  classical
  letI := totalIndexFinite n
  letI : Fintype ((ComplexShape.π up up up) ⁻¹' ({n} : Set ℕ)) := Fintype.ofFinite _
  let D := (doubleFunctor A).obj K
  let f : ((ComplexShape.π up up up) ⁻¹' ({n} : Set ℕ)) → C :=
    fun i => (D.X i.val.1).X i.val.2
  let F : C ⥤ ModuleCat.{u} A := alternating (R := A) ⋙ H (R := A) (p+1)
  letI : F.Additive := inferInstanceAs ((alternating (R := A) ⋙ H (R := A) (p+1))).Additive
  have hf (i : _) : IsZero (F.obj (f i)) := by
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
      (term_positive_exact A (K.X i.val.1) i.val.2 p)
  have hz : IsZero (⨁ fun i => F.obj (f i)) := by
    apply (IsZero.iff_id_eq_zero _).2
    apply biproduct.hom_ext
    intro i
    exact (hf i).eq_of_tgt _ _
  let e : F.obj (∐ f) ≅ ⨁ fun i => F.obj (f i) :=
    (F.mapIso (biproduct.isoCoproduct f).symm) ≪≫ F.mapBiproduct f
  let r : ((cosimplicialLim (R := A)).rightDerived (p+1)).obj
      (((totalReplacement A).obj K).X n) ≅ F.obj (∐ f) :=
    (rightDerivedLimitNatIso (R := A) (p+1)).app _
  exact hz.of_iso (r ≪≫ e)


/-- The actual augmentation from the input to its signed total replacement. -/
def totalAugment (K : CochainComplex C ℕ) :
    K ⟶ (totalReplacement A).obj K where
  f n := (η A).app (K.X n) ≫ ((doubleFunctor A).obj K).ιTotal up n 0 n rfl
  comm' n m h := by
    change n+1=m at h
    subst m
    rw [Category.assoc]
    have hread := double_total_d_read A K n 0
    change ((doubleFunctor A).obj K).ιTotal up n 0 n rfl ≫
      ((totalReplacement A).obj K).d n (n+1) =
      (T A).map ((iter A 0).map (K.d n (n+1))) ≫
        ((doubleFunctor A).obj K).ιTotal up (n+1) 0 (n+1) rfl +
      ((-1 : ℤˣ)^n) • (step A 0 (K.X n) ≫
        ((doubleFunctor A).obj K).ιTotal up n 1 (n+1) rfl) at hread
    rw [hread, Preadditive.comp_add, Units.smul_def, Preadditive.comp_zsmul]
    change (η A).app (K.X n) ≫ ((T A).map (K.d n (n+1)) ≫ _) +
      (↑((-1 : ℤˣ)^n) : ℤ) • ((η A).app (K.X n) ≫ (step A 0 (K.X n) ≫ _)) = _
    have hzero : (η A).app (K.X n) ≫ step A 0 (K.X n) = 0 := by
      change (η A).app (K.X n) ≫
        ((π A).app (K.X n) ≫ (η A).app ((iter A 1).obj (K.X n))) = 0
      rw [← Category.assoc, eta_pi, zero_comp]
    have hn := (η A).naturality (K.d n (n+1))
    change K.d n (n+1) ≫ (η A).app (K.X (n+1)) =
      (η A).app (K.X n) ≫ (T A).map (K.d n (n+1)) at hn
    rw [← Category.assoc _ (step A 0 _), hzero, zero_comp, smul_zero, add_zero,
      ← Category.assoc, ← hn, Category.assoc]

@[simp] theorem totalAugment_f (K : CochainComplex C ℕ) (n : ℕ) :
    (totalAugment A K).f n =
      (η A).app (K.X n) ≫ ((doubleFunctor A).obj K).ιTotal up n 0 n rfl := rfl

/-- The augmentation respects actual maps of input complexes. -/
def totalAugmentNat : 𝟭 (CochainComplex C ℕ) ⟶ totalReplacement A where
  app := totalAugment A
  naturality {K L} f := by
    apply HomologicalComplex.hom_ext
    intro n
    change f.f n ≫ (totalAugment A L).f n =
      (totalAugment A K).f n ≫ (HomologicalComplex₂.total.map ((doubleFunctor A).map f) up).f n
    rw [totalAugment_f, totalAugment_f, Category.assoc, HomologicalComplex₂.ιTotal_map]
    change f.f n ≫ ((η A).app (L.X n) ≫ _) =
      (η A).app (K.X n) ≫ ((T A).map (f.f n) ≫ _)
    have hn := (η A).naturality (f.f n)
    change f.f n ≫ (η A).app (L.X n) = (η A).app (K.X n) ≫ (T A).map (f.f n) at hn
    rw [← Category.assoc, hn, Category.assoc]


end
end GLCSimplexFunctorialEffacement




namespace GLCSimplexFunctorialEffacement
open CategoryTheory CategoryTheory.Limits
open GLCCosimplicialResolutionBicomplex GLCFirstQuadrantMapTotalEval
open GLCCosimplicialPointwiseTotal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option warningAsError true
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "up" => ComplexShape.up ℕ
variable (A : Type u) [CommRing A]
local notation "C" => Coeff A

def evaluatedBottom (K : CochainComplex C ℕ) (p : ℕ) :
    GLCFirstQuadrantBottom.Bottom (((evalDouble A p).obj ((doubleFunctor A).obj K)))
      ((evaluate (R := A) p).obj K) where
  ι n := (valueAt (R := A) p).map ((η A).app (K.X n))
  closed n := by
    change (valueAt (R := A) p).map ((η A).app (K.X n)) ≫
      (valueAt (R := A) p).map ((resolution A (K.X n)).d 0 1) = 0
    rw [← Functor.map_comp, eta_d_zero, Functor.map_zero]
  universal n := by
    exact isLimitForkMapOfIsLimit' (valueAt (R := A) p) (eta_d_zero A (K.X n))
      (augmentIsKernel A (K.X n))
  comm n := by
    have hn := (η A).naturality (K.d n (n+1))
    change K.d n (n+1) ≫ (η A).app (K.X (n+1)) =
      (η A).app (K.X n) ≫ (T A).map (K.d n (n+1)) at hn
    change (valueAt (R := A) p).map ((η A).app (K.X n)) ≫
      (valueAt (R := A) p).map ((T A).map (K.d n (n+1))) =
      (valueAt (R := A) p).map (K.d n (n+1)) ≫
      (valueAt (R := A) p).map ((η A).app (K.X (n+1)))
    rw [← Functor.map_comp, ← Functor.map_comp, hn]

theorem evaluated_columns_exact (K : CochainComplex C ℕ) (p n q : ℕ) :
    (((evalDouble A p).obj ((doubleFunctor A).obj K)).X n).ExactAt (q+1) := by
  apply (HomologicalComplex.exactAt_iff' _ q (q+1) (q+2)
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)).2
  have h := (HomologicalComplex.exactAt_iff' (resolution A (K.X n)) q (q+1) (q+2)
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)).1
      (resolution_exact_succ A (K.X n) q)
  exact h.map_of_preservesLeftHomologyOf (valueAt (R := A) p)

/-- At each simplex, the augmentation is the bottom comparison followed by the
isomorphism commuting evaluation with the actual signed total. -/
theorem evaluatedAugment_eq (K : CochainComplex C ℕ) (p : ℕ) :
    (evaluate (R := A) p).map (totalAugment A K) =
      GLCFirstQuadrantBottom.bottomMap (evaluatedBottom A K p) ≫
        (totalEvalIso A p ((doubleFunctor A).obj K)).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  change (valueAt (R := A) p).map
    ((η A).app (K.X n) ≫ ((doubleFunctor A).obj K).ιTotal up n 0 n rfl) =
    ((valueAt (R := A) p).map ((η A).app (K.X n)) ≫
      ((evalDouble A p).obj ((doubleFunctor A).obj K)).ιTotal up n 0 n rfl) ≫
       (evalAtTotalIndex A p ((doubleFunctor A).obj K) n).hom
  rw [Category.assoc, compareTerm_ι, Functor.map_comp]

theorem evaluatedAugment_quasiIso (K : CochainComplex C ℕ) (p : ℕ) :
    QuasiIso ((evaluate (R := A) p).map (totalAugment A K)) := by
  rw [evaluatedAugment_eq]
  letI := GLCFirstQuadrantBottom.bottomMap_quasiIso (evaluatedBottom A K p)
    (evaluated_columns_exact A K p)
  infer_instance

/-- The augmentation is a quasi-isomorphism on the signed alternating-coface
total. This is a comparison for strict nonnegative diagrams. -/
theorem totalAugment_coface_quasiIso (K : CochainComplex C ℕ) :
    QuasiIso (totalMap (totalAugment A K)) :=
  totalMap_quasiIso _ (evaluatedAugment_quasiIso A K)

end
end GLCSimplexFunctorialEffacement
