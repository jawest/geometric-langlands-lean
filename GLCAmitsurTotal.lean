import GLCAmitsurAllDegrees
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-! The actual augmented bicomplex and its signed finite-diagonal total.
The proof is intended for nonnegative cochain complexes first. -/
open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory
open scoped TensorProduct
namespace GLCAmitsurTotal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open GLCAmitsurAllDegrees
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {M N : ModuleCat.{u} A}

theorem termMap_add (f g : M ⟶ N) (p : ℕ) :
    termMap A B (f+g) p = termMap A B f p + termMap A B g p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    apply TensorProduct.ext'
    intro b x
    change b ⊗ₜ[A] termMap A B (f+g) p x =
      b ⊗ₜ[A] termMap A B f p x + b ⊗ₜ[A] termMap A B g p x
    rw [ih, LinearMap.add_apply, TensorProduct.tmul_add]

instance row_additive : (rowFunctor A B).Additive where
  map_add := by
    intro M N f g
    apply HomologicalComplex.hom_ext
    intro p
    exact ModuleCat.hom_ext (termMap_add A B f g p)

variable (C : CochainComplex (ModuleCat.{u} A) ℕ)
local notation "up" => ComplexShape.up ℕ

/-- The pinned library has down ℕ and up ℤ signs; this is the corresponding up ℕ instance. -/
local instance upNatSigns : ComplexShape.TensorSigns (ComplexShape.up ℕ) where
  ε' := MonoidHom.mk' (fun (i : ℕ) => (-1 : ℤˣ)^i) (pow_add (-1 : ℤˣ))
  rel_add p q r (hpq : p+1=q) := by dsimp; omega
  add_rel p q r (hpq : p+1=q) := by dsimp; omega
  ε'_succ := by
    rintro p _ rfl
    dsimp
    rw [pow_succ']
    simp
/-- First apply the row functor to the given complex, then flip the
bicomplex so horizontal p indexes the augmented Amitsur degree. -/
def bicomplex : HomologicalComplex₂ (ModuleCat.{u} A) up up :=
  HomologicalComplex₂.flip (((rowFunctor A B).mapHomologicalComplex up).obj C)

abbrev total := (bicomplex A B C).total up

theorem bidegree (p q : ℕ) :
    ((bicomplex A B C).X p).X q = term A B (C.X q) p := rfl

theorem horizontal (p q : ℕ) :
    ((bicomplex A B C).d p (p+1)).f q =
      ModuleCat.ofHom (δ A B (C.X q) p) := augmented_d A B (C.X q) p

theorem vertical (p q : ℕ) :
    ((bicomplex A B C).X p).d q (q+1) =
      ModuleCat.ofHom (termMap A B (C.d q (q+1)) p) := rfl

/-- The actual total differential has unsigned δ and signed C-differential. -/
theorem d_read (p q : ℕ) :
    (bicomplex A B C).ιTotal up p q (p+q) rfl ≫
      (total A B C).d (p+q) (p+q+1) =
    ModuleCat.ofHom (δ A B (C.X q) p) ≫
      (bicomplex A B C).ιTotal up (p+1) q (p+q+1) (by change p+1+q=p+q+1; omega) +
    ((-1 : ℤˣ)^p) • (ModuleCat.ofHom (termMap A B (C.d q (q+1)) p) ≫
      (bicomplex A B C).ιTotal up p (q+1) (p+q+1) rfl)
 := by
  change _ ≫ ((bicomplex A B C).D₁ up (p+q) (p+q+1) + (bicomplex A B C).D₂ up (p+q) (p+q+1)) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (show (up).Rel p (p+1) from rfl) q _ (by change p+1+q=p+q+1; omega),
    HomologicalComplex₂.d₂_eq (bicomplex A B C) up p (show (up).Rel q (q+1) from rfl) (p+q+1) (by change p+(q+1)=p+q+1; omega), horizontal, vertical]
  change (1 : ℤˣ) • _ + ((-1 : ℤˣ)^p) • _ = _
  rw [one_smul]

end
end GLCAmitsurTotal

namespace GLCAmitsurTotal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory
open GLCAmitsurAllDegrees
open scoped TensorProduct
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (C : CochainComplex (ModuleCat.{u} A) ℕ)
local notation "up" => ComplexShape.up ℕ
attribute [local instance] upNatSigns
local notation "F" => tensorLeft (ModuleCat.of A B)
local notation "K" => bicomplex A B C
local notation "T" => total A B C

/-- Apply the extra tensor to the actual total, not an infinite product. -/
def extTotal := ((F).mapHomologicalComplex up).obj T

/-- The image of every finite-diagonal summand under the extra tensor. -/
def inj (p q n : ℕ) (h : p+q=n) :
    (F).obj (((K).X p).X q) ⟶ (extTotal A B C).X n :=
  (F).map ((K).ιTotal up p q n h)

/-- The preserved coproduct for a diagonal of the tensor-extended total. -/
def extCofan (n : ℕ) :=
  (F).mapCocone ((K).toGradedObject.cofanMapObj (ComplexShape.π up up up) n)

def extCofanColimit (n : ℕ) : IsColimit (extCofan A B C n) :=
  isColimitOfPreserves (F) ((K).toGradedObject.isColimitCofanMapObj (ComplexShape.π up up up) n)

def extDesc (n : ℕ) {X : ModuleCat.{u} A}
    (g : ∀ p q (_ : p+q=n), (F).obj (((K).X p).X q) ⟶ X) :
    (extTotal A B C).X n ⟶ X :=
  (extCofanColimit A B C n).desc
    { pt := X
      ι :=
        { app := fun i => g i.as.1.1 i.as.1.2 i.as.2
          naturality := by
            rintro ⟨i⟩ ⟨j⟩ f
            obtain rfl := Discrete.eq_of_hom f
            have h : f = 𝟙 _ := Subsingleton.elim _ _
            subst f
            simp } }

theorem inj_extDesc (n : ℕ) {X : ModuleCat.{u} A}
    (g : ∀ p q (_ : p+q=n), (F).obj (((K).X p).X q) ⟶ X)
    (p q : ℕ) (h : p+q=n) :
    inj A B C p q n h ≫ extDesc A B C n g = g p q h :=
  (extCofanColimit A B C n).fac _ ⟨⟨(p,q), h⟩⟩

theorem ext_hom_ext (n : ℕ) {X : ModuleCat.{u} A}
    (a b : (extTotal A B C).X n ⟶ X)
    (h : ∀ p q (e : p+q=n), inj A B C p q n e ≫ a = inj A B C p q n e ≫ b) :
    a = b := by
  apply (extCofanColimit A B C n).hom_ext
  rintro ⟨⟨⟨p,q⟩, e⟩⟩
  exact h p q e

/-- The extended differential has the same signs on the mapped coproduct. -/
theorem ext_d_read (p q : ℕ) :
    inj A B C p q (p+q) rfl ≫ (extTotal A B C).d (p+q) (p+q+1) =
      (F).map (ModuleCat.ofHom (δ A B (C.X q) p)) ≫
        inj A B C (p+1) q (p+q+1) (by omega) +
      ((-1 : ℤˣ)^p) • ((F).map (ModuleCat.ofHom (termMap A B (C.d q (q+1)) p)) ≫
        inj A B C p (q+1) (p+q+1) rfl) := by
  change (F).map ((K).ιTotal up p q (p+q) rfl) ≫ (F).map ((T).d (p+q) (p+q+1)) = _
  rw [← (F).map_comp, d_read, (F).map_add, (F).map_units_smul, (F).map_comp, (F).map_comp]
  rfl

end
end GLCAmitsurTotal

namespace GLCAmitsurTotal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory
open GLCAmitsurAllDegrees
open scoped TensorProduct
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (C : CochainComplex (ModuleCat.{u} A) ℕ)
local notation "up" => ComplexShape.up ℕ
attribute [local instance] upNatSigns
local notation "F" => tensorLeft (ModuleCat.of A B)
local notation "K" => bicomplex A B C
local notation "T" => total A B C
local notation "S" => extTotal A B C

theorem ext_d_read_at (p q n : ℕ) (h : p+q=n) :
    inj A B C p q n h ≫ (S).d n (n+1) =
      (F).map (ModuleCat.ofHom (δ A B (C.X q) p)) ≫
        inj A B C (p+1) q (n+1) (by omega) +
      ((-1 : ℤˣ)^p) • ((F).map (ModuleCat.ofHom (termMap A B (C.d q (q+1)) p)) ≫
        inj A B C p (q+1) (n+1) (by omega)) := by
  subst n
  exact ext_d_read A B C p q

/-- On an extended diagonal summand, lower the horizontal degree;
there is no such summand below the original module (p=0). -/
def lowerSummand (n p q : ℕ) (h : p+q=n+1) :
    (F).obj (((K).X p).X q) ⟶ (S).X n :=
  match p with
  | 0 => 0
  | p+1 => ModuleCat.ofHom (s A B (C.X q) p) ≫
      inj A B C p q n (by omega)

def lowerOne (n : ℕ) : (S).X (n+1) ⟶ (S).X n :=
  extDesc A B C (n+1) (lowerSummand A B C n)

theorem inj_lower_zero (q n : ℕ) (h : 0+q=n+1) :
    inj A B C 0 q (n+1) h ≫ lowerOne A B C n = 0 := by
  rw [lowerOne, inj_extDesc]
  rfl

theorem inj_lower_succ (p q n : ℕ) (h : p+1+q=n+1) :
    inj A B C (p+1) q (n+1) h ≫ lowerOne A B C n =
      ModuleCat.ofHom (s A B (C.X q) p) ≫ inj A B C p q n (by omega) := by
  rw [lowerOne, inj_extDesc]
  rfl

theorem horizontal_contract_zero (M : ModuleCat.{u} A) :
    (F).map (ModuleCat.ofHom (δ A B M 0)) ≫ ModuleCat.ofHom (s A B M 0) = 𝟙 _ :=
  ModuleCat.hom_ext (lower_contract A B M)

theorem horizontal_contract_succ (M : ModuleCat.{u} A) (p : ℕ) :
    (show (F).obj (term A B M (p+1)) ⟶ (F).obj (term A B M (p+1)) from
      (F).map (ModuleCat.ofHom (δ A B M (p+1))) ≫ ModuleCat.ofHom (s A B M (p+1))) +
      (show (F).obj (term A B M (p+1)) ⟶ (F).obj (term A B M (p+1)) from
      ModuleCat.ofHom (s A B M p) ≫ (F).map (ModuleCat.ofHom (δ A B M p))) = 𝟙 _ :=
  ModuleCat.hom_ext (upper_contract A B M p)

theorem vertical_commute {M N : ModuleCat.{u} A} (f : M ⟶ N) (p : ℕ) :
    (F).map (ModuleCat.ofHom (termMap A B f (p+1))) ≫ ModuleCat.ofHom (s A B N p) =
      ModuleCat.ofHom (s A B M p) ≫ (F).map (ModuleCat.ofHom (termMap A B f p)) :=
  ModuleCat.hom_ext (s_natural A B f p).symm

end
end GLCAmitsurTotal

namespace GLCAmitsurTotal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits TensorProduct MonoidalCategory
open GLCAmitsurAllDegrees
open scoped TensorProduct
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (C : CochainComplex (ModuleCat.{u} A) ℕ)
local notation "up" => ComplexShape.up ℕ
attribute [local instance] upNatSigns
local notation "F" => tensorLeft (ModuleCat.of A B)
local notation "K" => bicomplex A B C
local notation "T" => total A B C
local notation "S" => extTotal A B C

theorem contraction_zero :
    (S).d 0 1 ≫ lowerOne A B C 0 = 𝟙 _ := by
  apply ext_hom_ext A B C
  intro p q h
  obtain rfl : p=0 := by omega
  obtain rfl : q=0 := by omega
  rw [← Category.assoc, ext_d_read_at A B C 0 0 0 rfl, Preadditive.add_comp,
    Category.assoc, inj_lower_succ A B C 0 0 0 rfl,
    Linear.units_smul_comp, Category.assoc, inj_lower_zero A B C 1 0 rfl,
    Limits.comp_zero, smul_zero, add_zero, Category.comp_id,
    ← Category.assoc, horizontal_contract_zero]
  exact Category.id_comp (inj A B C 0 0 0 h)

theorem contraction_succ (n : ℕ) :
    (S).d (n+1) (n+2) ≫ lowerOne A B C (n+1) +
      lowerOne A B C n ≫ (S).d n (n+1) = 𝟙 _ := by
  apply ext_hom_ext A B C
  intro p q h
  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
    ext_d_read_at A B C p q (n+1) h, Preadditive.add_comp,
    Linear.units_smul_comp, Category.assoc, Category.assoc, Category.comp_id]
  cases p with
  | zero =>
    have e : q=n+1 := by omega
    subst q
    rw [inj_lower_succ A B C 0 (n+1) (n+1) (by omega),
      inj_lower_zero A B C (n+2) (n+1) (by omega),
      inj_lower_zero A B C (n+1) n (by omega), Limits.zero_comp,
      Limits.comp_zero, smul_zero, add_zero, add_zero,
      ← Category.assoc, horizontal_contract_zero]
    exact Category.id_comp (inj A B C 0 (n+1) (n+1) h)
  | succ p =>
    have e : n=p+q := by omega
    subst n
    rw [inj_lower_succ A B C (p+1) q (p+q+1) (by omega),
      inj_lower_succ A B C p (q+1) (p+q+1) (by omega),
      inj_lower_succ A B C p q (p+q) (by omega),
      Category.assoc, ext_d_read_at A B C p q (p+q) rfl,
      Preadditive.comp_add, Linear.comp_units_smul,
      ← Category.assoc, ← Category.assoc, ← Category.assoc,
      vertical_commute, pow_succ', mul_smul, Units.neg_smul, one_smul]
    -- Cancel the two signed vertical terms and use the horizontal identity.
    calc
      _ = (show (F).obj (((K).X (p+1)).X q) ⟶ (S).X (p+q+1) from
          ((F).map (ModuleCat.ofHom (δ A B (C.X q) (p+1))) ≫ ModuleCat.ofHom (s A B (C.X q) (p+1))) ≫
          inj A B C (p+1) q (p+q+1) (by omega)) +
        (show (F).obj (((K).X (p+1)).X q) ⟶ (S).X (p+q+1) from
          (ModuleCat.ofHom (s A B (C.X q) p) ≫ (F).map (ModuleCat.ofHom (δ A B (C.X q) p))) ≫
          inj A B C (p+1) q (p+q+1) (by omega)) := by
        simp only [Category.assoc, Linear.units_smul_comp]
        abel
      _ = _ := by
        rw [← Preadditive.add_comp, horizontal_contract_succ]
        exact Category.id_comp (inj A B C (p+1) q (p+q+1) h)

def totalHom (i j : ℕ) : (S).X i ⟶ (S).X j :=
  if h : j+1=i then eqToHom (congrArg (S).X h.symm) ≫ lowerOne A B C j else 0

@[simp] theorem totalHom_read (n : ℕ) :
    totalHom A B C (n+1) n = lowerOne A B C n := by simp [totalHom]

/-- Contract the actual base-changed augmented total in every degree. -/
def totalContraction : Homotopy (𝟙 (S)) 0 where
  hom := totalHom A B C
  zero i j h := by
    change ¬j+1=i at h
    simp [totalHom,h]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.prevD_zero_cochainComplex, Homotopy.dNext_cochainComplex, totalHom_read]
      simp only [add_zero, HomologicalComplex.id_f, HomologicalComplex.zero_f]
      exact (contraction_zero A B C).symm
    | succ n =>
      rw [Homotopy.prevD_succ_cochainComplex, Homotopy.dNext_cochainComplex,
        totalHom_read, totalHom_read]
      simp only [add_zero, HomologicalComplex.id_f, HomologicalComplex.zero_f]
      exact (contraction_succ A B C n).symm

end
end GLCAmitsurTotal

namespace GLCAmitsurTotal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits TensorProduct MonoidalCategory
open GLCAmitsurAllDegrees
open scoped TensorProduct
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (C : CochainComplex (ModuleCat.{u} A) ℕ)
local notation "up" => ComplexShape.up ℕ
attribute [local instance] upNatSigns
local notation "F" => tensorLeft (ModuleCat.of A B)
local notation "T" => total A B C
local notation "S" => extTotal A B C

theorem extTotal_acyclic : (S).Acyclic := by
  intro i
  cases i with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' _ 0 0 1
      (ComplexShape.prev_eq_self' _ 0 (by intro i; change ¬ i+1=0; omega))
      (ComplexShape.next_eq' _ rfl),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact ((S).d 0 0) ((S).d 0 1)
    rw [(S).shape 0 0 (by decide)]
    intro x
    constructor
    · intro hx
      have h := CategoryTheory.congr_fun (contraction_zero A B C) x
      change lowerOne A B C 0 ((S).d 0 1 x) = x at h
      rw [hx, map_zero] at h
      exact ⟨0, by rw [map_zero, h]⟩
    · rintro ⟨y, rfl⟩
      simp
  | succ n =>
    rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+1+1)
      (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact ((S).d n (n+1)) ((S).d (n+1) (n+1+1))
    intro x
    constructor
    · intro hx
      have h := CategoryTheory.congr_fun (contraction_succ A B C n) x
      change lowerOne A B C (n+1) ((S).d (n+1) (n+1+1) x) +
        (S).d n (n+1) (lowerOne A B C n x) = x at h
      rw [hx, map_zero, zero_add] at h
      exact ⟨lowerOne A B C n x, h⟩
    · rintro ⟨y, rfl⟩
      exact CategoryTheory.congr_fun ((S).d_comp_d n (n+1) (n+1+1)) y

/-- Faithfully flat descent of acyclicity of the actual augmented total;
only coproducts of the finite diagonals were used. -/
theorem total_acyclic [Module.FaithfullyFlat A B] : (T).Acyclic := by
  intro n
  have h := extTotal_acyclic A B C n
  rw [HomologicalComplex.exactAt_iff, ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
  change Function.Exact (((T).d ((up).prev n) n).hom.lTensor B)
    (((T).d n ((up).next n)).hom.lTensor B) at h
  exact Module.FaithfullyFlat.lTensor_reflects_exact A B _ _ h

end
end GLCAmitsurTotal
