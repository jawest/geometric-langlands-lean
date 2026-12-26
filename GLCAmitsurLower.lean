import GLCAmitsurBounded

/-! Moving the negative shift past strict Hom on the nonnegative portions.
The missing zeroth slot of the shifted target is T⁻¹. Keeping this slot
zero identifies the entire differential, including the incoming boundary. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurWord GLCAmitsurRoof
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurLong
variable {A : Type u} [CommRing A]
variable (X : Complex A) (T : ZCh A)

abbrev down := portion (T⟦(-1:ℤ)⟧)

def slot (n : ℕ) : (down T).X (n+1) ≅ (portion T).X n :=
  T.XIsoOfEq (show (↑(n+1 : ℕ) : ℤ)+(-1) = n by omega)

theorem slot_d (n : ℕ) :
    (down T).d (n+1) (n+2) ≫ (slot T (n+1)).hom =
      -((slot T n).hom ≫ (portion T).d n (n+1)) := by
  change ((-1:ℤ).negOnePow • T.d (↑(n+1 : ℕ)+(-1)) (↑(n+2 : ℕ)+(-1))) ≫
    (T.XIsoOfEq _).hom = -((T.XIsoOfEq _).hom ≫ T.d _ _)
  simp

def lower (d : ℤ) :
    strictPart X (down T) d →ₗ[A] strictPart X (portion T) (d + -1) where
  toFun x := ⟨fun m n => x.val m (n+1) ≫ (slot T n).hom, by
    intro m n e
    dsimp only
    rw [(show Supported d x.val from x.property) m (n+1) (by omega), zero_comp]⟩
  map_add' x y := by
    apply Subtype.ext
    funext m n
    exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' c x := by
    apply Subtype.ext
    funext m n
    exact Linear.smul_comp _ _ _ c (x.val m (n+1)) (slot T n).hom

def raise (d : ℤ) (x : strictPart X (portion T) (d + -1)) : strictPart X (down T) d :=
  ⟨fun m n => match n with
    | 0 => 0
    | j+1 => x.val m j ≫ (slot T j).inv, by
    intro m n e
    cases n with
    | zero => rfl
    | succ j =>
      dsimp only
      rw [(show Supported (d + -1) x.val from x.property) m j (by omega), zero_comp]⟩

def lowerIso (h₁ : IsZero (T.X (-1))) (d : ℤ) :
    (strictHom X (down T)).X d ≅ ((strictHom X (portion T))⟦(-1:ℤ)⟧).X d :=
  LinearEquiv.toModuleIso
    (show strictPart X (down T) d ≃ₗ[A] strictPart X (portion T) (d + -1) from
      { toLinearMap := lower X T d
        invFun := raise X T d
        left_inv := by
          intro x
          apply Subtype.ext
          funext m n
          cases n with
          | zero => exact (show IsZero ((down T).X 0) from h₁).eq_of_tgt _ _
          | succ n =>
            change (x.val m (n+1) ≫ (slot T n).hom) ≫ (slot T n).inv = _
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        right_inv := by
          intro x
          apply Subtype.ext
          funext m n
          change (x.val m n ≫ (slot T n).inv) ≫ (slot T n).hom = _
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] })

theorem lower_vertical (h₁ : IsZero (T.X (-1))) (d : ℤ) (x : strictPart X (down T) d) :
    (lower X T (d+1) (strictStep X (down T) d x)).val =
      -(vertical (oddD (d + -1)) (lower X T d x).val) := by
  have p : oddD (d + -1) = !oddD d := by
    have h := next_odd (d + -1)
    rw [show d + -1 + 1 = d by omega] at h
    rw [h,Bool.not_not]
  funext m n
  change vertical (oddD d) x.val m (n+1) ≫ (slot T n).hom = -(vertical (oddD (d + -1)) (lower X T d x).val m n)
  rw [p]
  cases n with
  | zero =>
    have e : x.val m 0 = 0 := (show IsZero ((down T).X 0) from h₁).eq_of_tgt _ _
    have z : (portion T).d 0 0 = 0 := (portion T).shape _ _ (by decide)
    cases oddD d <;> simp [vertical, lower, e, z, Category.assoc]
  | succ n =>
    change (x.val m (n+1) ≫ (down T).d (n+1) (n+2) +
        (if oddD d then X.d m (m+1) ≫ x.val (m+1) (n+2) else
          -(X.d m (m+1) ≫ x.val (m+1) (n+2)))) ≫ (slot T (n+1)).hom =
      -((x.val m (n+1) ≫ (slot T n).hom) ≫ (portion T).d n (n+1) +
        if !oddD d then X.d m (m+1) ≫ x.val (m+1) (n+2) ≫ (slot T (n+1)).hom
        else -(X.d m (m+1) ≫ x.val (m+1) (n+2) ≫ (slot T (n+1)).hom))
    rw [Preadditive.add_comp, Category.assoc, slot_d, Preadditive.comp_neg,
      Category.assoc, neg_add]
    cases oddD d <;> simp only [Bool.not_false, Bool.not_true, if_true,
      Bool.false_eq_true, if_false, Preadditive.neg_comp, Category.assoc, neg_neg]

theorem read_d (d e : ℤ) (h : d+1 = e) (x : strictPart X (portion T) d) :
    (show strictPart X (portion T) e from (strictHom X (portion T)).d d e x).val =
      vertical (oddD d) x.val := by
  subst e
  rw [strict_d]
  rfl

def lowerComplex (h₁ : IsZero (T.X (-1))) :
    strictHom X (down T) ≅ (strictHom X (portion T))⟦(-1:ℤ)⟧ :=
  HomologicalComplex.Hom.isoOfComponents (lowerIso X T h₁) (by
    intro d e h
    change d+1 = e at h
    subst e
    rw [strict_d]
    have hs : ((strictHom X (portion T))⟦(-1:ℤ)⟧).d d (d+1) =
        -(strictHom X (portion T)).d (d + -1) (d+1 + -1) := by
      change (-1:ℤ).negOnePow • _ = _
      simp
    rw [hs,Preadditive.comp_neg]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change -((show strictPart X (portion T) (d+1 + -1) from
      (strictHom X (portion T)).d (d + -1) (d+1 + -1) (lower X T d x)).val) =
      (lower X T (d+1) (strictStep X (down T) d x)).val
    rw [read_d _ _ _ _ (by omega), lower_vertical X T h₁])

end GLCAmitsurLong
