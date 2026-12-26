import GLCAmitsurLongLoop
import GLCAmitsurLoopDerived
import GLCDoldKanLoopNatural

/-! The zero-vertex path group of the actual resolved word model,
and the action induced by changing the bounded projective resolution. -/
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
open DerivedCategory GLCAmitsurBounded GLCAmitsurLoop GLCDoldKanLoop
attribute [local instance] HasDerivedCategory.standard

variable {L M T : ZCh A} {B : Type u} [CommRing B] [Algebra A B]
  (ε : B →ₗ[A] A) (hε : ε 1 = 1) (h₁ : IsZero (T.X (-1))) (h₂ : IsZero (T.X (-2)))
  [L.IsStrictlyGE 0] (N : ℤ) [L.IsStrictlyLE N] (p : ∀ i, Projective (L.X i))

def first (ε : B →ₗ[A] A) (hε : ε 1 = 1) (h₁ : IsZero (T.X (-1))) (h₂ : IsZero (T.X (-2)))
    (N : ℤ) [L.IsStrictlyLE N] (p : ∀ i, Projective (L.X i)) :
    (normalized L T B).homology 1 ≃+ (Q.obj L ⟶ (Q.obj T)⟦(-1:ℤ)⟧) :=
  let e := (coordinates L T ε hε h₁ ≪≫
    cohomologyIso (portion L) (down T) ε hε 0).toLinearEquiv.toAddEquiv
  let a := e.trans (GLCAmitsurBounded.derived (T := T⟦(-1:ℤ)⟧) ε hε N p (show IsZero ((T⟦(-1:ℤ)⟧).X (-1)) from h₂))
  { toEquiv := a.toEquiv.trans (Iso.homCongr (Iso.refl _) ((Q.commShiftIso (-1:ℤ)).app T))
    map_add' := by
      intro x y
      change 𝟙 _ ≫ a (x+y) ≫ _ = 𝟙 _ ≫ a x ≫ _ + 𝟙 _ ≫ a y ≫ _
      rw [map_add,Preadditive.add_comp,Preadditive.comp_add] }

theorem first_realize (f : L ⟶ T⟦(-1:ℤ)⟧) :
    first ε hε h₁ h₂ N p (realize ε hε h₁ f) =
      Q.map f ≫ ((Q.commShiftIso (-1:ℤ)).app T).hom := by
  change 𝟙 _ ≫ GLCAmitsurBounded.derived (T := T⟦(-1:ℤ)⟧) ε hε N p (show IsZero ((T⟦(-1:ℤ)⟧).X (-1)) from h₂)
    ((cohomologyIso (portion L) (down T) ε hε 0).hom
      ((coordinates L T ε hε h₁).hom (realize ε hε h₁ f))) ≫ _ = _
  rw [Category.id_comp, read_realize]
  exact congrArg (fun w => w ≫ ((Q.commShiftIso (-1:ℤ)).app T).hom)
    (GLCAmitsurBounded.derived_apply (T := T⟦(-1:ℤ)⟧) ε hε N p (show IsZero ((T⟦(-1:ℤ)⟧).X (-1)) from h₂) f)

def asGroup {M N : Type*} [AddGroup M] [AddGroup N] (e : M ≃+ N) :
    Multiplicative M ≃* Multiplicative N where
  toFun m := Multiplicative.ofAdd (e m.toAdd)
  invFun n := Multiplicative.ofAdd (e.symm n.toAdd)
  left_inv m := Multiplicative.toAdd.injective (e.symm_apply_apply m.toAdd)
  right_inv n := Multiplicative.toAdd.injective (e.apply_symm_apply n.toAdd)
  map_mul' m n := Multiplicative.toAdd.injective (map_add e m.toAdd n.toAdd)

def loops (ε : B →ₗ[A] A) (hε : ε 1 = 1) (h₁ : IsZero (T.X (-1))) (h₂ : IsZero (T.X (-2)))
    (N : ℤ) [L.IsStrictlyLE N] (p : ∀ i, Projective (L.X i)) :
    piOne (simplicialWord L T B) ≃* Multiplicative (Q.obj L ⟶ (Q.obj T)⟦(-1:ℤ)⟧) :=
  (piHomology _).trans (asGroup (first ε hε h₁ h₂ N p))

variable [M.IsStrictlyGE 0] (N' : ℤ) [M.IsStrictlyLE N'] (p' : ∀ i, Projective (M.X i))
  (r : L ⟶ M)

theorem first_natural (x : (normalized M T B).homology 1) :
    first ε hε h₁ h₂ N p (homologyMap (Abelian.DoldKan.N.map (pre r T B)) 1 x) =
      Q.map r ≫ first ε hε h₁ h₂ N' p' x := by
  obtain ⟨f,rfl⟩ := realize_surjective T ε hε h₁ x
  rw [realize_natural,first_realize,first_realize,Q.map_comp,Category.assoc]

theorem loops_natural (x : piOne (simplicialWord M T B)) :
    (loops ε hε h₁ h₂ N p (piMap (pre r T B) x)).toAdd =
      Q.map r ≫ (loops ε hε h₁ h₂ N' p' x).toAdd := by
  change first ε hε h₁ h₂ N p (piHomology _ (piMap (pre r T B) x)).toAdd =
    _ ≫ first ε hε h₁ h₂ N' p' (piHomology _ x).toAdd
  rw [GLCDoldKanLoop.naturality,first_natural ε hε h₁ h₂ N p N' p']

include ε hε h₁ h₂ N p N' p' in
theorem invariant [QuasiIso r] : Function.Bijective (piMap (pre r T B)) := by
  constructor
  · intro x y h
    apply (loops ε hε h₁ h₂ N' p').injective
    apply Multiplicative.toAdd.injective
    rw [← cancel_epi (Q.map r), ← loops_natural ε hε h₁ h₂ N p N' p',
      ← loops_natural ε hε h₁ h₂ N p N' p',h]
  · intro x
    let y := Multiplicative.ofAdd (inv (Q.map r) ≫ (loops ε hε h₁ h₂ N p x).toAdd)
    refine ⟨(loops ε hε h₁ h₂ N' p').symm y, ?_⟩
    apply (loops ε hε h₁ h₂ N p).injective
    apply Multiplicative.toAdd.injective
    rw [loops_natural ε hε h₁ h₂ N p N' p',MulEquiv.apply_symm_apply]
    exact IsIso.hom_inv_id_assoc (Q.map r) _

variable {S : ZCh A} (s : L ⟶ S) (t : M ⟶ S) [QuasiIso s] [QuasiIso t]

/-- Transport the based quotient along an augmentation to the original source. -/
def resolved (ε : B →ₗ[A] A) (hε : ε 1 = 1) (h₁ : IsZero (T.X (-1))) (h₂ : IsZero (T.X (-2)))
    (N : ℤ) [L.IsStrictlyLE N] (p : ∀ i, Projective (L.X i)) (s : L ⟶ S) [QuasiIso s] :
    piOne (simplicialWord L T B) ≃* Multiplicative (Q.obj S ⟶ (Q.obj T)⟦(-1:ℤ)⟧) :=
  let e : (Q.obj L ⟶ (Q.obj T)⟦(-1:ℤ)⟧) ≃+ (Q.obj S ⟶ (Q.obj T)⟦(-1:ℤ)⟧) :=
    { toFun := fun x => inv (Q.map s) ≫ x
      invFun := fun x => Q.map s ≫ x
      left_inv := fun _ => IsIso.hom_inv_id_assoc _ _
      right_inv := fun _ => IsIso.inv_hom_id_assoc _ _
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ }
  (loops ε hε h₁ h₂ N p).trans (asGroup e)

/-- Compatibility only in the ordinary derived category suffices. -/
theorem resolved_natural (h : Q.map r ≫ Q.map t = Q.map s)
    (x : piOne (simplicialWord M T B)) :
    resolved ε hε h₁ h₂ N p s (piMap (pre r T B) x) =
      resolved ε hε h₁ h₂ N' p' t x := by
  apply Multiplicative.toAdd.injective
  change inv (Q.map s) ≫ (loops ε hε h₁ h₂ N p (piMap (pre r T B) x)).toAdd =
    inv (Q.map t) ≫ (loops ε hε h₁ h₂ N' p' x).toAdd
  rw [loops_natural ε hε h₁ h₂ N p N' p',← cancel_epi (Q.map s),
    IsIso.hom_inv_id_assoc,← h,Category.assoc,IsIso.hom_inv_id_assoc]

end GLCAmitsurLong
