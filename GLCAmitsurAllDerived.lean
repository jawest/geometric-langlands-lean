import GLCAmitsurAllCycles

/-! Normalized homology of the resolved word object computes shifted
ordinary derived Hom. The degree is arbitrary. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurWord GLCAmitsurRoof
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurAll
variable {A : Type u} [CommRing A]
open GLCAmitsurLong
open DerivedCategory GLCAmitsurBounded
attribute [local instance] HasDerivedCategory.standard

variable {L T : ZCh A} {n : ℕ} {B : Type u} [CommRing B] [Algebra A B]
    (ε : B →ₗ[A] A) (hε : ε 1 = 1) (h : Gap T (n+1))
    [L.IsStrictlyGE 0] (N : ℤ) [L.IsStrictlyLE N] (p : ∀ i, Projective (L.X i))

def transport (T : ZCh A) (n : ℕ) : Q.obj (tower T n) ≅ (Q.obj T)⟦-(n:ℤ)⟧ :=
  Q.mapIso (align T n) ≪≫ (Q.commShiftIso (-(n:ℤ))).app T

def comparison (ε : B →ₗ[A] A) (hε : ε 1 = 1) (h : Gap T (n+1))
    (N : ℤ) [L.IsStrictlyLE N] (p : ∀ i, Projective (L.X i)) :
    (normalized L T B).homology n ≃+ (Q.obj L ⟶ (Q.obj T)⟦-(n:ℤ)⟧) :=
  let e := ((encode L ε hε h.shorter).symm ≪≫
    cohomologyIso (portion L) (portion (tower T n)) ε hε 0).toLinearEquiv.toAddEquiv
  let a := e.trans (GLCAmitsurBounded.derived ε hε N p (tower_below h))
  { toEquiv := a.toEquiv.trans (Iso.homCongr (Iso.refl _) (transport T n))
    map_add' := by
      intro x y
      change 𝟙 _ ≫ a (x+y) ≫ _ = 𝟙 _ ≫ a x ≫ _ + 𝟙 _ ≫ a y ≫ _
      rw [map_add,Preadditive.add_comp,Preadditive.comp_add] }

theorem comparison_apply (f : L ⟶ tower T n) :
    comparison ε hε h N p (represent ε hε h.shorter f) =
      Q.map f ≫ (transport T n).hom := by
  change 𝟙 _ ≫ GLCAmitsurBounded.derived ε hε N p (tower_below h)
    ((cohomologyIso (portion L) (portion (tower T n)) ε hε 0).hom
      ((encode L ε hε h.shorter).inv (represent ε hε h.shorter f))) ≫ _ = _
  rw [Category.id_comp, read]
  exact congrArg (fun w => w ≫ (transport T n).hom)
    (GLCAmitsurBounded.derived_apply ε hε N p (tower_below h) f)

def ofShift (ε : B →ₗ[A] A) (hε : ε 1 = 1) (g : Gap T n)
    (f : L ⟶ T⟦-(n:ℤ)⟧) : (normalized L T B).homology n :=
  represent ε hε g (f ≫ (align T n).inv)

theorem comparison_ofShift (f : L ⟶ T⟦-(n:ℤ)⟧) :
    comparison ε hε h N p (ofShift ε hε h.shorter f) =
      Q.map f ≫ ((Q.commShiftIso (-(n:ℤ))).app T).hom := by
  rw [ofShift, comparison_apply,transport,Iso.trans_hom,Functor.mapIso_hom,Q.map_comp,
    Category.assoc,← Category.assoc (Q.map (align T n).inv),← Q.map_comp,
    Iso.inv_hom_id,Q.map_id,Category.id_comp]

variable {S : ZCh A} (s : L ⟶ S) [QuasiIso s]

def resolved (ε : B →ₗ[A] A) (hε : ε 1 = 1) (h : Gap T (n+1))
    (N : ℤ) [L.IsStrictlyLE N] (p : ∀ i, Projective (L.X i)) (s : L ⟶ S) [QuasiIso s] :
    (normalized L T B).homology n ≃+ (Q.obj S ⟶ (Q.obj T)⟦-(n:ℤ)⟧) :=
  (comparison ε hε h N p).trans
    { toFun := fun x => inv (Q.map s) ≫ x
      invFun := fun x => Q.map s ≫ x
      left_inv := fun _ => IsIso.hom_inv_id_assoc _ _
      right_inv := fun _ => IsIso.inv_hom_id_assoc _ _
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ }

theorem resolved_apply (f : L ⟶ T⟦-(n:ℤ)⟧) :
    resolved ε hε h N p s (ofShift ε hε h.shorter f) =
      inv (Q.map s) ≫ Q.map f ≫ ((Q.commShiftIso (-(n:ℤ))).app T).hom := by
  change inv (Q.map s) ≫ comparison ε hε h N p (ofShift ε hε h.shorter f) = _
  rw [comparison_ofShift]

end GLCAmitsurAll
