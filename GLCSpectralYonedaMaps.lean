import GLCSpectralEven
import GLCSpectralYoneda

/-! # Realizing the even classes in the ordinary quasi-isomorphism localization -/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
variable {k : Type u} [Field k]

def baseMap (n : ℕ) (f : toBase k (2*n)) : resolved k ⟶ point k n :=
  ⟨f.val, fun j _ hx => (shifted_degree _ _ _).mpr (f.property.1 j _ hx),
    fun x => by
      change f.val ((ε : k[ε]) • x) = 0
      simp [f.property.2, aug_fst],
    fun x => by
      change f.val (d k x) = 0
      simp [d, f.property.2, aug_fst]⟩

def baseQuotient (k : Type u) [Field k] (n : ℕ) :
    toBase k (2*n) ≃ Quotient (resolvedRelation (point k n)) :=
  Equiv.ofBijective (fun f => Quotient.mk _ (baseMap n f)) (by
    constructor
    · intro f g h
      exact Subtype.ext ((trivial_homotopic (fun j => plain k (j+2*n)) f.val g.val).mp
        (Quotient.exact h))
    · rintro ⟨f⟩
      have hf : f.val ∈ toBase k (2*n) := by
        apply (shifted_signed n _).mp
        refine ⟨fun j x hx => ?_, fun x => ?_⟩
        · rw [add_zero]
          exact f.property.1 j x hx
        · rw [sign, zpow_zero, one_smul]
          exact f.property.2.1 x
      exact ⟨⟨f.val,hf⟩,rfl⟩)

def shiftRepresentative (m n : ℕ) (f : cycles k (2*n)) :
    shiftedP k m ⟶ shiftedP k (m+n) :=
  ⟨f.val, fun j x hx => by
    change f.val x ∈ piece k (j+2*((m+n : ℕ) : ℤ))
    rw [Nat.cast_add, mul_add, ← add_assoc]
    exact f.property.1.1 _ x hx, fun x => by
      have e := f.property.1.2 x
      rw [even_sign, one_smul] at e
      exact e, fun x => by
        have e := DFunLike.congr_fun f.property.2 x
        rw [delta, even_sign, one_smul, LinearMap.sub_apply, LinearMap.zero_apply,
          sub_eq_zero] at e
        exact e.symm⟩

variable {D : Type v} [Category.{w} D] (L : DG k ⥤ D) [L.IsLocalization (qis k)]

def classEquiv (n : ℕ) : H k (2*n) ≃ (L.obj (point k 0) ⟶ L.obj (point k n)) :=
  (yonedaCoord k n).trans ((evenHom k n).symm.toEquiv.trans
    ((baseQuotient k n).trans (derivedEquiv L (point k n))))

theorem classEquiv_cl (n : ℕ) (f : cycles k (2*n)) :
    classEquiv L n (cl k f) =
      (Localization.isoOfHom L (qis k) _ (augmentation_qis k)).inv ≫
        L.map (baseMap n (readCycle n f)) := by
  change derivedEquiv L _ (Quotient.mk _ (baseMap n
    ((evenHom k n).symm (evenHom k n (readCycle n f))))) = _
  rw [LinearEquiv.symm_apply_apply, derivedEquiv_mk]

/-- Shift the second factor by the degree of the first. -/
def yonedaTranslated (m n : ℕ) (f : cycles k (2*n)) :
    L.obj (point k m) ⟶ L.obj (point k (m+n)) :=
  (Localization.isoOfHom L (qis k) _ (shiftedAug_qis k m)).inv ≫
    L.map (shiftRepresentative m n f ≫ shiftedAug k (m+n))

private theorem even_commute (m n : ℕ) (f : cycles k (2*m)) (g : cycles k (2*n)) (x : P k) :
    f.val (g.val x) = g.val (f.val x) := by
  rw [← cycle_normal m f, ← cycle_normal n g]
  generalize evenHom k m (readCycle m f) = a
  generalize evenHom k n (readCycle n g) = b
  change a • (step k ^ m) (b • (step k ^ n) x) = b • (step k ^ n) (a • (step k ^ m) x)
  rw [map_smul, map_smul, smul_comm a b, ← Module.End.mul_apply, ← Module.End.mul_apply,
    ← pow_add, ← pow_add, Nat.add_comm]

/-- Even representatives commute strictly, so concatenation order also
agrees with categorical diagram order for all even shifts. -/
theorem classEquiv_mul (m n : ℕ) (f : cycles k (2*m)) (g : cycles k (2*n)) :
    classEquiv L m (cl k f) ≫ yonedaTranslated L m n g =
      classEquiv L (m+n) (yonedaMul m n (cl k f) (cl k g)) := by
  change _ = classEquiv L (m+n) (cl k (evenCompose m n f g))
  rw [classEquiv_cl, classEquiv_cl, yonedaTranslated]
  let liftF : resolved k ⟶ shiftedP k m :=
    ⟨f.val, fun _ _ hx => f.property.1.1 _ _ hx, (shiftRepresentative 0 m f).property.2⟩
  have e : baseMap m (readCycle m f) = liftF ≫ shiftedAug k m := rfl
  rw [e, L.map_comp, Category.assoc, Category.assoc,
    ← Localization.isoOfHom_hom L (qis k) _ (shiftedAug_qis k m), Iso.hom_inv_id_assoc,
    ← L.map_comp]
  have comp : liftF ≫ shiftRepresentative m n g ≫ shiftedAug k (m+n) =
      baseMap (m+n) (readCycle (m+n) (evenCompose m n f g)) :=
    Subtype.ext (LinearMap.ext fun x => congrArg (proj k) (even_commute n m g f x))
  rw [comp]

/-- Composition of roofs in the localization computes the signed quotient product. -/
theorem classEquiv_product (f g : cycles k 2) :
    classEquiv L 1 (cl k g) ≫ yonedaTranslated L 1 1 f =
      classEquiv L 2 (product k (cl k f) (cl k g)) := by
  rw [classEquiv_mul]
  have e : evenCompose 1 1 g f = compose k f g :=
    Subtype.ext (LinearMap.ext (even_commute 1 1 g f))
  exact congrArg (fun y : cycles k 4 => classEquiv L 2 (cl k y)) e

/-- The identity identifies the shifted point with its restriction. -/
def pointRestriction (t : k) (n : ℕ) : point k n ≅ (restrictFunctor t).obj (point k n) where
  hom := ⟨LinearMap.id, fun _ _ h => h, fun x => (smul_zero t).symm, fun _ => rfl⟩
  inv := ⟨LinearMap.id, fun _ _ h => h, fun x => smul_zero t, fun _ => rfl⟩

theorem lift_over_point (t : k) :
    augmentation k ≫ (pointRestriction t 0).hom =
      liftRestriction t ≫ (restrictFunctor t).map (augmentation k) :=
  Subtype.ext (LinearMap.ext fun x => (chainLift_aug t x).symm)

theorem lift_over_class (t : k) (n : ℕ) (x : H k (2*n)) :
    baseMap n (readClass n (restrictClass t n x)) ≫ (pointRestriction t n).hom =
      liftRestriction t ≫ (restrictFunctor t).map (baseMap n (readClass n x)) := by
  have h : readClass n (restrictClass t n x) = restrictBase t (readClass n x) := by
    apply (evenHom k n).injective
    exact (yonedaCoord k n).apply_symm_apply _
  rw [h]
  rfl

theorem classEquiv_fac (n : ℕ) (x : H k (2*n)) :
    L.map (augmentation k) ≫ classEquiv L n x = L.map (baseMap n (readClass n x)) := by
  refine Quotient.inductionOn x (fun f => ?_)
  change L.map (augmentation k) ≫ classEquiv L n (cl k f) = _
  rw [classEquiv_cl, ← Localization.isoOfHom_hom L (qis k) _ (augmentation_qis k),
    Iso.hom_inv_id_assoc]
  rfl

theorem restriction_inverts (t : k) :
    (qis k).IsInvertedBy (restrictFunctor t ⋙ L) :=
  fun _ _ f h => Localization.inverts L (qis k) _ ((restrict_qis t f).mpr h)

def derivedRestriction (t : k) : D ⥤ D :=
  Localization.lift _ (restriction_inverts L t) L

def pointIso (t : k) (n : ℕ) :
    L.obj (point k n) ≅ (derivedRestriction L t).obj (L.obj (point k n)) :=
  (L.mapIso (pointRestriction t n)) ≪≫
    ((Localization.fac _ (restriction_inverts L t) L).app (point k n)).symm

theorem restriction_square (t : k) (n : ℕ) (x : H k (2*n)) :
    (pointIso L t 0).hom ≫ (derivedRestriction L t).map (classEquiv L n x) =
      classEquiv L n (restrictClass t n x) ≫ (pointIso L t n).hom := by
  let α := (Localization.fac _ (restriction_inverts L t) L).inv
  have nat {X Y : DG k} (f : X ⟶ Y) :
      L.map ((restrictFunctor t).map f) ≫ α.app Y =
        α.app X ≫ (derivedRestriction L t).map (L.map f) := α.naturality f
  haveI := Localization.inverts L (qis k) _ (augmentation_qis k)
  apply (cancel_epi (L.map (augmentation k))).mp
  change L.map (augmentation k) ≫ (L.map (pointRestriction t 0).hom ≫ α.app _) ≫ _ =
    L.map (augmentation k) ≫ _ ≫ L.map (pointRestriction t n).hom ≫ α.app _
  rw [← Category.assoc (L.map (augmentation k)) (classEquiv L n _), classEquiv_fac,
    ← Category.assoc (L.map (baseMap n _)), ← L.map_comp, lift_over_class, L.map_comp,
    Category.assoc, Category.assoc, nat,
    ← Category.assoc (L.map (augmentation k)), ← L.map_comp, lift_over_point, L.map_comp,
    Category.assoc, ← Category.assoc (L.map ((restrictFunctor t).map (augmentation k))), nat,
    Category.assoc, ← Functor.map_comp, classEquiv_fac]

end
end GLCSpectral
