import GLCDgShiftFunctor

/-!
# Comparison of composite signed dg shifts

Mathlib's canonical shift-by-sum comparison is natural for arbitrary
graded cochains, not only for maps in degree zero. The proof checks
both the component reindexing and the two degree-dependent signs.
-/

open CategoryTheory CochainComplex.HomComplex
set_option warningAsError true

universe r v u

namespace GLCFoundations

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable (R : Type r) [CommRing R] [Linear R A]
variable {F G : CochainComplex A ℤ} {n : ℤ}

private theorem cochain_reindex (z : Cochain F G n) {i i' j j' : ℤ}
    (hi : i = i') (hj : j = j') (h : i+n=j) (h' : i'+n=j') :
    (F.XIsoOfEq hi).hom ≫ z.v i' j' h' = z.v i j h ≫ (G.XIsoOfEq hj).hom := by
  subst i' j'
  simp

/-- The canonical comparison from a composite shift to the shift by the sum. -/
def dgShiftAddIso (F : CochainComplex A ℤ) (a b : ℤ) :
    (F⟦a⟧)⟦b⟧ ≅ F⟦a+b⟧ :=
  ((shiftFunctorAdd (CochainComplex A ℤ) a b).app F).symm

private theorem cochain_shiftAdd_naturality (a b : ℤ) (z : Cochain F G n) :
    (Cochain.ofHom (dgShiftAddIso F a b).hom).comp (z.shift (a+b)) (zero_add n) =
      ((z.shift a).shift b).comp (Cochain.ofHom (dgShiftAddIso G a b).hom) (add_zero n) := by
  ext i j hij
  rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v,
    Cochain.ofHom_v, Cochain.ofHom_v, Cochain.shift_v', Cochain.shift_v', Cochain.shift_v']
  change (((shiftFunctorAdd (CochainComplex A ℤ) a b).inv.app F).f i) ≫ _ =
    _ ≫ (((shiftFunctorAdd (CochainComplex A ℤ) a b).inv.app G).f j)
  rw [CochainComplex.shiftFunctorAdd_inv_app_f, CochainComplex.shiftFunctorAdd_inv_app_f]
  exact cochain_reindex z _ _ _ _

/-- Mathlib's shift-by-sum comparison is natural on all signed graded maps. -/
theorem dgShiftAddIso_naturality (a b : ℤ) (z : Cochain F G n) :
    (Cochain.ofHom (dgShiftAddIso F a b).hom).comp
      (((dgShiftHomMap R F G (a+b)).f n).hom z) (zero_add n) =
    (((dgShiftHomMap R (F⟦a⟧) (G⟦a⟧) b).f n).hom
      (((dgShiftHomMap R F G a).f n).hom z)).comp
      (Cochain.ofHom (dgShiftAddIso G a b).hom) (add_zero n) := by
  simp only [dgShiftHomMap_apply, Cochain.shift_units_smul, Cochain.comp_units_smul,
    Cochain.units_smul_comp, smul_smul]
  rw [add_mul, Int.negOnePow_add, mul_comm (a*n).negOnePow (b*n).negOnePow,
    cochain_shiftAdd_naturality]

/-- The inverse comparison is natural in the reverse direction, on all grades. -/
theorem dgShiftAddIso_inv_naturality (a b : ℤ) (z : Cochain F G n) :
    (Cochain.ofHom (dgShiftAddIso F a b).inv).comp
      (((dgShiftHomMap R (F⟦a⟧) (G⟦a⟧) b).f n).hom
        (((dgShiftHomMap R F G a).f n).hom z)) (zero_add n) =
    (((dgShiftHomMap R F G (a+b)).f n).hom z).comp
      (Cochain.ofHom (dgShiftAddIso G a b).inv) (add_zero n) := by
  let sf := Cochain.ofHom (dgShiftAddIso F a b).hom
  let si := Cochain.ofHom (dgShiftAddIso F a b).inv
  let tf := Cochain.ofHom (dgShiftAddIso G a b).hom
  let ti := Cochain.ofHom (dgShiftAddIso G a b).inv
  let u := ((dgShiftHomMap R F G (a+b)).f n).hom z
  let v := ((dgShiftHomMap R (F⟦a⟧) (G⟦a⟧) b).f n).hom (((dgShiftHomMap R F G a).f n).hom z)
  have e : sf.comp u (zero_add n) = v.comp tf (add_zero n) := dgShiftAddIso_naturality R a b z
  have hi : si.comp sf (zero_add 0) = Cochain.ofHom (𝟙 (F⟦a+b⟧)) := by
    dsimp only [si, sf]
    rw [← Cochain.ofHom_comp, Iso.inv_hom_id]
  have hj : tf.comp ti (zero_add 0) = Cochain.ofHom (𝟙 ((G⟦a⟧)⟦b⟧)) := by
    dsimp only [ti, tf]
    rw [← Cochain.ofHom_comp, Iso.hom_inv_id]
  have eq := congrArg (fun w => (si.comp w (zero_add n)).comp ti (add_zero n)) e
  change (si.comp (sf.comp u (zero_add n)) (zero_add n)).comp ti (add_zero n) =
    (si.comp (v.comp tf (add_zero n)) (zero_add n)).comp ti (add_zero n) at eq
  rw [← Cochain.comp_assoc si sf u (zero_add 0) (zero_add n) (by omega), hi, Cochain.id_comp,
    ← Cochain.comp_assoc si v tf (zero_add n) (add_zero n) (by omega),
    Cochain.comp_assoc (si.comp v (zero_add n)) tf ti (add_zero n) (zero_add 0) (by omega),
    hj, Cochain.comp_id] at eq
  exact eq.symm

/-- The canonical comparison for the zero shift. -/
def dgShiftZeroIso (F : CochainComplex A ℤ) : F⟦(0 : ℤ)⟧ ≅ F :=
  (shiftFunctorZero (CochainComplex A ℤ) ℤ).app F

/-- The zero-shift comparison also commutes with every graded map. -/
theorem dgShiftZeroIso_naturality (z : Cochain F G n) :
    (Cochain.ofHom (dgShiftZeroIso F).hom).comp z (zero_add n) =
      (((dgShiftHomMap R F G 0).f n).hom z).comp
        (Cochain.ofHom (dgShiftZeroIso G).hom) (add_zero n) := by
  rw [dgShiftHomMap_apply, zero_mul, Int.negOnePow_zero, one_smul]
  ext i j hij
  rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v,
    Cochain.ofHom_v, Cochain.ofHom_v, Cochain.shift_v']
  change (((shiftFunctorZero (CochainComplex A ℤ) ℤ).hom.app F).f i) ≫ _ =
    _ ≫ (((shiftFunctorZero (CochainComplex A ℤ) ℤ).hom.app G).f j)
  rw [CochainComplex.shiftFunctorZero_hom_app_f, CochainComplex.shiftFunctorZero_hom_app_f]
  exact cochain_reindex z _ _ _ _

/-- Sum comparison with a specified representative of the sum. -/
def dgShiftAddIsoOfEq (F : CochainComplex A ℤ) (a b c : ℤ) (h : a+b=c) :
    (F⟦a⟧)⟦b⟧ ≅ F⟦c⟧ :=
  ((shiftFunctorAdd' (CochainComplex A ℤ) a b c h).app F).symm

/-- The two ways of comparing three shifts agree as closed cochains,
including the action of the third dg shift on the first comparison. -/
theorem dgShiftAddIso_assoc (F : CochainComplex A ℤ) (a b c : ℤ) :
    (((dgShiftHomMap R ((F⟦a⟧)⟦b⟧) (F⟦a+b⟧) c).f 0).hom
      (Cochain.ofHom (dgShiftAddIso F a b).hom)).comp
      (Cochain.ofHom (dgShiftAddIso F (a+b) c).hom) (zero_add 0) =
    (Cochain.ofHom (dgShiftAddIso (F⟦a⟧) b c).hom).comp
      (Cochain.ofHom (dgShiftAddIsoOfEq F a (b+c) (a+b+c) (add_assoc a b c).symm).hom)
      (zero_add 0) := by
  rw [dgShiftHomMap_ofHom, ← Cochain.ofHom_comp, ← Cochain.ofHom_comp]
  exact congrArg Cochain.ofHom (shiftFunctorAdd_assoc_inv_app a b c F)

/-- The left unit comparison agrees with whiskering the zero comparison. -/
theorem dgShiftAddIso_zero_add (F : CochainComplex A ℤ) (a : ℤ) :
    Cochain.ofHom (dgShiftAddIsoOfEq F 0 a a (zero_add a)).hom =
      ((dgShiftHomMap R (F⟦(0 : ℤ)⟧) F a).f 0).hom
        (Cochain.ofHom (dgShiftZeroIso F).hom) := by
  rw [dgShiftHomMap_ofHom]
  exact congrArg Cochain.ofHom (shiftFunctorAdd'_zero_add_inv_app a F)

/-- The right unit comparison is the zero comparison on the shifted complex. -/
theorem dgShiftAddIso_add_zero (F : CochainComplex A ℤ) (a : ℤ) :
    Cochain.ofHom (dgShiftAddIsoOfEq F a 0 a (add_zero a)).hom =
      Cochain.ofHom (dgShiftZeroIso (F⟦a⟧)).hom :=
  congrArg Cochain.ofHom (shiftFunctorAdd'_add_zero_inv_app a F)

end GLCFoundations
