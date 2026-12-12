import GLCDgMappingShift

/-!
# Simultaneous shifts as strict dg functors

Simultaneously shifting the source and target of an n-cochain by a
requires the factor (-1)^(a*n) to preserve the Hom differential.
The resulting functor acts on complexes, not just on H⁰.
-/

open CategoryTheory CochainComplex.HomComplex
set_option warningAsError true

universe r v u

namespace GLCFoundations

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable (R : Type r) [CommRing R] [Linear R A]
variable {F G H : CochainComplex A ℤ}

private def signedShiftLinear (a n : ℤ) :
    Cochain F G n →ₗ[R] Cochain (F⟦a⟧) (G⟦a⟧) n where
  toFun z := (a*n).negOnePow • z.shift a
  map_add' x y := by rw [Cochain.shift_add, smul_add]
  map_smul' r z := by rw [Cochain.shift_smul, smul_comm, RingHom.id_apply]

/-- The signed map on the entire linear Hom complex. -/
def dgShiftHomMap (F G : CochainComplex A ℤ) (a : ℤ) :
    linearHomComplex R F G ⟶ linearHomComplex R (F⟦a⟧) (G⟦a⟧) where
  f n := ModuleCat.ofHom (signedShiftLinear R a n)
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    ext z
    change δ i (i+1) ((a*i).negOnePow • z.shift a) =
      (a*(i+1)).negOnePow • (δ i (i+1) z).shift a
    rw [δ_units_smul, Cochain.δ_shift, smul_smul, mul_add, mul_one, Int.negOnePow_add]

/-- Its action on an n-cochain includes the sign imposed by the shift. -/
@[simp] theorem dgShiftHomMap_apply (a n : ℤ) (z : Cochain F G n) :
    ((dgShiftHomMap R F G a).f n).hom z = (a*n).negOnePow • z.shift a := rfl

private theorem cochain_shift_comp (a : ℤ) {p q n : ℤ}
    (x : Cochain F G p) (y : Cochain G H q) (h : p+q=n) :
    (x.comp y h).shift a = (x.shift a).comp (y.shift a) h := by
  ext i j hij
  rw [Cochain.shift_v',
    Cochain.comp_v _ _ h i (i+p) j rfl (by omega),
    Cochain.shift_v', Cochain.shift_v',
    Cochain.comp_v _ _ h (i+a) (i+p+a) (j+a) (by omega) (by omega)]

/-- On chain maps the sign is one, and the map is Mathlib's ordinary shift. -/
theorem dgShiftHomMap_ofHom (a : ℤ) (f : F ⟶ G) :
    ((dgShiftHomMap R F G a).f 0).hom (Cochain.ofHom f) =
      Cochain.ofHom ((CategoryTheory.shiftFunctor (CochainComplex A ℤ) a).map f) := by
  rw [dgShiftHomMap_apply, mul_zero, Int.negOnePow_zero, one_smul]
  change (Cochain.ofHom f).shift a =
    Cochain.ofHom ((CategoryTheory.shiftFunctor (CochainComplex A ℤ) a).map f)
  ext i
  simp only [Cochain.shift_v', Cochain.ofHom_v, CochainComplex.shiftFunctor_map_f']

/-- Simultaneous signed shift is strict: it preserves units and all graded composites. -/
def cochainDgShift (a : ℤ) : DgModel.StrictFunctor
    (cochainDgModel (A := A) R) (cochainDgModel (A := A) R) where
  obj F := F⟦a⟧
  map F G := dgShiftHomMap R F G a
  map_id F := by
    change ((dgShiftHomMap R F F a).f 0).hom (Cochain.ofHom (𝟙 F)) =
      Cochain.ofHom (𝟙 (F⟦a⟧))
    rw [dgShiftHomMap_ofHom, CategoryTheory.Functor.map_id]
  map_comp {F G H p q n} h x y := by
    change ((dgShiftHomMap R F H a).f n).hom (x.comp y h) =
      (((dgShiftHomMap R F G a).f p).hom x).comp (((dgShiftHomMap R G H a).f q).hom y) h
    rw [dgShiftHomMap_apply, dgShiftHomMap_apply, dgShiftHomMap_apply,
      cochain_shift_comp, Cochain.units_smul_comp, Cochain.comp_units_smul, smul_smul,
      ← Int.negOnePow_add, ← mul_add, h]

private noncomputable def signedShiftLinearEquiv (a n : ℤ) :
    Cochain F G n ≃ₗ[R] Cochain (F⟦a⟧) (G⟦a⟧) n := by
  let c := a * (a - 1) / 2
  let e := (Cochain.rightShiftLinearEquiv R F G n a (n-a) (by omega)).trans
    (Cochain.leftShiftLinearEquiv R F (G⟦a⟧) (n-a) a n (by omega))
  have hs (z : Cochain F G n) : signedShiftLinear R a n z = c.negOnePow • e z := by
    change (a*n).negOnePow • z.shift a =
      c.negOnePow • (z.rightShift a (n-a) (by omega)).leftShift a n (by omega)
    rw [Cochain.leftShift_rightShift]
    change _ = c.negOnePow • (a*n+c).negOnePow • z.shift a
    rw [Int.negOnePow_add, smul_smul, mul_left_comm, Int.units_mul_self, mul_one]
  have hs' (z : Cochain (F⟦a⟧) (G⟦a⟧) n) : c.negOnePow • (c.negOnePow • z) = z := by
    rw [smul_smul, Int.units_mul_self, one_smul]
  let v : Cochain F G n ≃ Cochain (F⟦a⟧) (G⟦a⟧) n :=
    { toFun := fun z => c.negOnePow • e z
      invFun := fun w => e.symm (c.negOnePow • w)
      left_inv := fun z => by simp only [hs', e.symm_apply_apply]
      right_inv := fun w => by simp only [e.apply_symm_apply, hs'] }
  refine LinearEquiv.ofBijective (signedShiftLinear R a n) ?_
  have hv : ⇑(signedShiftLinear R a n) = ⇑v := funext hs
  rw [hv]
  exact v.bijective

/-- The strict dg shift is an isomorphism on every full Hom complex. -/
theorem dgShiftHomMap_isIso (F G : CochainComplex A ℤ) (a : ℤ) :
    IsIso (dgShiftHomMap R F G a) := by
  letI (n : ℤ) : IsIso ((dgShiftHomMap R F G a).f n) :=
    (signedShiftLinearEquiv (R := R) (F := F) (G := G) a n).toModuleIso.isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Every object is a shift of an opposite shift up to an actual chain
isomorphism. Together with the Hom isomorphisms this gives a dg quasi-equivalence. -/
theorem cochainDgShift_isQuasiEquivalence (a : ℤ) :
    (cochainDgShift (A := A) R a).IsQuasiEquivalence := by
  constructor
  · intro F G
    letI := dgShiftHomMap_isIso R F G a
    change QuasiIso (dgShiftHomMap R F G a)
    infer_instance
  · constructor
    intro K
    let K' : CochainComplex A ℤ := K
    let D := cochainDgModel (A := A) R
    let S := cochainHZeroComparison (A := A) R
    let Q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
    let e := (shiftFunctorCompIsoId (CochainComplex A ℤ) (-a) a (neg_add_cancel a)).app K'
    exact ⟨D.hZeroObj (K'⟦-a⟧), ⟨S.preimageIso (Q.mapIso e)⟩⟩

end GLCFoundations
