import GLCExteriorSplit

/-! The actual graded exterior chain complex, with the split-coordinate
isomorphism to a signed cone; no exactness assumptions are used here. -/
open CategoryTheory CategoryTheory.Limits ExteriorAlgebra GLCKoszulExterior GLCExteriorSplit
namespace GLCExteriorComplex
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

variable {R : Type u} [CommRing R]
variable {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

abbrev Obj (R : Type u) [CommRing R] (V : Type u) [AddCommGroup V] [Module R V] (i : ℕ) :=
  ModuleCat.of R (grade R V i)

def diff (l : Module.Dual R V) (i : ℕ) :
    grade R V (i+1) →ₗ[R] grade R V i :=
  ((D l).comp (Submodule.subtype _)).codRestrict _ (fun x => (D_grade l x.property).1)

theorem diff_apply (l : Module.Dual R V) (i : ℕ) (x : grade R V (i+1)) :
    (diff l i x : E R V) = D l x := rfl

theorem diff_square (l : Module.Dual R V) (i : ℕ) (x : grade R V (i+2)) :
    diff l i (diff l (i+1) x) = 0 := Subtype.ext (D_square l x)

def complex (l : Module.Dual R V) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (Obj R V) (fun i => ModuleCat.ofHom (diff l i)) (by
    intro i
    apply ModuleCat.hom_ext
    exact LinearMap.ext (diff_square l i))

theorem differential (l : Module.Dual R V) (i : ℕ) :
    (complex l).d (i+1) i = ModuleCat.ofHom (diff l i) :=
  ChainComplex.of_d _ _ _ i

theorem grade_map_diff (f : V →ₗ[R] W) (l : Module.Dual R W)
    (i : ℕ) (x : grade R V (i+1)) :
    diff l i (gradeMap f (i+1) x) = gradeMap f i (diff (l.comp f) i x) :=
  Subtype.ext (D_map f l x)

def complexIso (e : V ≃ₗ[R] W) (l : Module.Dual R W) :
    complex (l.comp e.toLinearMap) ≅ complex l :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (gradeMapEquiv e i).toModuleIso) (by
      intro i j hij
      have h : i = j+1 := by change j+1 = i at hij; exact hij.symm
      subst i
      rw [differential,differential]
      apply ModuleCat.hom_ext
      exact LinearMap.ext (grade_map_diff e.toLinearMap l j))

/-- Degree zero consists precisely of scalars, with the actual scalar
inclusion as inverse, even over rings with zero divisors. -/
def scalarGradeMap : R →ₗ[R] grade R V 0 :=
  (Algebra.linearMap R (E R V)).codRestrict _ (fun r => by
    change algebraMap R (E R V) r ∈ (LinearMap.range (ι R : V →ₗ[R] E R V)) ^ 0
    rw [pow_zero]
    exact ⟨r, by rw [LinearMap.toSpanSingleton_apply, Algebra.algebraMap_eq_smul_one]⟩)

def scalarRead : grade R V 0 →ₗ[R] R :=
  (ExteriorAlgebra.algebraMapInv (R:=R) (M:=V)).toLinearMap.comp (Submodule.subtype _)

theorem scalarRead_write (r : R) : scalarRead (V:=V) (scalarGradeMap (V:=V) r) = r :=
  ExteriorAlgebra.algebraMap_leftInverse V r

theorem scalarWrite_read (x : grade R V 0) :
    scalarGradeMap (V:=V) (scalarRead x) = x := by
  apply Subtype.ext
  obtain ⟨a,ha⟩ := x
  change a ∈ (LinearMap.range (ι R : V →ₗ[R] E R V)) ^ 0 at ha
  rw [pow_zero] at ha
  obtain ⟨r,hr⟩ := ha
  rw [LinearMap.toSpanSingleton_apply, ← Algebra.algebraMap_eq_smul_one] at hr
  change algebraMap R (E R V) (ExteriorAlgebra.algebraMapInv a) = a
  rw [← hr, ExteriorAlgebra.algebraMap_leftInverse]

def scalarEquiv : grade R V 0 ≃ₗ[R] R :=
  LinearEquiv.ofLinear scalarRead scalarGradeMap
    (LinearMap.ext scalarRead_write) (LinearMap.ext scalarWrite_read)

theorem higher_grade_zero [Subsingleton V] (i : ℕ) (x : grade R V (i+1)) : x = 0 := by
  apply Subtype.ext
  have hr : LinearMap.range (ι R : V →ₗ[R] E R V) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    ext v
    rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply]
  have hx := x.property
  change (x : E R V) ∈ (LinearMap.range (ι R : V →ₗ[R] E R V)) ^ (i+1) at hx
  rw [hr, pow_succ, Submodule.mul_bot] at hx
  exact hx

def zeroRankIso (l : Module.Dual R (Fin 0 → R)) :
    complex l ≅ (ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => by
    cases i with
    | zero => exact scalarEquiv.toModuleIso
    | succ i =>
      haveI : Subsingleton (grade R (Fin 0 → R) (i+1)) :=
        ⟨fun x y => (higher_grade_zero i x).trans (higher_grade_zero i y).symm⟩
      exact (ModuleCat.isZero_of_subsingleton (Obj R (Fin 0 → R) (i+1))).iso
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega))) (by
    intro i j hij
    have h : i = j+1 := by change j+1 = i at hij; exact hij.symm
    subst i
    have hz : IsZero ((complex l).X (j+1)) := by
      change IsZero (Obj R (Fin 0 → R) (j+1))
      haveI : Subsingleton (grade R (Fin 0 → R) (j+1)) :=
        ⟨fun x y => (higher_grade_zero j x).trans (higher_grade_zero j y).symm⟩
      exact ModuleCat.isZero_of_subsingleton _
    exact hz.eq_of_src _ _)

section Cone

variable (P : ChainComplex (ModuleCat.{u} R) ℕ) (r : R)

abbrev X (i : ℕ) := P.X i
abbrev d (i : ℕ) := (P.d (i+1) i).hom

def terms : ℕ → ModuleCat.{u} R
  | 0 => X P 0
  | i+1 => ModuleCat.of R (X P (i+1) × X P i)

def first : X P 1 × X P 0 →ₗ[R] X P 0 :=
  (d P 0).coprod (r • LinearMap.id)

def upper (i : ℕ) : X P (i+2) × X P (i+1) →ₗ[R] X P (i+1) × X P i :=
  ((d P (i+1)).comp (LinearMap.fst R _ _) + r • LinearMap.snd R _ _).prod
    (-(d P i).comp (LinearMap.snd R _ _))

theorem first_apply (x : X P 1) (y : X P 0) :
    first P r (x,y) = d P 0 x + r • y := rfl

theorem upper_apply (i : ℕ) (x : X P (i+2)) (y : X P (i+1)) :
    upper P r i (x,y) = (d P (i+1) x + r • y, -d P i y) := rfl

def arrow : ∀ i : ℕ, terms P (i+1) ⟶ terms P i
  | 0 => ModuleCat.ofHom (first P r)
  | i+1 => ModuleCat.ofHom (upper P r i)

theorem d_d (i : ℕ) (x : X P (i+2)) : d P i (d P (i+1) x) = 0 :=
  congrArg (fun f : X P (i+2) ⟶ X P i => f x) (P.d_comp_d (i+2) (i+1) i)

theorem arrow_square (i : ℕ) : arrow P r (i+1) ≫ arrow P r i = 0 := by
  cases i with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change first P r (upper P r 0 (x,y)) = 0
    rw [upper_apply,first_apply,map_add,map_smul,d_d,zero_add,smul_neg,add_neg_cancel]
  | succ i =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x,y⟩
    change upper P r i (upper P r (i+1) (x,y)) = 0
    rw [upper_apply,upper_apply,map_add,map_smul,d_d,zero_add,smul_neg,add_neg_cancel,
      map_neg,d_d,neg_zero,neg_zero]
    rfl

def cone : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (terms P) (arrow P r) (arrow_square P r)

theorem cone_diff (i : ℕ) : (cone P r).d (i+1) i = arrow P r i :=
  ChainComplex.of_d _ _ _ i

theorem cone_resolution {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    cone Q.complex r = GLCRegularQuotientResolution.complex Q r := rfl

end Cone

section Split

variable (p : Module.Dual R V) (v : V) (hv : p v = 1) (l : Module.Dual R V)

def splitComponent (i : ℕ) :
    (cone (complex (l.comp (incl p))) (l v)).X i ≅ (complex l).X i :=
  match i with
  | 0 => (zeroEquiv p v hv).symm.toModuleIso
  | j+1 => (gradeEquiv p v hv j).symm.toModuleIso

theorem splitComponent_zero (a : grade R (K p) 0) :
    (show grade R V 0 from (splitComponent p v hv l 0).hom a).val = ExteriorAlgebra.map (incl p) a := rfl

theorem splitComponent_succ (i : ℕ) (a : grade R (K p) (i+1)) (b : grade R (K p) i) :
    (show grade R V (i+1) from (splitComponent p v hv l (i+1)).hom (a,b)).val = assemble p v (a,b) := rfl

theorem first_split (a : grade R (K p) 1) (b : grade R (K p) 0) :
    D l (assemble p v (a,b)) =
      ExteriorAlgebra.map (incl p) (D (l.comp (incl p)) a + l v • b) := by
  rw [D_assemble,assemble_apply,(D_grade (l.comp (incl p)) b.property).2 rfl,neg_zero,
    map_zero,mul_zero,add_zero]

/-- This is an isomorphism of the actual chain complexes, in all degrees. -/
def splitIso : cone (complex (l.comp (incl p))) (l v) ≅ complex l :=
  HomologicalComplex.Hom.isoOfComponents (splitComponent p v hv l) (by
    intro i j hij
    have h : i = j+1 := by change j+1 = i at hij; exact hij.symm
    subst i
    rw [cone_diff,differential]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    cases j with
    | zero =>
      intro z
      change grade R (K p) 1 × grade R (K p) 0 at z
      rcases z with ⟨a,b⟩
      apply Subtype.ext
      exact first_split p v l a b
    | succ j =>
      intro z
      change grade R (K p) (j+2) × grade R (K p) (j+1) at z
      rcases z with ⟨a,b⟩
      apply Subtype.ext
      change D l (assemble p v (a,b)) =
        assemble p v ((show grade R (K p) (j+1) from
          (upper (complex (l.comp (incl p))) (l v) j (a,b)).1).val,
          (show grade R (K p) j from (upper (complex (l.comp (incl p))) (l v) j (a,b)).2).val)
      rw [upper_apply]
      unfold d
      rw [differential,differential]
      exact D_assemble p v l a b)

end Split

section ConeCongr

variable {P Q : ChainComplex (ModuleCat.{u} R) ℕ} (e : P ≅ Q) (r : R)

def coneComponent (i : ℕ) : (cone P r).X i ≅ (cone Q r).X i :=
  match i with
  | 0 => HomologicalComplex.Hom.isoApp e 0
  | j+1 => ((HomologicalComplex.Hom.isoApp e (j+1)).toLinearEquiv.prodCongr
      (HomologicalComplex.Hom.isoApp e j).toLinearEquiv).toModuleIso

theorem chain_comm (i : ℕ) (x : X P (i+1)) :
    d Q i (e.hom.f (i+1) x) = e.hom.f i (d P i x) := by
  exact congrArg (fun f : X P (i+1) ⟶ X Q i => f x) (e.hom.comm (i+1) i)

def coneCongr : cone P r ≅ cone Q r :=
  HomologicalComplex.Hom.isoOfComponents (coneComponent e r) (by
    intro i j hij
    have h : i = j+1 := by change j+1 = i at hij; exact hij.symm
    subst i
    rw [cone_diff,cone_diff]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    cases j with
    | zero =>
      rintro ⟨a,b⟩
      change first Q r (e.hom.f 1 a,e.hom.f 0 b) = e.hom.f 0 (first P r (a,b))
      rw [first_apply,first_apply,chain_comm,map_add,map_smul]
    | succ j =>
      rintro ⟨a,b⟩
      change upper Q r j (e.hom.f (j+2) a,e.hom.f (j+1) b) =
        (e.hom.f (j+1) (upper P r j (a,b)).1,e.hom.f j (upper P r j (a,b)).2)
      rw [upper_apply,upper_apply,chain_comm,chain_comm,map_add,map_smul,map_neg])

end ConeCongr

section Coordinate

variable {n : ℕ} (l : Module.Dual R (Fin (n+1) → R))

def prefixDual : Module.Dual R (Fin n → R) :=
  (l.comp (incl (lastDual R n))).comp (kerLastEquiv R n).symm.toLinearMap

theorem prefixDual_apply (x : Fin n → R) :
    prefixDual l x = l (Fin.snoc x 0) := rfl

def coordinateSplitIso : cone (complex (prefixDual l)) (l (lastAxis R n)) ≅ complex l :=
  coneCongr (complexIso (kerLastEquiv R n).symm (l.comp (incl (lastDual R n))))
    (l (lastAxis R n)) ≪≫ splitIso (lastDual R n) (lastAxis R n) (lastDual_axis R n) l

theorem prefixDual_axis (j : Fin n) :
    prefixDual l (Pi.single j 1) = l (Pi.single j.castSucc 1) := by
  rw [prefixDual_apply]
  congr 1
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [Fin.snoc_last]; simp [Pi.single_apply,Fin.castSucc_ne_last]
  · rw [Fin.snoc_castSucc]; simp [Pi.single_apply,Fin.castSucc_inj]

end Coordinate

/-- Move a genuine projective resolution across an isomorphism of chain
complexes, keeping its augmentation and quasi-isomorphism. -/
def rebase {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (e : C ≅ P.complex) :
    ProjectiveResolution M where
  complex := C
  projective i := Projective.of_iso (HomologicalComplex.Hom.isoApp e i).symm (P.projective i)
  π := e.hom ≫ P.π
  quasiIso := by infer_instance

section Regular

open RingTheory.Sequence GLCKoszulIteration

def values {n : ℕ} (l : Module.Dual R (Fin n → R)) : List R :=
  (List.finRange n).map (fun j => l (Pi.single j 1))

theorem values_zero (l : Module.Dual R (Fin 0 → R)) : values l = [] := rfl

theorem values_succ {n : ℕ} (l : Module.Dual R (Fin (n+1) → R)) :
    values l = values (prefixDual l) ++ [l (lastAxis R n)] := by
  rw [values,List.finRange_succ_last,List.map_append,List.map_map]
  congr 1
  · unfold values
    apply List.map_congr_left
    intro j hj
    exact (prefixDual_axis l j).symm

def snocQuotIso (rs : List R) (r : R) :
    ModuleCat.of R (QuotSMulTop r (listQuot (ModuleCat.of R R) rs)) ≅
      listQuot (ModuleCat.of R R) (rs ++ [r]) :=
  ((Submodule.quotOfListConsSMulTopEquivQuotSMulTopOuter R r rs).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by
      rw [Ideal.ofList_cons, Ideal.ofList_append,Ideal.ofList_singleton,sup_comm])).toModuleIso

set_option linter.unusedVariables false in
/-- The actual exterior complex is a genuine projective resolution for
every weakly regular coordinate list over any commutative ring. -/
def exteriorResolutionData : ∀ {n : ℕ} (l : Module.Dual R (Fin n → R))
    (h : IsWeaklyRegular R (values l)), {P : ProjectiveResolution (listQuot (ModuleCat.of R R) (values l)) // P.complex = complex l}
  | 0, l, h => by
    let P := transport (ringResolution (R:=R))
      (nilIso (ModuleCat.of R R) ≪≫ eqToIso (congrArg (listQuot (ModuleCat.of R R)) (values_zero l).symm))
    exact ⟨rebase P (complex l) (zeroRankIso l), rfl⟩
  | n+1, l, h => by
    have hp := (isWeaklyRegular_append_iff R (values (prefixDual l)) [l (lastAxis R n)]).mp
      ((values_succ l) ▸ h)
    let P := exteriorResolutionData (prefixDual l) hp.1
    let Q := GLCRegularQuotientResolution.resolution P.val (l (lastAxis R n))
      ((isWeaklyRegular_singleton_iff _ _).1 hp.2)
    let Q' := transport Q (snocQuotIso (values (prefixDual l)) (l (lastAxis R n)) ≪≫
      eqToIso (congrArg (listQuot (ModuleCat.of R R)) (values_succ l).symm))
    let e : Q'.complex ≅ complex l :=
      (eqToIso (cone_resolution (l (lastAxis R n)) P.val).symm) ≪≫
        coneCongr (eqToIso P.property) (l (lastAxis R n)) ≪≫ coordinateSplitIso l
    exact ⟨rebase Q' (complex l) e.symm,rfl⟩

def exteriorResolution {n : ℕ} (l : Module.Dual R (Fin n → R))
    (h : IsWeaklyRegular R (values l)) : ProjectiveResolution (listQuot (ModuleCat.of R R) (values l)) :=
  (exteriorResolutionData l h).val

theorem exteriorResolution_complex {n : ℕ} (l : Module.Dual R (Fin n → R))
    (h : IsWeaklyRegular R (values l)) : (exteriorResolution l h).complex = complex l :=
  (exteriorResolutionData l h).property

end Regular

section Torus

open GLCKoszulIteration GLCKoszulExterior

variable (k : Type u) [Field k] (n : ℕ)

theorem torus_values :
    values (scalarFunctional k n) = coords k n := by
  unfold values coords
  apply List.map_congr_left
  intro j hj
  exact scalarFunctional_axis k n j

theorem torus_values_regular :
    RingTheory.Sequence.IsWeaklyRegular (A k n) (values (scalarFunctional k n)) := by
  rw [torus_values]
  exact (coords_regular k n).toIsWeaklyRegular

/-- The actual augmentation residue has a projective resolution on the
graded exterior algebra over the Laurent ring. -/
def torusResolution : ProjectiveResolution (torusResidue k n) :=
  transport (exteriorResolution (scalarFunctional k n) (torus_values_regular k n))
    (eqToIso (congrArg (listQuot (ModuleCat.of (A k n) (A k n))) (torus_values k n)) ≪≫ quotientIso k n)

set_option maxHeartbeats 3000000 in
theorem torusResolution_complex :
    (torusResolution k n).complex = complex (scalarFunctional k n) := by
  unfold torusResolution transport
  exact exteriorResolution_complex (scalarFunctional k n) (torus_values_regular k n)

end Torus
end
end GLCExteriorComplex
