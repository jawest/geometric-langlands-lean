import GLCRegularQuotientResolution

/-! Iterated regular-quotient cones over the actual pinned regular-sequence
predicate. The construction is over any commutative ring and any initial
projective resolution. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Pointwise TensorProduct ZeroObject
namespace GLCKoszulIteration
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

open RingTheory.Sequence GLCRegularQuotientResolution Submodule
variable {R : Type u} [CommRing R]

abbrev listQuot (M : ModuleCat.{u} R) (l : List R) :=
  ModuleCat.of R (M ⧸ (Ideal.ofList l • ⊤ : Submodule R M))

/-- Transport only the augmentation of a projective resolution along an
isomorphism of its resolved object. Its complex is literally unchanged. -/
def transport {M N : ModuleCat.{u} R} (P : ProjectiveResolution M) (e : M ≅ N) :
    ProjectiveResolution N where
  complex := P.complex
  projective := P.projective
  π := P.π ≫ (ChainComplex.single₀ (ModuleCat.{u} R)).map e.hom
  quasiIso := by infer_instance

def nilIso (M : ModuleCat.{u} R) : M ≅ listQuot M [] :=
  (Submodule.quotEquivOfEqBot (Ideal.ofList ([] : List R) • (⊤ : Submodule R M))
    (by rw [Ideal.ofList_nil, bot_smul])).symm.toModuleIso

def consIso (M : ModuleCat.{u} R) (r : R) (l : List R) :
    listQuot (ModuleCat.of R (QuotSMulTop r M)) l ≅ listQuot M (r::l) :=
  (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r l).symm.toModuleIso

/-- The iterated cone, resolving the actual quotient by a weakly regular list.
No projective or free hypothesis is imposed on the resolved module itself. -/
def iterate (l : List R) {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (h : IsWeaklyRegular M l) : ProjectiveResolution (listQuot M l) :=
  match l with
  | [] => transport P (nilIso M)
  | r::rs =>
    let hr := (isWeaklyRegular_cons_iff M r rs).mp h
    transport (iterate rs (resolution P r hr.1) hr.2) (consIso M r rs)

theorem iterate_nil {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (h : IsWeaklyRegular M ([] : List R)) :
    (iterate [] P h).complex = P.complex := rfl

theorem iterate_cons {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
    (r : R) (l : List R) (h : IsWeaklyRegular M (r::l)) :
    (iterate (r::l) P h).complex =
      (iterate l (resolution P r ((isWeaklyRegular_cons_iff M r l).1 h).1)
        ((isWeaklyRegular_cons_iff M r l).1 h).2).complex := rfl

theorem iterate_length (l : List R) :
    ∀ {M : ModuleCat.{u} R} (P : ProjectiveResolution M)
      (h : IsWeaklyRegular M l) (N : ℕ), (∀ i > N, IsZero (P.complex.X i)) →
      ∀ i > N+l.length, IsZero ((iterate l P h).complex.X i) := by
  induction l with
  | nil =>
    intro M P h N hP i hi
    exact hP i (by simpa using hi)
  | cons r rs ih =>
    intro M P h N hP i hi
    rw [iterate_cons]
    let hr := (isWeaklyRegular_cons_iff M r rs).1 h
    exact ih (resolution P r hr.1) hr.2 (N+1) (resolution_length_bound P r hr.1 N hP) i (by
      simp only [List.length_cons] at hi
      omega)

theorem iterate_reduced (l : List R) (A : ModuleCat.{u} R)
    (hA : ∀ r ∈ l, ∀ a : A, r • a = 0) :
    ∀ {M : ModuleCat.{u} R} (P : ProjectiveResolution M) (h : IsWeaklyRegular M l),
      (∀ n, (F A).map (P.complex.d (n+1) n) = 0) →
      ∀ n, (F A).map ((iterate l P h).complex.d (n+1) n) = 0 := by
  induction l with
  | nil =>
    intro M P h hP n
    exact hP n
  | cons r rs ih =>
    intro M P h hP n
    rw [iterate_cons]
    let hr := (isWeaklyRegular_cons_iff M r rs).1 h
    exact ih (fun t ht => hA t (List.mem_cons_of_mem _ ht)) (resolution P r hr.1) hr.2
      (reduced_zero P r A (hA r (List.mem_cons_self ..)) hP) n

/-- The iterated complex computes actual Tor whenever the original reduced
differential vanishes and every scalar acts as zero on the coefficient module. -/
def actualTorTerms (l : List R) (A : ModuleCat.{u} R)
    (hA : ∀ r ∈ l, ∀ a : A, r • a = 0) {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) (h : IsWeaklyRegular M l)
    (hP : ∀ n, (F A).map (P.complex.d (n+1) n) = 0) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) n).obj A).obj (listQuot M l) ≅
      (F A).obj ((iterate l P h).complex.X n) := by
  let Q := iterate l P h
  let K := ((F A).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex
  have hf : ∀ i, K.d (i+1) i = 0 := iterate_reduced l A hA P h hP
  refine Q.isoLeftDerivedObj (F A) n ≪≫ ?_
  cases n with
  | zero =>
    exact K.homologyIsoSc' 1 0 0 (by simp) (by simp) ≪≫
      (ShortComplex.LeftHomologyData.ofZeros (K.sc' 1 0 0) (hf 0) (K.shape _ _ (by simp))).homologyIso
  | succ n =>
    exact K.homologyIsoSc' (n+2) (n+1) n (by simp) (by simp) ≪≫
      (ShortComplex.LeftHomologyData.ofZeros (K.sc' (n+2) (n+1) n) (hf _) (hf _)).homologyIso

theorem actualTor_high (l : List R) (A : ModuleCat.{u} R)
    {M : ModuleCat.{u} R} (P : ProjectiveResolution M) (h : IsWeaklyRegular M l)
    (N : ℕ) (hP : ∀ i > N, IsZero (P.complex.X i)) (i : ℕ) (hi : N+l.length < i) :
    IsZero (((Tor (ModuleCat.{u} R) i).obj A).obj (listQuot M l)) := by
  let Q := iterate l P h
  let K := ((F A).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex
  have hz : IsZero (K.X i) := (F A).map_isZero (iterate_length l P h N hP i hi)
  have he : IsZero (K.homology i) := by
    apply (K.exactAt_iff_isZero_homology i).1
    apply (HomologicalComplex.exactAt_iff K i).2
    exact ShortComplex.exact_of_isZero_X₂ _ hz
  exact he.of_iso (Q.isoLeftDerivedObj (F A) i)

section Pascal
variable (A : ModuleCat.{u} R)

abbrev copies (m : ℕ) := ModuleCat.of R (Fin m → A)

def combineCopies (a b : ℕ) :
    ModuleCat.of R ((Fin a → A) × (Fin b → A)) ≅ copies A (a+b) :=
  ((LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) R A).symm ≪≫ₗ
    LinearEquiv.piCongrLeft' R (fun _ : Fin a ⊕ Fin b => A) finSumFinEquiv).toModuleIso

def binomialStep {M : ModuleCat.{u} R} (P : ProjectiveResolution M) (r : R)
    (hr : IsSMulRegular M r) (m : ℕ)
    (hP : ∀ i, (F A).obj (P.complex.X i) ≅ copies A (m.choose i)) (i : ℕ) :
    (F A).obj ((resolution P r hr).complex.X i) ≅ copies A ((m+1).choose i) := by
  cases i with
  | zero =>
    simpa only [Nat.choose_zero_right] using hP 0
  | succ n =>
    let e₁ := hP (n+1)
    let e₂ := hP n
    let eq : m.choose (n+1) + m.choose n = (m+1).choose (n+1) := by
      rw [Nat.choose_succ_succ, Nat.add_comm]
    exact termTensorIso P A n ≪≫
      ((e₁.toLinearEquiv).prodCongr (e₂.toLinearEquiv)).toModuleIso ≪≫
      combineCopies A _ _ ≪≫ eqToIso (congrArg (copies A) eq)

def iterateBinomial (l : List R) :
    ∀ {M : ModuleCat.{u} R} (P : ProjectiveResolution M) (h : IsWeaklyRegular M l)
      (m : ℕ), (∀ i, (F A).obj (P.complex.X i) ≅ copies A (m.choose i)) →
      ∀ i, (F A).obj ((iterate l P h).complex.X i) ≅ copies A ((m+l.length).choose i) := by
  induction l with
  | nil =>
    intro M P h m hP i
    simpa only [List.length_nil, Nat.add_zero] using hP i
  | cons r rs ih =>
    intro M P h m hP i
    rw [iterate_cons]
    let hr := (isWeaklyRegular_cons_iff M r rs).1 h
    let e := ih (resolution P r hr.1) hr.2 (m+1) (binomialStep A P r hr.1 m hP) i
    exact e ≪≫ eqToIso (congrArg (fun k : ℕ => copies A (k.choose i)) (by
      simp only [List.length_cons]; omega))

def ringResolution : ProjectiveResolution (ModuleCat.of R R) := by
  letI : Projective (ModuleCat.of R R) := IsProjective.iff_projective.mp inferInstance
  exact ProjectiveResolution.self _

theorem ringResolution_length (i : ℕ) (hi : i > 0) :
    IsZero ((ringResolution (R:=R)).complex.X i) := by
  exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)

theorem ringResolution_reduced (n : ℕ) :
    (F A).map ((ringResolution (R:=R)).complex.d (n+1) n) = 0 := by
  change (F A).map (((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R)).d (n+1) n) = 0
  rw [HomologicalComplex.single_obj_d, CategoryTheory.Functor.map_zero]

def ringResolutionBinomial (i : ℕ) :
    (F A).obj ((ringResolution (R:=R)).complex.X i) ≅ copies A ((0 : ℕ).choose i) := by
  cases i with
  | zero =>
    change (F A).obj (ModuleCat.of R R) ≅ copies A 1
    exact (ρ_ A) ≪≫ (LinearEquiv.funUnique (Fin 1) R A).symm.toModuleIso
  | succ j =>
    rw [Nat.choose_zero_succ]
    exact ((F A).map_isZero (ringResolution_length (j+1) (by omega))).iso
      (ModuleCat.isZero_of_subsingleton _)

def torBinomial (l : List R) (h : IsWeaklyRegular R l)
    (hA : ∀ r ∈ l, ∀ a : A, r • a = 0) (i : ℕ) :
    ((Tor (ModuleCat.{u} R) i).obj A).obj (listQuot (ModuleCat.of R R) l) ≅
      copies A (l.length.choose i) :=
  actualTorTerms l A hA (ringResolution (R:=R)) h (ringResolution_reduced A) i ≪≫
    (iterateBinomial A l (ringResolution (R:=R)) h 0 (ringResolutionBinomial A) i) ≪≫
    eqToIso (congrArg (fun k : ℕ => copies A (k.choose i)) (Nat.zero_add _))

end Pascal

section Torus
open GLCTorusFrame GLCTorusConormal GLCTorusRegularCoordinates
variable (k : Type u) [Field k] (n : ℕ)

def coords : List (GLCTorusFrame.R k n) := (List.finRange n).map (coord k n)

theorem coords_length : (coords k n).length = n := by simp [coords]

theorem coords_regular : IsRegular (GLCTorusFrame.R k n) (coords k n) :=
  coordinate_sequence_regular k n _ (List.nodup_finRange n)

theorem coords_span : (Ideal.ofList (coords k n) • (⊤ : Submodule (GLCTorusFrame.R k n) (GLCTorusFrame.R k n))) = ideal k n := by
  rw [coords, ofList_coords, coord_smul_top]
  have e : (List.finRange n).toFinset = Finset.univ := by ext i; simp [List.mem_finRange]
  rw [e, coordIdeal_full]

abbrev torusResidue := ModuleCat.of (GLCTorusFrame.R k n) (GLCTorusFrame.R k n ⧸ ideal k n)

def quotientIso : listQuot (ModuleCat.of (GLCTorusFrame.R k n) (GLCTorusFrame.R k n)) (coords k n) ≅ torusResidue k n :=
  (Submodule.quotEquivOfEq _ _ (coords_span k n)).toModuleIso

theorem residue_killed : ∀ r ∈ coords k n, ∀ a : torusResidue k n, r • a = 0 := by
  intro r hr a
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
  have hm : coord k n j ∈ ideal k n := (equation k n (axis j)).property
  change Ideal.Quotient.mk (ideal k n) (coord k n j) * a = 0
  rw [(Ideal.Quotient.eq_zero_iff_mem).2 hm, zero_mul]

def torusResolution : ProjectiveResolution (torusResidue k n) :=
  transport (iterate (coords k n) ringResolution (coords_regular k n).toIsWeaklyRegular)
    (quotientIso k n)

/-- The constructed resolution is finite free, with the binomial term ranks. -/
def torusResolution_freeTerms (i : ℕ) :
    (torusResolution k n).complex.X i ≅
      ModuleCat.of (GLCTorusFrame.R k n) (Fin (n.choose i) → GLCTorusFrame.R k n) :=
  (λ_ ((torusResolution k n).complex.X i)).symm ≪≫
    iterateBinomial (ModuleCat.of (GLCTorusFrame.R k n) (GLCTorusFrame.R k n))
      (coords k n) ringResolution (coords_regular k n).toIsWeaklyRegular 0
      (ringResolutionBinomial _) i ≪≫
    eqToIso (congrArg (fun m : ℕ => copies (ModuleCat.of (GLCTorusFrame.R k n) (GLCTorusFrame.R k n))
      (m.choose i)) (by rw [Nat.zero_add,coords_length]))

theorem torusResolution_length (i : ℕ) (hi : i > n) :
    IsZero ((torusResolution k n).complex.X i) := by
  exact iterate_length (coords k n) ringResolution (coords_regular k n).toIsWeaklyRegular 0
    ringResolution_length i (by rwa [Nat.zero_add,coords_length])

theorem torusResolution_reduced (i : ℕ) :
    (F (torusResidue k n)).map ((torusResolution k n).complex.d (i+1) i) = 0 :=
  iterate_reduced (coords k n) (torusResidue k n) (residue_killed k n) ringResolution
    (coords_regular k n).toIsWeaklyRegular (ringResolution_reduced (torusResidue k n)) i

/-- Actual Mathlib Tor at every split torus augmentation and every degree
is a finite product with the binomial number of copies of the residue field. -/
def torusTor (i : ℕ) : ((Tor (ModuleCat.{u} (GLCTorusFrame.R k n)) i).obj (torusResidue k n)).obj (torusResidue k n) ≅
    copies (torusResidue k n) (n.choose i) :=
  ((Tor (ModuleCat.{u} (GLCTorusFrame.R k n)) i).obj (torusResidue k n)).mapIso (quotientIso k n).symm ≪≫
    torBinomial (torusResidue k n) (coords k n) (coords_regular k n).toIsWeaklyRegular (residue_killed k n) i ≪≫
    eqToIso (congrArg (fun m : ℕ => copies (torusResidue k n) (m.choose i)) (coords_length k n))

theorem torusTor_high (i : ℕ) (hi : i > n) :
    IsZero (((Tor (ModuleCat.{u} (GLCTorusFrame.R k n)) i).obj (torusResidue k n)).obj (torusResidue k n)) := by
  have hz : IsZero (copies (torusResidue k n) (n.choose i)) := by
    rw [Nat.choose_eq_zero_of_lt hi]
    exact ModuleCat.isZero_of_subsingleton _
  exact hz.of_iso (torusTor k n i)

def torusTop : ((Tor (ModuleCat.{u} (GLCTorusFrame.R k n)) n).obj (torusResidue k n)).obj (torusResidue k n) ≅ torusResidue k n :=
  torusTor k n n ≪≫
    eqToIso (congrArg (copies (torusResidue k n)) (Nat.choose_self n)) ≪≫
    (LinearEquiv.funUnique (Fin 1) (GLCTorusFrame.R k n) (torusResidue k n)).toModuleIso

theorem residue_one_nonzero : (1 : GLCTorusFrame.R k n ⧸ ideal k n) ≠ 0 := by
  intro h
  have hm : (1 : GLCTorusFrame.R k n) ∈ ideal k n := (Ideal.Quotient.eq_zero_iff_mem).1 h
  change augmentation k n 1 = 0 at hm
  rw [map_one] at hm
  exact one_ne_zero hm

/-- The coefficient module in the binomial formula is the actual augmentation field. -/
def residueFieldEquiv : (GLCTorusFrame.R k n ⧸ ideal k n) ≃+* k :=
  RingHom.quotientKerEquivOfSurjective (f := (augmentation k n).toRingHom)
    (fun x => ⟨algebraMap k (GLCTorusFrame.R k n) x, (augmentation k n).commutes x⟩)

theorem residueFieldEquiv_mk (x : GLCTorusFrame.R k n) :
    residueFieldEquiv k n (Ideal.Quotient.mk (ideal k n) x) = augmentation k n x := rfl

def topClass : ((Tor (ModuleCat.{u} (GLCTorusFrame.R k n)) n).obj (torusResidue k n)).obj (torusResidue k n) :=
  (torusTop k n).inv 1

theorem topClass_read : (torusTop k n).hom (topClass k n) = 1 := by
  change ((torusTop k n).inv ≫ (torusTop k n).hom) (1 : GLCTorusFrame.R k n ⧸ ideal k n) = _
  rw [Iso.inv_hom_id]
  rfl

theorem topClass_nonzero : topClass k n ≠ 0 := by
  intro h
  have e := topClass_read k n
  rw [h,map_zero] at e
  exact residue_one_nonzero k n e.symm

theorem rank_three_top_nonzero : topClass ℚ 3 ≠ 0 := topClass_nonzero ℚ 3

theorem rank_three_high :
    IsZero (((Tor (ModuleCat.{0} (GLCTorusFrame.R ℚ 3)) 4).obj (torusResidue ℚ 3)).obj (torusResidue ℚ 3)) :=
  torusTor_high ℚ 3 4 (by decide)

/-- The two middle degrees in rank three both have three actual residue summands. -/
def rank_three_middle_one :
    ((Tor (ModuleCat.{0} (GLCTorusFrame.R ℚ 3)) 1).obj (torusResidue ℚ 3)).obj (torusResidue ℚ 3) ≅
      copies (torusResidue ℚ 3) 3 := torusTor ℚ 3 1

def rank_three_middle_two :
    ((Tor (ModuleCat.{0} (GLCTorusFrame.R ℚ 3)) 2).obj (torusResidue ℚ 3)).obj (torusResidue ℚ 3) ≅
      copies (torusResidue ℚ 3) 3 := torusTor ℚ 3 2

theorem rank_zero_high :
    IsZero (((Tor (ModuleCat.{0} (GLCTorusFrame.R ℚ 0)) 1).obj (torusResidue ℚ 0)).obj (torusResidue ℚ 0)) :=
  torusTor_high ℚ 0 1 (by decide)

end Torus

end
end GLCKoszulIteration
