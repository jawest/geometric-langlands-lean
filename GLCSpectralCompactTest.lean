import GLCSpectralSumLocalization

/-!
# Maps out of all shifts of the free module commute with dg sums

Use Hⁿ as linear coordinates for localized maps out of A[−n]. The
comparison uses the actual injections and requires no preadditivity
instance for the localization. With K-projective replacements the target
is also proved to be the localized coproduct.
-/

open CategoryTheory DualNumber
open scoped DirectSum
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
variable {k : Type u} [Field k] {X Y Z : DG k}

variable (n : ℤ)

def evalAt (f : freeAt n k ⟶ X) : Hdeg n X :=
  Submodule.Quotient.mk (evalOne (adjointMap n f))

theorem evalAt_natural (f : freeAt n k ⟶ X) (g : X ⟶ Y) :
    evalAt n (f ≫ g) = hdegMap n g (evalAt n f) := rfl

theorem evalAt_ht (f g : freeAt n k ⟶ X) : evalAt n f = evalAt n g ↔ DGht f g := by
  rw [evalAt, evalAt, Submodule.Quotient.eq]
  constructor
  · exact fun h => adjoint_ht n ((regular_ht _ _).mpr h)
  · rintro ⟨h,hd,_,he⟩
    apply (bdeg_iff n _).mpr
    have h1 : (1 : k[ε]) ∈ (freeAt n k).M.gr n := by
      change (1 : k[ε]) ∈ part k (n + -n)
      rw [add_neg_cancel]
      exact (generators k).1
    refine ⟨h 1, hd n _ h1, ?_⟩
    have e := he 1
    have hz : (freeAt n k).M.diff 1 = 0 := by simp [freeAt, translated, regular, dA]
    rw [hz, map_zero, add_zero] at e
    exact e

theorem freeAt_source (K : Type u) [Field K] : KSource (freeAt n K) := by
  refine ⟨freeAt_lifts n K, ?_⟩
  intro A B w hw f g h
  have he := (evalAt_ht n _ _).mpr h
  rw [evalAt_natural, evalAt_natural] at he
  have hi : Function.Injective (hdegMap n w) :=
    ((isIso_iff_bijective _).mp (hzero_inverts K _ (translate_qis n w hw))).1
  exact (evalAt_ht n _ _).mp (hi he)

def degreeRep (z : z0 (translated n X)) : freeAt n k ⟶ X :=
  fromAdjoint n (freeMap z)

theorem evalAt_rep (z : z0 (translated n X)) :
    evalAt n (degreeRep n z) = Submodule.Quotient.mk z :=
  congrArg (Submodule.Quotient.mk (p := b0 (translated n X))) (freeMap_one z)

universe v w
variable {D : Type v} [Category.{w} D] (L : DG k ⥤ D) [L.IsLocalization (qis k)]

def fromCohom (A : DG k) : Hdeg n A → (L.obj (freeAt n k) ⟶ L.obj A) :=
  Quotient.lift (fun z => L.map (degreeRep n z)) (by
    intro x y h
    apply map_ht L
    rw [← evalAt_ht n, evalAt_rep, evalAt_rep]
    exact Quotient.sound h)

theorem fromCohom_eval (f : freeAt n k ⟶ X) :
    fromCohom n L X (evalAt n f) = L.map f := by
  change L.map (degreeRep n (evalOne (adjointMap n f))) = _
  apply map_ht L
  rw [← evalAt_ht n, evalAt_rep]
  rfl

def shiftedFreeEquiv (A : DG k) : Hdeg n A ≃ (L.obj (freeAt n k) ⟶ L.obj A) :=
  Equiv.ofBijective (fromCohom n L A) (by
    constructor
    · intro a b h
      obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (b0 _) a
      obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (b0 _) b
      have e := source_detect L (freeAt_source n k) (degreeRep n x) (degreeRep n y) h
      simpa only [evalAt_rep] using (evalAt_ht n _ _).mpr e
    · intro φ
      obtain ⟨f,rfl⟩ := strict_rep L (freeAt_lifts n k) φ
      exact ⟨evalAt n f, fromCohom_eval n L f⟩)

theorem shiftedFree_leg (z : Hdeg n X) (f : X ⟶ Y) :
    shiftedFreeEquiv n L Y (hdegMap n f z) = shiftedFreeEquiv n L X z ≫ L.map f := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (b0 _) z
  rw [← evalAt_rep n x, ← evalAt_natural]
  exact (fromCohom_eval n L _).trans ((L.map_comp _ _).trans
    (congrArg (fun a => a ≫ L.map f) (fromCohom_eval n L _).symm))

variable {I : Type u} [DecidableEq I] (F : I → DG k)

def freeFamilyEquiv : cohomSum F n ≃ (L.obj (freeAt n k) ⟶ L.obj (dgSum F)) :=
  (cohomSumEquiv F n).toEquiv.trans (shiftedFreeEquiv n L _)

theorem freeFamily_leg (i : I) (f : L.obj (freeAt n k) ⟶ L.obj (F i)) :
    freeFamilyEquiv n L F (DirectSum.lof k I (fun j => Hdeg n (F j)) i
      ((shiftedFreeEquiv n L _).symm f)) = f ≫ L.map (dgIn F i) := by
  change shiftedFreeEquiv n L _ (cohomCompare F n (DirectSum.lof k I (fun j => Hdeg n (F j)) i
    ((shiftedFreeEquiv n L _).symm f))) = _
  rw [cohomCompare_leg, shiftedFree_leg, Equiv.apply_symm_apply]

/-- Every map has finite support in the projections, for any family.
This uses the zero cohomology class to specify the zero arrow. -/
theorem shifted_finite (f : L.obj (freeAt n k) ⟶ L.obj (dgSum F)) :
    ∃ S : Finset I, ∀ i ∉ S, f ≫ L.map (dgOut F i) = shiftedFreeEquiv n L (F i) 0 := by
  classical
  obtain ⟨s,rfl⟩ := (freeFamilyEquiv n L F).surjective f
  refine ⟨s.support, fun i hi => ?_⟩
  change shiftedFreeEquiv n L _ (cohomCompare F n s) ≫ _ = _
  rw [← shiftedFree_leg, cohomCompare_component, show s i = 0 from
    not_ne_iff.mp (fun h => hi (DFinsupp.mem_support_iff.mpr h))]

def finiteIn (S : Finset I) : dgSum (fun i : S => F i.val) ⟶ dgSum F :=
  dgDesc (fun i : S => F i.val) (fun i => dgIn F i.val)

omit [L.IsLocalization (qis k)] in
theorem finiteIn_fac (S : Finset I) (i : S) :
    dgIn (fun j : S => F j.val) i ≫ finiteIn F S = dgIn F i.val := dg_fac _ _ _

omit [L.IsLocalization (qis k)] in
theorem finite_cycle (x : z0 (translated n (dgSum F))) :
    ∃ S : Finset I, ∃ y : z0 (translated n (dgSum (fun i : S => F i.val))),
      cycleMap ((translateFunctor n k).map (finiteIn F S)) y = x := by
  classical
  let S := x.val.support
  let G (i : S) := F i.val
  let y (i : S) := cycleMap ((translateFunctor n k).map (dgOut F i.val ≫ dgIn G i)) x
  refine ⟨S, ∑ i : S, y i, ?_⟩
  rw [map_sum]
  apply Subtype.ext
  rw [Submodule.coe_sum]
  have h (i : S) : (cycleMap ((translateFunctor n k).map (finiteIn F S)) (y i)).val =
      enter F i.val (x.val i.val) := by
    exact DFunLike.congr_fun (congrArg Subtype.val (finiteIn_fac F S i)) (x.val i.val)
  simp only [h]
  rw [Finset.sum_coe_sort S (fun i => enter F i (x.val i))]
  exact DFinsupp.sum_single

/-- Actual factorization through the localization of a finite partial sum.
With K-projective replacements for the original family, the same
replacements on the subtype make this a localized finite coproduct. -/
theorem shifted_factor (f : L.obj (freeAt n k) ⟶ L.obj (dgSum F)) :
    ∃ S : Finset I, ∃ g : L.obj (freeAt n k) ⟶ L.obj (dgSum (fun i : S => F i.val)),
      g ≫ L.map (finiteIn F S) = f := by
  obtain ⟨z,rfl⟩ := (shiftedFreeEquiv n L _).surjective f
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (b0 _) z
  obtain ⟨S,y,hy⟩ := finite_cycle n F x
  refine ⟨S,shiftedFreeEquiv n L _ (Submodule.Quotient.mk y),?_⟩
  rw [← shiftedFree_leg]
  exact congrArg (shiftedFreeEquiv n L _) (congrArg (Submodule.Quotient.mk (p := b0 _)) hy)

open CategoryTheory.Limits

/-- The finite factorization form for a family with specified replacements.
Both coproduct witnesses use the images of the strict injections. -/
theorem compact_family {R : I → DG k} (hr : ∀ i, KSource (R i))
    (w : ∀ i, R i ⟶ F i) (hw : ∀ i, qis k (w i)) :
    Nonempty (IsColimit (Cofan.mk (L.obj (dgSum F)) (fun i => L.map (dgIn F i)))) ∧
    ∀ f : L.obj (freeAt n k) ⟶ L.obj (dgSum F), ∃ S : Finset I,
      ∃ t : Cofan (fun i : S => L.obj (F i.val)), Nonempty (IsColimit t) ∧
      ∃ g : L.obj (freeAt n k) ⟶ t.pt, ∃ u : t.pt ⟶ L.obj (dgSum F),
        (∀ i, t.inj i ≫ u = L.map (dgIn F i.val)) ∧ g ≫ u = f := by
  refine ⟨⟨dgSumLocalized L hr w hw⟩, fun f => ?_⟩
  obtain ⟨S,g,hg⟩ := shifted_factor n L F f
  let G (i : S) := F i.val
  refine ⟨S,Cofan.mk (L.obj (dgSum G)) (fun i => L.map (dgIn G i)),
    ⟨dgSumLocalized L (R := fun i : S => R i.val) (F := G) (fun i => hr i.val)
      (fun i => w i.val) (fun i => hw i.val)⟩,g,L.map (finiteIn F S),?_,hg⟩
  intro i
  exact (L.map_comp _ _).symm.trans (congrArg L.map (finiteIn_fac F S i))

end
end GLCSpectral
