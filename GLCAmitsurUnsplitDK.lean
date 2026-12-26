import GLCAmitsurEffaceIso
import GLCAmitsurEnrichedFunctor
import GLCAmitsurLoopDerived

/-! Normalization of the actual enriched Hom map over arbitrary faithfully
flat coefficients. Good truncation keeps the cycles at the boundary.
The inverse and homotopies live in pointed simplicial sets. -/
open CategoryTheory MonoidalCategory HomologicalComplex ComplexShape Simplicial
open GLCAmitsurRoof GLCAmitsurDG GLCAmitsurEnriched GLCAmitsurLoop
open CategoryTheory.Abelian.DoldKan (N)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 190000
namespace GLCAmitsurUnsplit
open scoped TensorProduct
open AlgebraicTopology GLCFoundations GLCFoundations.AlexanderWhitney

variable {A : Type u} [CommRing A] {K J : ZCh A}

theorem good (f : K ⟶ J) (hf : QuasiIso f) :
    QuasiIso (truncLE'Map f embeddingDownNat) := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := GLCFoundations.goodTruncationHomologyIso_naturality f n
  haveI : IsIso (homologyMap f (-(n:ℤ))) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hf.quasiIsoAt _)
  haveI : IsIso (homologyMap (truncLE'Map f embeddingDownNat) n ≫
      (GLCFoundations.goodTruncationHomologyIso J n).hom) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (GLCFoundations.goodTruncationHomologyIso J n).hom

theorem counit (f : K ⟶ J) (hf : QuasiIso f) :
    QuasiIso (N.map ((DK A).map f)) := by
  let p := truncLE'Map f embeddingDownNat
  let e := (Abelian.DoldKan.equivalence (A := ModuleCat.{u} A)).counitIso
  haveI : QuasiIso p := good f hf
  have he : N.map ((DK A).map f) ≫ (e.app (J.truncLE' embeddingDownNat)).hom =
      (e.app (K.truncLE' embeddingDownNat)).hom ≫ p := e.hom.naturality p
  apply (quasiIso_iff_comp_right _ (e.app (J.truncLE' embeddingDownNat)).hom).mp
  rw [he]
  infer_instance

variable (B : Type u) [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
variable (E F : Objects A) (b : ℤ) [E.val.IsStrictlyLE b]
  (p : ∀ i, Projective (E.val.X i))

include b p in
theorem forward_quasi :
    QuasiIso (@forward A _ E.val F.val F.property B _ _) := by
  letI := E.property
  letI := F.property
  haveI := read_iso E.val F.val
  haveI : QuasiIso (GLCAmitsurWord.inclusion (portion E.val) (portion F.val) B) :=
    GLCAmitsurEfface.word_quasiIso
      (fun m => IsProjective.iff_projective.mpr (p (m:ℤ))) b.toNat
      (fun m hm => E.val.isZero_of_isStrictlyLE b (m:ℤ) (by omega))
  unfold forward
  infer_instance

include b p in
theorem image_normalized : QuasiIso (N.map (image B E F)) :=
  counit _ (forward_quasi B E F b p)

include b p in
theorem embedding_based :
    GLCDKFree.based
      (@EnrichedFunctor.map (SimplicialObject (ModuleCat.{u} A)) _ _ (Objects A) (GLCAmitsurEnriched.base A)
        (ZCh A) (words A B) (embedding A B) E F) := by
  rw [embedding_image]
  exact GLCDKFree.based_of_quasi _ (image_normalized B E F b p)

include b p in
theorem image_class (n : ℕ) :
    Function.Bijective (homologyMap (N.map (image B E F)) n) := by
  haveI : IsIso (homologyMap (N.map (image B E F)) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((image_normalized B E F b p).quasiIsoAt n)
  exact ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
    (ModuleCat.epi_iff_surjective _).mp inferInstance⟩

include b p in
theorem triangle (x y z : basedEdges (dg E.val F.val)) :
    let W := GLCAmitsurLong.simplicialWord E.val F.val B
    (∃ t : W _⦋2⦌, D W 2 t = (mapBasedEdge _ (image B E F) z).val ∧
      D W 0 t = (mapBasedEdge _ (image B E F) x).val ∧
      D W 1 t = (mapBasedEdge _ (image B E F) y).val) ↔
    ∃ t : (dg E.val F.val) _⦋2⦌, D (dg E.val F.val) 2 t = z.val ∧ D (dg E.val F.val) 0 t = x.val ∧
      D (dg E.val F.val) 1 t = y.val := by
  dsimp only
  rw [triangle_iff,triangle_iff,← turn_add,← turn_add,turn_eq,turn_eq,
    ← map_add,← edgeClass_naturality,← edgeClass_naturality]
  exact (image_class B E F b p 1).injective.eq_iff

end GLCAmitsurUnsplit
