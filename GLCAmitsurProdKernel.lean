import GLCAmitsurDGSpace

/-! A genuine lost summand. Discard only the row starting at [0]
of a nonzero degree −1 matrix. The result survives good truncation,
but the specified comparison projection kills it. -/
open CategoryTheory CategoryTheory.Limits Simplicial HomologicalComplex ComplexShape
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurWord
open GLCAmitsurRoof GLCAmitsurBarPrism GLCAmitsurBarVertical
open GLCAmitsurDG GLCAmitsurNaturalityTriple
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 190000
namespace GLCAmitsurProd
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y : Complex A}

def omitZero (B : Type u) [CommRing B] [Algebra A B] (x : Entries X Y) : Rows B X Y :=
  fun i => if i.len = 0 then 0 else atVertices B x i

def hidden (B : Type u) [CommRing B] [Algebra A B] (x : strictPart X Y (-1)) :
    productPart B X Y (-1) := by
  refine ⟨extendRows (omitZero B x.val),extend_ok ?_ ?_⟩
  · intro i
    unfold omitZero
    split
    · intro j w h; rfl
    · intro j w h; cases h <;> rfl
  · intro i
    unfold omitZero
    split
    · intro j w m n h; rfl
    · intro j w m n e
      cases w with
      | cons => rfl
      | nil =>
        simp only [len,Nat.cast_zero,sub_zero] at e
        change x.val m n ≫ _ = _
        rw [x.property m n e,zero_comp]

variable (ε : B →ₗ[A] A) (hε : ε 1 = 1)

theorem lost (x : strictPart X Y (-1)) :
    ((projection X Y ε).f (-1)).hom (hidden B x) = 0 := by
  apply Subtype.ext
  change baseL ε (readRows (extendRows (omitZero B x.val))) = 0
  rw [read_extend]
  change post _ (0 : Entries X (stage B Y ⦋0⦌)) = 0
  exact map_zero _

include hε in
theorem survives (x : strictPart X Y (-1)) (hx : x ≠ 0) : hidden B x ≠ 0 := by
  intro h
  have z : omitZero B x.val = 0 := by
    rw [← read_extend (omitZero B x.val)]
    change readL (B := B) (hidden B x).val = 0
    rw [h]
    exact map_zero _
  have e (m n : ℕ) : x.val m n ≫ gen B Y ⦋1⦌ n = 0 :=
    congrArg (fun w : Rows B X Y => w ⦋1⦌ ⦋1⦌ (.nil _) m n) z
  have a : atVertices B x.val ⦋0⦌ ⦋0⦌ (.nil _) = 0 := by
    funext m n
    change x.val m n ≫ gen B Y ⦋0⦌ n = 0
    rw [← gen_op B Y (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) n,← Category.assoc,e,zero_comp]
  apply hx
  apply Subtype.ext
  change x.val = 0
  rw [← base_vertex ε hε x.val,baseL,LinearMap.coe_mk,AddHom.coe_mk,a,map_zero]

theorem detect_one {X : ZCh A} (f : X ⟶ X) (e : (DK A).map f = 𝟙 _) :
    f.f (-1) = 𝟙 _ := by
  have d : truncLE'Map f embeddingDownNat = 𝟙 _ := by
    apply (Abelian.DoldKan.equivalence (A := ModuleCat.{u} A)).inverse.map_injective
    rw [CategoryTheory.Functor.map_id]
    exact e
  have z := HomologicalComplex.congr_hom d 1
  have interior : ¬ embeddingDownNat.BoundaryLE 1 :=
    embeddingDownNat.not_boundaryLE_prev (show (down ℕ).Rel 1 0 from rfl)
  rw [truncLE'Map_f_eq _ _ interior (show embeddingDownNat.f 1 = -1 from rfl),id_f] at z
  let i := X.truncLE'XIso embeddingDownNat (show embeddingDownNat.f 1 = -1 from rfl) interior
  rw [← cancel_epi i.hom,← cancel_mono i.inv,Category.assoc,Category.comp_id,Iso.hom_inv_id]
  exact z

include hε in
theorem moves {L T : ZCh A} [L.IsStrictlyGE 0] [T.IsStrictlyGE 0]
    (x : Mat L T (-1)) (hx : x ≠ 0) :
    GLCAmitsurDG.project L T ε ≫ embed L T B ≠ 𝟙 _ := by
  intro h
  rw [GLCAmitsurDG.project,embed,← CategoryTheory.Functor.map_comp] at h
  have t := detect_one _ h
  apply survives ε hε x hx
  have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom t) (hidden B x)
  rw [GLCAmitsurDG.back,comp_f,comp_f] at e
  letI := read_iso L T
  change ((forward L T B).f (-1)).hom (((inv (GLCAmitsurDG.read L T)).f (-1)).hom
    (((projection (portion L) (portion T) ε).f (-1)).hom (hidden B x))) = hidden B x at e
  rw [lost,map_zero,map_zero] at e
  exact e.symm

end GLCAmitsurProd
