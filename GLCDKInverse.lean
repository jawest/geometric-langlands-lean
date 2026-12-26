import GLCDKCylinder

/-! A normalized quasi-isomorphism over an arbitrary commutative ring
gives an actual homotopy equivalence on underlying simplicial sets.
The reverse map is allowed to be nonlinear. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite HomologicalComplex
open CategoryTheory.Abelian.DoldKan (N)
open GLCFoundations.AlexanderWhitney
open GLCFoundations.SimplicialModule (underlying)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
namespace GLCDKFree
variable {R : Type u} [CommRing R]
open DerivedCategory MonoidalCategory
attribute [local instance] HasDerivedCategory.standard upper
variable {S T : SSet.{u}} {X Y : SM R}

abbrev image (a : S ⟶ underlying X) := Q.map (push (linear a))

theorem image_left (a : T ⟶ S) (b : S ⟶ underlying X) :
    image (a ≫ b) = Q.map (push (liftF R a)) ≫ image b := by
  rw [image,linear_left,push_comp,Q.map_comp]

theorem image_right (a : S ⟶ underlying X) (f : X ⟶ Y) :
    image (a ≫ forgetMap f) = image a ≫ Q.map (push f) := by
  rw [image,linear_right,push_comp,Q.map_comp]

theorem represent (b : Q.obj (D (F R S)) ⟶ Q.obj (D X)) :
    ∃ a : S ⟶ underlying X, image a = b := by
  obtain ⟨f,hf⟩ := GLCBoundedProjective.represented 0 (proj R S) b
  obtain ⟨a,ha⟩ := full f
  exact ⟨decode a,by rw [image,linear_decode,ha,hf]⟩

theorem realize {a b : S ⟶ underlying X} (h : image b = image a) :
    ∃ H : S ⊗ Δ[1] ⟶ underlying X, endAt S 0 ≫ H = a ∧ endAt S 1 ≫ H = b := by
  obtain ⟨w⟩ := (GLCBoundedProjective.detected 0 (proj R S)
    (push (linear b)) (push (linear a))).mp h
  exact cylinder a b w

variable (f : X ⟶ Y)

theorem iso (h : QuasiIso (N.map f)) : IsIso (Q.map (push f)) := by
  apply (isIso_Q_map_iff_quasiIso _ _).mpr
  exact (quasiIso_extendMap_iff _ _ (N.map f) ComplexShape.embeddingDownNat).mpr h

/-- Maps out of S lift up to an actual simplicial homotopy. -/
theorem lift (h : QuasiIso (N.map f)) (a : S ⟶ underlying Y) :
    ∃ b : S ⟶ underlying X, image (b ≫ forgetMap f) = image a := by
  letI := iso f h
  obtain ⟨b,hb⟩ := represent (image a ≫ inv (Q.map (push f)))
  exact ⟨b,by rw [image_right,hb,Category.assoc,IsIso.inv_hom_id,Category.comp_id]⟩

theorem reflect (h : QuasiIso (N.map f)) {a b : S ⟶ underlying X}
    (e : image (a ≫ forgetMap f) = image (b ≫ forgetMap f)) : image a = image b := by
  letI := iso f h
  rw [image_right,image_right,cancel_mono] at e
  exact e

theorem inverse (h : QuasiIso (N.map f)) :
    ∃ v : underlying Y ⟶ underlying X,
      image (forgetMap f ≫ v) = image (𝟙 (underlying X)) ∧
      image (v ≫ forgetMap f) = image (𝟙 (underlying Y)) := by
  obtain ⟨v,hv⟩ := lift f h (𝟙 (underlying Y))
  refine ⟨v, reflect f h ?_, hv⟩
  rw [Category.assoc, image_left,hv,← image_left,Category.comp_id,Category.id_comp]

theorem equivalence (h : QuasiIso (N.map f)) :
    ∃ v : underlying Y ⟶ underlying X,
      (∃ H : underlying X ⊗ Δ[1] ⟶ underlying X,
        endAt _ 0 ≫ H = 𝟙 _ ∧ endAt _ 1 ≫ H = forgetMap f ≫ v) ∧
      (∃ H : underlying Y ⊗ Δ[1] ⟶ underlying Y,
        endAt _ 0 ≫ H = 𝟙 _ ∧ endAt _ 1 ≫ H = v ≫ forgetMap f) := by
  obtain ⟨v,hx,hy⟩ := inverse f h
  exact ⟨v,realize hx,realize hy⟩

end GLCDKFree
