import GLCSquareTotalBridge
import GLCSquareTotalTetra

/-! # Actual comparisons with the signed reference squares -/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex Simplicial SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SquareTotal
open CoherentNerve ConeRotation FiberCone
variable {k : Type u} [Field k]
local instance : SimplicialCategory (CochainComplex (ModuleCat.{u} k) ℤ) :=
  mappingSimplicialCategory k
local notation "K" => Ch k
variable {X A B Y : CochainComplex (ModuleCat.{u} k) ℤ}

variable {f : X ⟶ A} {g : X ⟶ B} {i : A ⟶ Y} {j : B ⟶ Y}
  (c : Cell f g i j)

variable (Q : Square.Diagram (Square.FieldNerve k)) (l : Square.lo Q = c.lo) (r : Square.hi Q = c.hi)

include l r in
theorem Cell.post_witness :
    ∃ a b, Square.Post (SignedSpan.reference k f g) Q a b ∧ Square.tip a = edge c.out := by
  have e : (sHom X Y).δ 0 c.r = homEquiv' _ _ (SignedSpan.seamMap f g ≫ c.out) := by
    rw [c.out_diag,c.rt]
  obtain ⟨a,ha,hb,hc,hd⟩ := post_tetra f (SignedSpan.inclL f g) c.out
    (SignedSpan.film k f g) (SignedSpan.film_end k f g)
    (SignedSpan.seamMap f g) (SignedSpan.film_start k f g)
    i c.outL c.l c.lt c.r e (bridge c.l c.r) c.post_bridge
    (bridge_one _ _) (bridge_two _ _ (c.ls.trans c.rs.symm))
  have t : (sHom X Y).δ 0 (bridge c.r c.r) =
      Three.post c.out (constant (SignedSpan.seamMap f g)) := by
    rw [constant_post,c.out_diag,bridge_self _ _ c.rt]
  obtain ⟨b,he,hf,hg,_⟩ := post_tetra g (SignedSpan.inclR f g) c.out
    (constant (SignedSpan.seamMap f g)) (constant_face _ 0)
    (SignedSpan.seamMap f g) (constant_face _ 1)
    j c.outR c.r c.rt c.r e (bridge c.r c.r) t (bridge_one _ _) (bridge_two _ _ rfl)
  exact ⟨a,b,⟨hc.trans hg.symm,ha.trans (SignedSpan.reference_faces k f g).1.symm,
    he.trans (SignedSpan.reference_faces k f g).2.symm,hb.trans l.symm,hf.trans r.symm⟩,
    (congrArg ((Square.FieldNerve k).δ 0) hd).trans (triangle_faces _ _).2.1⟩

include l r in
theorem Cell.pre_witness :
    ∃ a b, Square.Pre Q (SignedCospan.reference k i j) a b ∧ Square.root a = edge c.into := by
  have e : (sHom X Y).δ 0 c.r = homEquiv' _ _ (c.into ≫ SignedCospan.seamMap i j) := by
    rw [c.into_diag,c.rt]
  obtain ⟨a,ha,hb,hc,hd⟩ := pre_tetra c.into (SignedCospan.legL i j) i
    (SignedCospan.film k i j) (SignedCospan.film_end k i j)
    (SignedCospan.seamMap i j) (SignedCospan.film_start k i j)
    f c.intoL c.l c.lt c.r e (bridge c.l c.r) c.pre_bridge
    (bridge_one _ _) (bridge_two _ _ (c.ls.trans c.rs.symm))
  have t : (sHom X Y).δ 0 (bridge c.r c.r) =
      Three.pre c.into (constant (SignedCospan.seamMap i j)) := by
    rw [constant_pre,c.into_diag,bridge_self _ _ c.rt]
  obtain ⟨b,he,hf,hg,_⟩ := pre_tetra c.into (SignedCospan.legR i j) j
    (constant (SignedCospan.seamMap i j)) (constant_face _ 0)
    (SignedCospan.seamMap i j) (constant_face _ 1)
    g c.intoR c.r c.rt c.r e (bridge c.r c.r) t (bridge_one _ _) (bridge_two _ _ rfl)
  exact ⟨a,b,⟨hc.trans hg.symm,hb.trans l.symm,hf.trans r.symm,
    ha.trans (SignedCospan.reference_faces k i j).1.symm,
    he.trans (SignedCospan.reference_faces k i j).2.symm⟩,
    (congrArg ((Square.FieldNerve k).δ 2) hd).trans (triangle_faces _ _).1⟩

include l r in
theorem Cell.post_test : Square.IsPushout Q ↔ QuasiIso c.out := by
  obtain ⟨a,b,p,e⟩ := c.post_witness Q l r
  have h := Square.field_pushout_test k p (SignedSpan.pushout k f g)
  erw [e,CoherentNerve.arrow_edge] at h
  exact h

include l r in
theorem Cell.pre_test : Square.IsPullback Q ↔ QuasiIso c.into := by
  obtain ⟨a,b,p,e⟩ := c.pre_witness Q l r
  have h := Square.field_pullback_test k p (SignedCospan.pullback k i j)
  erw [e,CoherentNerve.arrow_edge] at h
  exact h

/-- Every square in this coherent nerve of field complexes, with both
coherent tracks retained, satisfies the bicartesian square criterion. -/
theorem pushout_iff_pullback : Square.IsPushout Q ↔ Square.IsPullback Q := by
  obtain ⟨_,_,_,_,_,_,_,_,z,h₁,h₂⟩ := present Q
  exact (z.post_test Q h₁ h₂).trans (z.quasi.trans (z.pre_test Q h₁ h₂).symm)

/-- Agreement for any chosen comparison tetrahedra, even if the reference
squares were constructed differently. -/
theorem apex_quasi_iff {R T : Square.Diagram (Square.FieldNerve k)}
    {a b u v : (Square.FieldNerve k) _⦋3⦌} (post : Square.Post R Q a b)
    (pre : Square.Pre Q T u v) (hR : Square.IsPushout R) (hT : Square.IsPullback T) :
    QuasiIso (CoherentNerve.arrow (C := K) (Square.tip a)) ↔
      QuasiIso (CoherentNerve.arrow (C := K) (Square.root u)) :=
  (Square.field_pushout_test k post hR).symm.trans
    ((pushout_iff_pullback Q).trans (Square.field_pullback_test k pre hT))

end GLCFoundations.SquareTotal
