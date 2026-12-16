import GLCCylinderReflect
import GLCRotationFull

/-! # The source projection reflects equivalences in the mapping nerve -/
open CategoryTheory CategoryTheory.Limits Opposite Simplicial SimplicialCategory CochainComplex
open scoped ZeroObject
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.ConeRotation
open Cylinder CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under
open FiberCone.Cospan.Terminal
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  {F G : CochainComplex A ℤ} (f : F ⟶ G)

theorem gen_iff {X : SSet.{u}} {x y : Ho.V X} (a : x ⟶ y) :
    IsIso (classOf X a.edge) ↔ IsIso (Ho.gen a) := by
  obtain ⟨e,h₁,h₀⟩ := a
  subst x y
  rfl

theorem identity_edge {C : Type v} [Category.{u} C] [SimplicialCategory C] (x : C) :
    edge (𝟙 x) = (SimplicialNerve C).σ 0 (CoherentNerve.vertex x) := by
  let d := (SimplicialNerve C).σ 0 (CoherentNerve.vertex x)
  have hd : CoherentNerve.arrow d = 𝟙 x := by
    change (eHomEquiv SSet).symm (eId SSet x) = 𝟙 x
    rw [← eHomEquiv_id,Equiv.symm_apply_apply]
  exact (congrArg edge hd.symm).trans (edge_arrow d)

theorem gen_witness :
    letI := mappingSimplicialCategory (A := A) k
    IsIso (gen f) → Witness (mappingNerve k) (edge f) := by
  letI := mappingSimplicialCategory (A := A) k
  intro hi
  obtain ⟨r,hr⟩ := gen_surjective (inv (gen f))
  have hf : gen (𝟙 F) = gen (f ≫ r) := by rw [gen_id,gen_comp,hr,IsIso.hom_inv_id]
  have hg : gen (𝟙 G) = gen (r ≫ f) := by rw [gen_id,gen_comp,hr,IsIso.inv_hom_id]
  obtain ⟨u,s,t⟩ := (homotopy_iff_mappingEdge k _ _).mp ((mappingGen_eq_iff k _ _).mp hf)
  obtain ⟨w,h,l⟩ := (homotopy_iff_mappingEdge k _ _).mp ((mappingGen_eq_iff k _ _).mp hg)
  obtain ⟨a,b,c⟩ := withPath_faces f r u t _ s
  obtain ⟨i,j,d⟩ := withPath_faces r f w l _ h
  refine ⟨_,_,a,j,b.trans i.symm,c.trans ?_,d.trans ?_⟩
  · exact (identity_edge F).trans (congrArg ((mappingNerve k).σ 0) (qedge f).src_eq.symm)
  exact (identity_edge G).trans (congrArg ((mappingNerve k).σ 0) (qedge f).tgt_eq.symm)

theorem nerve_witness (a : (mappingNerve (A := A) k) _⦋1⦌)
    (h : IsIso (classOf (mappingNerve k) a)) : Witness (mappingNerve k) a := by
  letI := mappingSimplicialCategory (A := A) k
  obtain ⟨U,V,e,rfl⟩ : ∃ (U V : CochainComplex A ℤ) (e : U ⟶ V), edge e = a :=
    ⟨_,_,_,edge_arrow a⟩
  exact gen_witness k e ((gen_iff (X := mappingNerve k) (qedge e)).mp h)

variable [HasZeroObject (CochainComplex A ℤ)]

theorem source_lifts : RightTwo (source k f) := by
  letI := mappingSimplicialCategory (A := A) k
  letI : SSet.Quasicategory (SimplicialNerve (CochainComplex A ℤ)) :=
    mappingNerve_quasicategory k
  exact source_two (edge f) (edge (0 : (0 : CochainComplex A ℤ) ⟶ G))

/-- The criterion applies to every edge of this full cospan category. -/
theorem source_reflects (a : (full k f) _⦋1⦌)
    (h : IsIso (classOf (mappingNerve k) ((source k f).app _ a))) :
    IsIso (classOf (full k f) a) :=
  reflect_equivalence (source_lifts k f) (nerve_witness k _ h)

set_option maxHeartbeats 600000 in
theorem transfer (a : (full k f) _⦋1⦌)
    (h : IsIso (classOf (mappingNerve k) ((source k f).app _ a)))
    (ht : RightInitial (X := reverse (full k f)) ((full k f).δ 0 a)) :
    RightInitial (X := reverse (full k f)) ((full k f).δ 1 a) := by
  letI := full_quasi k f
  exact ((source_lifts k f).lifted (e := a) (nerve_witness k _ h)).some.terminal ht

end GLCFoundations.ConeRotation
