import GLCFieldCompactPerfect
import GLCDualTest

/-! # Perfectness on actual unbounded field complexes -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PerfectNerve
open CoherentNerve
variable {k : Type u} [Field k]
local notation "V" => ModuleCat k
local notation "Ch" => CochainComplex V ℤ

def Good (A : Ch) : Prop := BoundedFiniteFieldGrading (fun i => A.homology i)

theorem derived [HasDerivedCategory.{u} V] (A : Ch) :
    Good A ↔ FieldPerfect (DerivedCategory.Q.obj A) := by
  rw [fieldPerfect_iff_boundedCohomology]
  exact (boundedFiniteFieldGrading_congr (fun i =>
    (DerivedCategory.homologyFunctorFactors V i).app A)).symm

theorem compact [HasDerivedCategory.{u} V] (A : Ch) :
    Good A ↔ ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (preadditiveCoyoneda.obj (op (DerivedCategory.Q.obj A))) :=
  (derived A).trans (fieldPerfect_iff_coproductCompact _)

theorem small {A : V} (h : IsZero A) : Subsingleton A := by
  have hz (x : A) : x = 0 :=
    congrArg (fun f : A ⟶ A => f.hom x) (show 𝟙 A = 0 from h.eq_of_src _ _)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem middle (D : ShortComplex V) (e : D.Exact)
    [FiniteDimensional k D.X₁] [FiniteDimensional k D.X₃] : FiniteDimensional k D.X₂ := by
  let g := D.g.hom
  obtain ⟨s,hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  apply FiniteDimensional.of_surjective (D.f.hom.coprod s)
  intro y
  have t : g (s (g.rangeRestrict y)) = g y :=
    congrArg Subtype.val (LinearMap.congr_fun hs (g.rangeRestrict y))
  obtain ⟨x,hx⟩ := D.moduleCat_exact_iff.mp e (y - s (g.rangeRestrict y))
    (show g _ = 0 by rw [map_sub,t,sub_self])
  refine ⟨(x,g.rangeRestrict y),?_⟩
  change D.f.hom x + s (g.rangeRestrict y) = y
  change D.f.hom x = _ at hx
  rw [hx,sub_add_cancel]

theorem bounded (D : ℤ → ShortComplex V) (e : ∀ i, (D i).Exact)
    (a : BoundedFiniteFieldGrading (fun i => (D i).X₁))
    (b : BoundedFiniteFieldGrading (fun i => (D i).X₃)) :
    BoundedFiniteFieldGrading (fun i => (D i).X₂) := by
  obtain ⟨ha,l,r,ta⟩ := a
  obtain ⟨hb,s,t,tb⟩ := b
  refine ⟨fun i => @middle k _ (D i) (e i) (ha i) (hb i),min l s,max r t,fun i h => ?_⟩
  haveI := small (ta i (by omega))
  haveI := small (tb i (by omega))
  have hz (y : (D i).X₂) : y = 0 := by
    obtain ⟨x,hx⟩ := (D i).moduleCat_exact_iff.mp (e i) y (Subsingleton.elim _ _)
    rw [← hx,Subsingleton.elim x 0,map_zero]
  letI : Subsingleton (D i).X₂ := ⟨fun x y => (hz x).trans (hz y).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

theorem translate {A : ℤ → V} (h : BoundedFiniteFieldGrading A) (j : ℤ) :
    BoundedFiniteFieldGrading (fun i => A (j + i)) := by
  obtain ⟨a,l,r,b⟩ := h
  exact ⟨fun i => a _,l-j,r-j,fun i hi => b _ (by omega)⟩

end GLCFoundations.PerfectNerve
