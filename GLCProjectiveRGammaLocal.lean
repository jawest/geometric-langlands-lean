import GLCProjectiveRGammaNull
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-! Every quasi-isomorphism out of a nonnegative injective complex splits in the homotopy category. This supplies both lifts and uniqueness up to homotopy for maps into it. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.RGamma
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

open CochainComplex
variable {C : Type*} [Category C] [Abelian C] {K L : CochainComplex C ℤ}

open HomotopyCategory DerivedCategory Pretriangulated
local notation "q" => HomotopyCategory.quotient C (ComplexShape.up ℤ)
local notation "W" => HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
variable [L.IsStrictlyGE 0] (inj : ∀ i, Injective (L.X i))
include inj

theorem split {Y : HomotopyCategory C (ComplexShape.up ℤ)}
    (s : (q).obj L ⟶ Y) (hs : W s) : ∃ r, s ≫ r = 𝟙 _ := by
  rw [quasiIso_eq_subcategoryAcyclic_W, Triangulated.Subcategory.W_iff'] at hs
  obtain ⟨A,u,v,t,ha⟩ := hs
  have hu : u = 0 := by
    obtain ⟨B,rfl⟩ := quotient_obj_surjective A
    obtain ⟨f,rfl⟩ := (q).map_surjective u
    rw [quotient_obj_mem_subcategoryAcyclic_iff_exactAt] at ha
    exact (eq_of_homotopy f 0 (null inj ha f)).trans ((q).map_zero _ _)
  obtain ⟨r,hr⟩ := Triangle.yoneda_exact₂ _ t (𝟙 ((q).obj L)) ((Category.comp_id u).trans hu)
  exact ⟨r,hr.symm⟩

universe w
variable [HasDerivedCategory.{w} C]
theorem lift_exists (a : Q.obj K ⟶ Q.obj L) :
    ∃ f : K ⟶ L, Q.map f = a := by
  obtain ⟨Y,g,s,hs,rfl⟩ := left_fac a
  obtain ⟨r,hr⟩ := split inj ((q).map s)
    ((quotient_map_mem_quasiIso_iff s).mpr ((isIso_Q_map_iff_quasiIso C s).mp hs))
  obtain ⟨r,rfl⟩ := (q).map_surjective r
  have he : Q.map s ≫ Q.map r = 𝟙 _ := by
    have e := congrArg (fun f => Qh.map f) hr
    dsimp only at e
    rw [Qh.map_comp, Qh.map_id] at e
    exact e
  exact ⟨g ≫ r, by rw [Functor.map_comp, show Q.map r = inv (Q.map s) from by rw [← cancel_epi (Q.map s), he, IsIso.hom_inv_id]]⟩

theorem lift_unique (f g : K ⟶ L) (h : Q.map f = Q.map g) : (q).map f = (q).map g := by
  obtain ⟨Y,s,hs,e⟩ :=
    (MorphismProperty.map_eq_iff_postcomp Qh W ((q).map f) ((q).map g)).mp h
  obtain ⟨r,hr⟩ := split inj s hs
  simpa [Category.assoc, hr] using e =≫ r

end
end GLC1.ProjectiveLine.Cartier.RGamma
