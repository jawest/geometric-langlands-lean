import GLCBoundedProjective

/-! Right fractions for a bounded-above projective source. This is
the projective counterpart of the argument in GLCProjectiveRGammaLocal.
No lower bound on P or bounds on Y are needed. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace GLCBoundedProjective
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

variable {C : Type u} [Category.{v} C] [Abelian C]
  {P Y : CochainComplex C ℤ} (N : ℤ) [P.IsStrictlyLE N]
  (proj : ∀ i, Projective (P.X i))

open HomotopyCategory DerivedCategory Pretriangulated
local notation "q" => HomotopyCategory.quotient C (ComplexShape.up ℤ)
local notation "W" => HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
include N proj

theorem section_of_quasi {Z : HomotopyCategory C (ComplexShape.up ℤ)}
    (s : Z ⟶ (q).obj P) (hs : W s) : ∃ r, r ≫ s = 𝟙 _ := by
  rw [quasiIso_eq_subcategoryAcyclic_W, Triangulated.Subcategory.W_iff] at hs
  obtain ⟨A,u,v,t,ha⟩ := hs
  have hu : u = 0 := by
    obtain ⟨B,rfl⟩ := quotient_obj_surjective A
    obtain ⟨f,rfl⟩ := (q).map_surjective u
    rw [quotient_obj_mem_subcategoryAcyclic_iff_exactAt] at ha
    exact (eq_of_homotopy f 0 (null N proj ha f)).trans ((q).map_zero _ _)
  obtain ⟨r,hr⟩ := Triangle.coyoneda_exact₂ _ t (𝟙 ((q).obj P)) ((Category.id_comp u).trans hu)
  exact ⟨r,hr.symm⟩

variable [HasDerivedCategory.{w} C]

theorem represented (x : Q.obj P ⟶ Q.obj Y) : ∃ f : P ⟶ Y, Q.map f = x := by
  obtain ⟨Z,s,hs,g,rfl⟩ := right_fac x
  obtain ⟨r,hr⟩ := section_of_quasi N proj ((q).map s)
    ((quotient_map_mem_quasiIso_iff s).mpr ((isIso_Q_map_iff_quasiIso C s).mp hs))
  obtain ⟨r,rfl⟩ := (q).map_surjective r
  have e : Q.map r ≫ Q.map s = 𝟙 _ := by
    have h := congrArg (fun f => Qh.map f) hr
    dsimp only at h
    rw [Qh.map_comp, Qh.map_id] at h
    exact h
  exact ⟨r ≫ g, by rw [Q.map_comp, show Q.map r = inv (Q.map s) from by
    rw [← cancel_mono (Q.map s), e, IsIso.inv_hom_id]]⟩

theorem detected (f g : P ⟶ Y) :
    Q.map f = Q.map g ↔ Nonempty (Homotopy f g) := by
  refine ⟨?_, fun ⟨h⟩ => HomologicalComplexUpToQuasiIso.Q_map_eq_of_homotopy h⟩
  intro h
  obtain ⟨Z,s,hs,e⟩ := (MorphismProperty.map_eq_iff_precomp Qh W ((q).map f) ((q).map g)).mp h
  obtain ⟨r,hr⟩ := section_of_quasi N proj s hs
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  simpa only [← Category.assoc, hr, Category.id_comp] using congrArg (fun t => r ≫ t) e

theorem hom_bijective : Function.Bijective
    (fun f : (q).obj P ⟶ (q).obj Y => Qh.map f) := by
  constructor
  · intro f g h
    obtain ⟨f,rfl⟩ := (q).map_surjective f
    obtain ⟨g,rfl⟩ := (q).map_surjective g
    obtain ⟨t⟩ := (detected N proj f g).mp h
    exact eq_of_homotopy f g t
  · intro b
    obtain ⟨f,h⟩ := represented N proj (Y := Y) b
    exact ⟨(q).map f,h⟩

def comparison (P Y : CochainComplex C ℤ) (N : ℤ) [P.IsStrictlyLE N]
    (proj : ∀ i, Projective (P.X i)) :
    ((q).obj P ⟶ (q).obj Y) ≃+ (Q.obj P ⟶ Q.obj Y) where
  toEquiv := Equiv.ofBijective _ (hom_bijective (Y := Y) N proj)
  map_add' _ _ := Qh.map_add

theorem comparison_apply (f : P ⟶ Y) :
    comparison P Y N proj ((q).map f) = Q.map f := rfl

/-- The same source computes every target shift. -/
def shifted (P Y : CochainComplex C ℤ) (N : ℤ) [P.IsStrictlyLE N]
    (proj : ∀ i, Projective (P.X i)) (d : ℤ) :
    ((q).obj P ⟶ (q).obj (Y⟦d⟧)) ≃+ (Q.obj P ⟶ (Q.obj Y)⟦d⟧) where
  toEquiv := (comparison P (Y⟦d⟧) N proj).toEquiv.trans
    (Iso.homCongr (Iso.refl _) ((Q.commShiftIso d).app Y))
  map_add' f g := by
    change 𝟙 _ ≫ Qh.map (f+g) ≫ _ = 𝟙 _ ≫ Qh.map f ≫ _ + 𝟙 _ ≫ Qh.map g ≫ _
    rw [Qh.map_add, Preadditive.add_comp, Preadditive.comp_add]

theorem shifted_apply (d : ℤ) (f : P ⟶ Y⟦d⟧) :
    shifted P Y N proj d ((q).map f) = Q.map f ≫ ((Q.commShiftIso d).app Y).hom :=
  Category.id_comp _

end
end GLCBoundedProjective
