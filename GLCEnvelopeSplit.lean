import GLCEnvelopePoset
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex.Envelope
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {X Y A : Ch k}

abbrev U (X : Ch k) (i : ℤ) := LinearMap.ker (fieldCyclesRetraction X i).hom
abbrev H (X : Ch k) (i : ℤ) := X.homology i
abbrev unitH (X : Ch k) (i : ℤ) : H X i →ₗ[k] X.X i :=
  ((fieldCohomologyModelMap X).f i).hom

theorem cycles_fixed {i : ℤ} {x : X.X i} (h : (X.d i (i+1)).hom x = 0) :
    (X.iCycles i).hom ((fieldCyclesRetraction X i).hom x) = x := by
  let g : ModuleCat.of k k ⟶ X.X i := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
  have e : g ≫ X.d i (i+1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (X.d i (i+1)).hom (a • x) = 0
    rw [map_smul,h,smul_zero]
  let v := X.liftCycles g (i+1) ((ComplexShape.up ℤ).next_eq'
    (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)) e
  have a : g ≫ fieldCyclesRetraction X i ≫ X.iCycles i = g := by
    have b : v ≫ X.iCycles i = g := liftCycles_i _ _ _ _ _
    rw [← b,assoc,fieldCyclesRetraction_comp_assoc]
  have l := congrArg (fun f => ModuleCat.Hom.hom f (1 : k)) a
  change (X.iCycles i).hom ((fieldCyclesRetraction X i).hom ((1 : k) • x)) = (1 : k) • x at l
  rwa [one_smul] at l

theorem detectU {i j : ℤ} (h : i+1 = j) (x : U X i) (a : (X.d i j).hom x.val = 0) :
    x = 0 := by
  subst j
  have u := (cycles_fixed (X := X) a).symm
  rw [show (fieldCyclesRetraction X i).hom x.val = 0 from x.property,map_zero] at u
  exact Subtype.ext u

abbrev Block (X : Ch k) (i : ℤ) := H X i × U X i × U X (i-1)

def combine (X : Ch k) (i : ℤ) : Block X i →ₗ[k] X.X i :=
  (unitH X i).coprod ((U X i).subtype.coprod
    ((X.d (i-1) i).hom.comp (U X (i-1)).subtype))

theorem d_combine (i j : ℤ) (v : Block X i) :
    (X.d i j).hom (combine X i v) = (X.d i j).hom v.2.1.val := by
  have e : (X.d i j).hom (unitH X i v.1) = 0 := by
    change ((fieldCohomologySection X i ≫ X.iCycles i) ≫ X.d i j).hom v.1 = 0
    rw [assoc,iCycles_d,comp_zero]; rfl
  have g : (X.d i j).hom ((X.d (i-1) i).hom v.2.2.val) = 0 := by
    change (X.d (i-1) i ≫ X.d i j).hom _ = _
    rw [d_comp_d];rfl
  change (X.d i j).hom (unitH X i v.1 + (v.2.1.val + (X.d (i-1) i).hom v.2.2.val)) = _
  rw [map_add,map_add,e,g,zero_add,add_zero]

theorem injective (X : Ch k) (i : ℤ) : Function.Injective (combine X i) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨h,u,b⟩ e
  have a := d_combine i (i+1) (X := X) (h,u,b)
  rw [e,map_zero] at a
  obtain rfl := detectU (X := X) rfl u a.symm
  let p := (fieldCohomologyModelProjection X).f i
  have l : p.hom (unitH X i h) = h := by
    change ((fieldCohomologyModelMap X ≫ fieldCohomologyModelProjection X).f i).hom h = _
    rw [fieldCohomologyModelMap_projection];rfl
  have g : p.hom ((X.d (i-1) i).hom b.val) = 0 := by
    change (X.d (i-1) i ≫ (fieldCohomologyModelProjection X).f i).hom b.val = _
    rw [← Hom.comm,show (zeroDifferentialComplex (fun j => X.homology j)).d (i-1) i = 0 from rfl,comp_zero]
    rfl
  change unitH X i h + (0 + (X.d (i-1) i).hom b.val) = 0 at e
  rw [zero_add] at e
  have r := congrArg p.hom e
  rw [map_add,l,g,add_zero,map_zero] at r
  subst h
  rw [map_zero,zero_add] at e
  obtain rfl := detectU (X := X) (by omega) b e
  rfl


def freePart (X : Ch k) (i : ℤ) (x : X.X i) : U X i :=
  ⟨x - (X.iCycles i).hom ((fieldCyclesRetraction X i).hom x),by
    change (fieldCyclesRetraction X i).hom (_ - _) = 0
    rw [map_sub]
    change _ - (X.iCycles i ≫ fieldCyclesRetraction X i).hom _ = 0
    rw [fieldCyclesRetraction_comp]
    exact sub_self _⟩

theorem surjective (X : Ch k) (i : ℤ) : Function.Surjective (combine X i) := by
  intro x
  let a := (fieldCyclesRetraction X i).hom x
  let y := (X.homologyπ i).hom a
  let D := ShortComplex.mk (X.toCycles (i-1) i) (X.homologyπ i) (X.toCycles_comp_homologyπ _ _)
  have hd : D.Exact := D.exact_of_g_is_cokernel (X.homologyIsCokernel (i-1) i (by simp))
  have l : D.g.hom (a - (fieldCohomologySection X i).hom y) = 0 := by
    rw [map_sub]
    change y - (fieldCohomologySection X i ≫ X.homologyπ i).hom y = 0
    rw [fieldCohomologySection_π]
    exact sub_self _
  obtain ⟨b,e⟩ := D.moduleCat_exact_iff.mp hd _ l
  have r : (X.d (i-1) i).hom (freePart X (i-1) b).val =
      (X.iCycles i).hom a - unitH X i y := by
    unfold freePart
    dsimp only
    rw [map_sub]
    change (X.d (i-1) i).hom b - (X.iCycles (i-1) ≫ X.d (i-1) i).hom _ = _
    rw [iCycles_d,← toCycles_i]
    change (X.iCycles i).hom (D.f.hom b) - 0 = _
    rw [e,map_sub,sub_zero]
    rfl
  refine ⟨(y,freePart X i x,freePart X (i-1) b),?_⟩
  change unitH X i y + (x - (X.iCycles i).hom a + (X.d (i-1) i).hom (freePart X (i-1) b).val) = x
  rw [r]
  abel

def decompose (X : Ch k) (i : ℤ) : X.X i ≃ₗ[k] Block X i :=
  (LinearEquiv.ofBijective (combine X i) ⟨injective X i,surjective X i⟩).symm
end GLCFoundations.FiniteSubcomplex.Envelope
