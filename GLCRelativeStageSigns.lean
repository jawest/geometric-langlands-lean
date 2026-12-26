import GLCRelativeStageTrack
import GLCSignedSpanTest

/-! A genuinely late triangle. The first target has an extra summand
on which the long side is the identity and the composite is zero.
After projection, the cone track exists and has signed differential −1. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
universe u v
namespace GLCFoundations.FilteredField.RelativeStage
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
variable {J : Type u} [SmallCategory J] [IsFiltered J] {i : J}

namespace Late
open SignedSpan.Rational (line value value_a)
open HomologicalComplex CochainComplex CochainComplex.HomComplex Preadditive

abbrev f : line ⟶ line := -𝟙 line
abbrev T : Ch ℚ := mappingCone f
abbrev P : Ch ℚ := T ⊞ line
abbrev π : P ⟶ T := biprod.fst
abbrev D : Fin 2 ⥤ Ch ℚ := ComposableArrows.mk₁ π
def last : IsTerminal (1 : Fin 2) :=
  IsTerminal.ofUniqueHom (fun i => homOfLE (Fin.le_last i)) (fun _ _ => Subsingleton.elim _ _)
abbrev q := coconeOfDiagramTerminal last D
abbrev g : line ⟶ P := mappingCone.inr f ≫ biprod.inl
abbrev l : line ⟶ P := biprod.inr
theorem leg_zero : q.ι.app 0 = π := rfl

theorem line_test : (𝟙 line : line ⟶ line) ≠ 0 := by
  intro e
  have a : value (𝟙 line) = 1 := value_a
  rw [e] at a
  simp [value] at a

theorem loss : l ≠ 0 ∧ l ≫ π = 0 ∧ ¬ Mono π := by
  have e : l ≠ 0 := by
    intro h
    have a : l ≫ (biprod.snd : P ⟶ line) = 𝟙 line := biprod.inr_snd
    rw [h,zero_comp] at a
    exact line_test a.symm
  refine ⟨e,biprod.inr_fst,?_⟩
  intro h
  exact e ((cancel_mono π).mp (by rw [zero_comp]; exact biprod.inr_fst))

theorem early : IsEmpty (Track f g l) := by
  constructor
  intro w
  let b : P ⟶ line := biprod.snd
  let h := w.read.comp (Cochain.ofHom b) (add_zero _)
  have z : δ (-1) 0 h = 0 := by
    ext i
    rw [δ_v (-1) 0 rfl _ i i (add_zero i) (i-1) (i+1) rfl rfl]
    simp [line,singleAt]
  unfold h at z
  rw [δ_comp_ofHom,w.differential,Cochain.sub_comp,
    ← Cochain.ofHom_comp,← Cochain.ofHom_comp] at z
  have a : (f ≫ g) ≫ b = 0 := by simp [g,b]
  have c : l ≫ b = 𝟙 line := biprod.inr_snd
  rw [a,c,Cochain.ofHom_zero,zero_sub,neg_eq_zero] at z
  exact line_test (Cochain.ofHom_injective (z.trans (Cochain.ofHom_zero _ _).symm))

def late : Track f (g ≫ q.ι.app 0) (l ≫ q.ι.app 0) where
  path := ConeTrack.conePath ℚ f
  src := by rw [leg_zero,loss.2.1,map_zero]; exact ConeTrack.conePath_src ℚ f
  tgt := by rw [leg_zero,g,assoc]; simp only [π,biprod.inl_fst,comp_id]
            exact ConeTrack.conePath_tgt ℚ f

def scalar (h : Cochain line T 0) : ℚ :=
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
  (e.inv ≫ h.v 0 0 rfl ≫ (mappingCone.snd f).v 0 0 rfl ≫ e.hom).hom (1 : ℚ)

theorem signed (w : Track f (g ≫ q.ι.app 0) (l ≫ q.ι.app 0)) :
    scalar (δ (-1) 0 w.read) = -1 := by
  rw [w.differential,leg_zero,loss.2.1,Cochain.ofHom_zero,sub_zero]
  have a : f ≫ g ≫ π = -mappingCone.inr f := by
    rw [g,assoc,show (biprod.inl : T ⟶ P) ≫ π = 𝟙 T from biprod.inl_fst,comp_id]
    exact (neg_comp _ _).trans (congrArg Neg.neg (id_comp _))
  rw [a]
  simp [scalar,mappingCone.inr_f_snd_v_assoc]

theorem no_strict (w : Track f (g ≫ q.ι.app 0) (l ≫ q.ι.app 0)) : w.read ≠ 0 := by
  intro h
  have a := signed w
  rw [h,δ_zero] at a
  simp [scalar] at a

theorem oriented : scalar (δ (-1) 0 (-late.read)) = 1 ∧
    ∀ w : Track f (g ≫ q.ι.app 0) (l ≫ q.ι.app 0), w.read ≠ -late.read := by
  have s : scalar (δ (-1) 0 (-late.read)) = 1 := by
    rw [δ_neg]
    have eq (h : Cochain line T 0) : scalar (-h) = -scalar h := by simp [scalar]
    rw [eq,signed,neg_neg]
  refine ⟨s,fun w e => ?_⟩
  have t := signed w
  rw [e,s] at t
  norm_num at t

theorem actual :
    letI := mappingSimplicialCategory (A:=ModuleCat ℚ) ℚ
    scalar (δ (-1) 0 ((simplexRead ℚ line T 1).hom
      (CoherentNerve.trianglePath (C:=Ch ℚ) late.simplex))) = -1 := by
  letI := mappingSimplicialCategory (A:=ModuleCat ℚ) ℚ
  rw [late.recover]
  exact signed late

end Late

end GLCFoundations.FilteredField.RelativeStage
