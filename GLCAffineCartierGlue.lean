import GLCAffineCartierOpenUnit
import GLCProjectiveLineCharts

/-!
# Gluing modules on two open subschemes

Both restriction isomorphisms take values in the same module on the
intersection. The equalizer of the two maps from the product of the direct
images recovers each chart and the prescribed overlap identification.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open GLCSchemeModulePullback GLCSchemeModuleComposition
open GLC1.ProjectiveLine.Equalizer GLC1.ProjectiveLine.Charts
namespace GLCAffineCartier.Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

section
variable {W X Y Z : Scheme.{u}}
  {p : W ⟶ X} {q : W ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
  {M : X.Modules} {N : Y.Modules} {D : W.Modules}
  (h : IsPullback p q i j) (a : (pull p).obj M ≅ D) (b : (pull q).obj N ≅ D)

def firstMap (i : X ⟶ Z) (a : (pull p).obj M ≅ D) :
    (push i).obj M ⟶ (push (p ≫ i)).obj D :=
  boundary i p (p ≫ i) rfl M D a.hom

def secondMap : (push j).obj N ⟶ (push (p ≫ i)).obj D :=
  boundary j q (p ≫ i) h.w.symm N D b.hom

local notation "f₀" => firstMap i a
local notation "f₁" => secondMap h b

theorem first_top (i : X ⟶ Z) (a : (pull p).obj M ≅ D) (x : M.val.obj (op ⊤)) :
    (firstMap i a).val.app (op ⊤) x =
      ((schemeAdj p).homEquiv _ _ a.hom).val.app (op ⊤) x := rfl

theorem second_top (x : N.val.obj (op ⊤)) :
    (f₁).val.app (op ⊤) x = ((schemeAdj q).homEquiv _ _ b.hom).val.app (op ⊤) x :=
  boundary_top j q (p ≫ i) h.w.symm N D b.hom x

def glue : Z.Modules := equalizer (prod.fst ≫ f₀) (prod.snd ≫ f₁)

def left : glue h a b ⟶ (push i).obj M :=
  equalizer.ι (prod.fst ≫ f₀) (prod.snd ≫ f₁) ≫ prod.fst

def right : glue h a b ⟶ (push j).obj N :=
  equalizer.ι (prod.fst ≫ f₀) (prod.snd ≫ f₁) ≫ prod.snd

theorem square : IsPullback (left h a b) (right h a b) f₀ f₁ :=
  product_equalizer _ _

theorem compatible (U : Z.Opens) (x : (glue h a b).val.obj (op U)) :
    (f₀).val.app (op U) ((left h a b).val.app (op U) x) =
      (f₁).val.app (op U) ((right h a b).val.app (op U) x) :=
  congrArg (fun t : glue h a b ⟶ (push (p ≫ i)).obj D =>
    t.val.app (op U) x) (square h a b).w

theorem sections_iff (U : Z.Opens) (s : ((push i).obj M).val.obj (op U))
    (t : ((push j).obj N).val.obj (op U)) :
    (∃! x : (glue h a b).val.obj (op U),
      (left h a b).val.app (op U) x = s ∧ (right h a b).val.app (op U) x = t) ↔
    (f₀).val.app (op U) s = (f₁).val.app (op U) t :=
  lift_on_open _ _ (square h a b) U s t

private theorem boundary_on_image (l : X ⟶ Z) (r : W ⟶ X) [IsOpenImmersion r]
    (s : W ⟶ Z) (e : r ≫ l = s) (t : (pull r).obj M ≅ D)
    (U : Z.Opens) (hu : l ⁻¹ᵁ U ≤ r.opensRange) :
    Function.Bijective ((boundary l r s e M D t.hom).val.app (op U)) := by
  subst s
  have hb := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} W.ringCatSheaf (op (r ⁻¹ᵁ l ⁻¹ᵁ U))).mapIso t).hom
  exact hb.comp (unit_bijective r M _ hu)

variable [IsOpenImmersion i] [IsOpenImmersion j]

omit [IsOpenImmersion i] in
private theorem range_eq (h : IsPullback p q i j) [IsOpenImmersion p] :
    p.opensRange = i ⁻¹ᵁ j.opensRange := by
  have he := Scheme.Hom.opensRange_comp_of_isIso h.isoPullback.hom (pullback.fst i j)
  have heq (s t : W ⟶ X) [IsOpenImmersion s] [IsOpenImmersion t] (e : s = t) :
      s.opensRange = t.opensRange := by subst t; rfl
  rw [heq _ _ h.isoPullback_hom_fst] at he
  exact he.trans (IsOpenImmersion.opensRange_pullback_fst_of_right j i)

variable [IsOpenImmersion p] [IsOpenImmersion q]
omit [IsOpenImmersion p] [IsOpenImmersion j] in
theorem left_bijective (U : Z.Opens) (hu : U ≤ i.opensRange) :
    Function.Bijective ((left h a b).val.app (op U)) :=
  first_bijective (sections_iff h a b U) (compatible h a b U)
    (boundary_on_image j q (p ≫ i) h.w.symm b U
      ((j.preimage_le_preimage_of_le hu).trans (range_eq h.flip).ge))

omit [IsOpenImmersion q] [IsOpenImmersion i] in
theorem right_bijective (U : Z.Opens) (hu : U ≤ j.opensRange) :
    Function.Bijective ((right h a b).val.app (op U)) := by
  have hb := boundary_on_image i p (p ≫ i) rfl a U
    ((i.preimage_le_preimage_of_le hu).trans (range_eq h).ge)
  refine first_bijective (b := (left h a b).val.app (op U))
    (f := (f₁).val.app (op U)) ?_ (fun x => (compatible h a b U x).symm) hb
  intro s t
  exact (existsUnique_congr (fun _ => and_comm)).trans ((sections_iff h a b U t s).trans eq_comm)

def leftIso : (pull i).obj (glue h a b) ≅ M :=
  haveI := GLCOpenModuleCriterion.isIso_adjoint i (left h a b) (left_bijective h a b)
  asIso (((schemeAdj i).homEquiv _ _).symm (left h a b))

def rightIso : (pull j).obj (glue h a b) ≅ N :=
  haveI := GLCOpenModuleCriterion.isIso_adjoint j (right h a b) (right_bijective h a b)
  asIso (((schemeAdj j).homEquiv _ _).symm (right h a b))

theorem overlap_square :
    (onOverlap i p (p ≫ i) rfl (leftIso h a b)).hom ≫ a.hom =
      (onOverlap j q (p ≫ i) h.w.symm (rightIso h a b)).hom ≫ b.hom := by
  apply ((schemeAdj (p ≫ i)).homEquiv _ _).injective
  have hl : (schemeAdj i).homEquiv _ _ (leftIso h a b).hom = left h a b :=
    Equiv.apply_symm_apply _ _
  have hr : (schemeAdj j).homEquiv _ _ (rightIso h a b).hom = right h a b :=
    Equiv.apply_symm_apply _ _
  rw [onOverlap_adjoint, onOverlap_adjoint, hl, hr]
  exact (square h a b).w

end
end
end GLCAffineCartier.Geometry
