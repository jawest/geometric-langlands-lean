import GLCAffineCartierRegular

/-!
# From chart operators to an operator on the equalizer sheaf

The target gluing uses a changed zero-chart frame. This allows the
components of a differential to transform differently from the sections
being differentiated. Uniqueness in the equalizer gives naturality.
-/

open CategoryTheory Opposite AlgebraicGeometry
open GLCSchemeModulePullback GLCSchemeModuleComposition
open GLC1.ProjectiveLine.Equalizer (boundary)
namespace GLCAffineCartier.Regular
open Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000

variable {W X Y Z : Scheme.{u}}
  {p : W ⟶ X} {q : W ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
  {M : X.Modules} {N : Y.Modules} {D : W.Modules}
  (h : IsPullback p q i j) (a : (pull p).obj M ≅ D) (b : (pull q).obj N ≅ D)
  (c : D ≅ D) (L : SectionOp M) (T : SectionOp N)

local notation "F" => glue h a b
local notation "G" => glue h (a ≪≫ c) b
local notation "l" => left h a b
local notation "r" => right h a b
local notation "l'" => left h (a ≪≫ c) b
local notation "r'" => right h (a ≪≫ c) b

/-- A map of the underlying additive sheaves, with its chart formulas. -/
structure Matched where
  app : ∀ U : Z.Opens, Sec F U →+ Sec G U
  res : ∀ {U V : Z.Opens} (d : V ⟶ U) (x : Sec F U),
    app V ((F).val.map d.op x) = (G).val.map d.op (app U x)
  first : ∀ (U : Z.Opens) (x : Sec F U),
    (l').val.app (op U) (app U x) = (L.direct i).app U ((l).val.app (op U) x)
  second : ∀ (U : Z.Opens) (x : Sec F U),
    (r').val.app (op U) (app U x) = (T.direct j).app U ((r).val.app (op U) x)

private theorem boundary_covariant (s : W ⟶ Z) (e : q ≫ j = s) (E : SectionOp D)
    (hb : Horizontal T (E.direct q) ((schemeAdj q).homEquiv _ _ b.hom)) :
    Horizontal (T.direct j) (E.direct s) (boundary j q s e N D b.hom) := by
  subst s
  exact fun U x => hb (j ⁻¹ᵁ U) x

private theorem first_change (i : X ⟶ Z) :
    firstMap i (a ≪≫ c) = firstMap i a ≫ (push (p ≫ i)).map c.hom := by
  change (push i).map ((schemeAdj p).homEquiv _ _ (a.hom ≫ c.hom)) = _
  rw [Adjunction.homEquiv_naturality_right, Functor.map_comp]
  rfl

theorem matched (E J : SectionOp D)
    (ha : Horizontal L (E.direct p) ((schemeAdj p).homEquiv _ _ a.hom))
    (hb : Horizontal T (J.direct q) ((schemeAdj q).homEquiv _ _ b.hom))
    (hc : ∀ U x, c.hom.val.app (op U) (E.app U x) = J.app U x) :
    Nonempty (Matched h a b c L T) := by
  have hh (U : Z.Opens) (x : Sec F U) :
      (firstMap i (a ≪≫ c)).val.app (op U) ((L.direct i).app U ((l).val.app (op U) x)) =
      (secondMap h b).val.app (op U) ((T.direct j).app U ((r).val.app (op U) x)) := by
    rw [first_change]
    refine Eq.trans ?_ (boundary_covariant b T _ h.w.symm J hb U ((r).val.app (op U) x)).symm
    exact (congrArg (c.hom.val.app (op ((p ≫ i) ⁻¹ᵁ U)))
      (ha (i ⁻¹ᵁ U) ((l).val.app (op U) x))).trans
        ((hc _ _).trans (congrArg ((J.direct (p ≫ i)).app U) (compatible h a b U x)))
  have lift (U : Z.Opens) (x : Sec F U) :=
    ((sections_iff h (a ≪≫ c) b U _ _).mpr (hh U x))
  let opD (U : Z.Opens) (x : Sec F U) := (lift U x).exists.choose
  have hl (U : Z.Opens) (x : Sec F U) :
      (l').val.app (op U) (opD U x) = (L.direct i).app U ((l).val.app (op U) x) :=
    (lift U x).exists.choose_spec.1
  have hr (U : Z.Opens) (x : Sec F U) :
      (r').val.app (op U) (opD U x) = (T.direct j).app U ((r).val.app (op U) x) :=
    (lift U x).exists.choose_spec.2
  have uniq (U : Z.Opens) (x : Sec F U) (y : Sec G U)
      (e : (l').val.app (op U) y = (L.direct i).app U ((l).val.app (op U) x))
      (e' : (r').val.app (op U) y = (T.direct j).app U ((r).val.app (op U) x)) : opD U x = y :=
    (lift U x).unique ⟨hl U x, hr U x⟩ ⟨e, e'⟩
  have plus (U : Z.Opens) (x y : Sec F U) : opD U (x + y) = opD U x + opD U y := by
    apply uniq
    · simp only [map_add, hl]
    · simp only [map_add, hr]
  refine ⟨⟨fun U => AddMonoidHom.mk' (opD U) (plus U), ?_, hl, hr⟩⟩
  intro U V d x
  change opD V ((F).val.map d.op x) = (G).val.map d.op (opD U x)
  apply uniq
  · rw [PresheafOfModules.naturality_apply, hl, PresheafOfModules.naturality_apply,
      SectionOp.res]
  · rw [PresheafOfModules.naturality_apply, hr, PresheafOfModules.naturality_apply,
      SectionOp.res]

end
end GLCAffineCartier.Regular
