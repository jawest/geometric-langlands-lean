import GLCAffineCartierJacobian

/-!
# The glued scalar form line and its natural differential

Use the unit sheaves on both affine charts and the same change of frame
as for the Cartier connection. Differentiate actual regular functions on
the model by restricting them along the two open immersions.
-/

open CategoryTheory Opposite AlgebraicGeometry GLCAffineOperator
open GLCSchemeModulePullback GLCSchemeModuleComposition
open GLC1.ProjectiveLine.Equalizer (boundary)
open GLC1.ProjectiveLine.TwoChart (model Side)
namespace GLCAffineCartier.Forms
open Regular Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

section
variable {W X Y Z : Scheme.{u}} {f : W ⟶ X} {g : W ⟶ Y}
  {i : X ⟶ Z} {j : Y ⟶ Z} (h : IsPullback f g i j)
  (c : functions W ≅ functions W)

private theorem boundary_unit (i : X ⟶ Z) (f : W ⟶ X) (s : W ⟶ Z) (e : f ≫ i = s) :
    toPushUnit i ≫ boundary i f s e _ _ (pullUnitIso f).hom = toPushUnit s := by
  subst s
  change toPushUnit i ≫ (push i).map ((schemeAdj f).homEquiv _ _ (pullUnitIso f).hom) = _
  rw [show (schemeAdj f).homEquiv _ _ (pullUnitIso f).hom = toPushUnit f from
    pullUnitIso_transpose f]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (toPushUnit f).val.app (op (i ⁻¹ᵁ U)) ((toPushUnit i).val.app (op U) x) =
    (toPushUnit (f ≫ i)).val.app (op U) x
  rw [toPushUnit_app i, toPushUnit_app f, toPushUnit_app (f ≫ i)]
  rfl

local notation "a" => pullUnitIso f
local notation "b" => pullUnitIso g
local notation "G" => glue h (a ≪≫ c) b

private theorem restrict_pair :
    ∃ m : functions Z ⟶ glue h a b,
      m ≫ left h a b = toPushUnit i ∧ m ≫ right h a b = toPushUnit j := by
  have e : toPushUnit i ≫ firstMap i a = toPushUnit j ≫ secondMap h b :=
    (boundary_unit i f _ rfl).trans (boundary_unit j g _ h.w.symm).symm
  let r := square h a b
  exact ⟨r.lift _ _ e, r.lift_fst _ _ e, r.lift_snd _ _ e⟩

structure Glued where
  app : ∀ U : Z.Opens, Γ(Z, U) →+ Sec G U
  res : ∀ {U V : Z.Opens} (l : V ⟶ U) x,
    app V (Z.presheaf.map l.op x) = (G).val.map l.op (app U x)

def combine {L : SectionOp (functions X)} {T : SectionOp (functions Y)}
    (m : Matched h (pullUnitIso f) (pullUnitIso g) c L T) : Glued h c where
  app U := (m.app U).comp (((restrict_pair h).choose.val.app (op U)).hom.toAddMonoidHom)
  res := by
    intro U V l x
    change m.app V ((restrict_pair h).choose.val.app (op V) ((functions Z).val.map l.op x)) = _
    rw [PresheafOfModules.naturality_apply, m.res]
    rfl

variable {L : SectionOp (functions X)} {T : SectionOp (functions Y)} (m : Matched h (pullUnitIso f) (pullUnitIso g) c L T)

theorem combine_first (U : Z.Opens) (x : Γ(Z, U)) :
    (left h (a ≪≫ c) b).val.app (op U) ((combine h c m).app U x) =
      L.app (i ⁻¹ᵁ U) (i.app U x) := by
  refine (m.first U ((restrict_pair h).choose.val.app (op U) x)).trans ?_
  apply congrArg (L.app (i ⁻¹ᵁ U))
  exact (congrArg (fun t : functions Z ⟶ (push i).obj (functions X) =>
    t.val.app (op U) x) (restrict_pair h).choose_spec.1).trans (toPushUnit_app i U x)

theorem combine_second (U : Z.Opens) (x : Γ(Z, U)) :
    (right h (a ≪≫ c) b).val.app (op U) ((combine h c m).app U x) =
      T.app (j ⁻¹ᵁ U) (j.app U x) := by
  refine (m.second U ((restrict_pair h).choose.val.app (op U) x)).trans ?_
  apply congrArg (T.app (j ⁻¹ᵁ U))
  exact (congrArg (fun t : functions Z ⟶ (push j).obj (functions Y) =>
    t.val.app (op U) x) (restrict_pair h).choose_spec.2).trans (toPushUnit_app j U x)

end

end
end GLCAffineCartier.Forms
