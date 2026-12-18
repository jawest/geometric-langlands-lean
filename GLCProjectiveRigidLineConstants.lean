import GLCProjectiveRigidLineOrigin

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.RigidLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation:max "𝒪" X:max => SheafOfModules.unit (Scheme.ringCatSheaf X)

/-! Constants in the global structure ring and their action on the actual sheaf. -/
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "Z" => space k
local notation:max "B" R:max => Spec (CommRingCat.of R)
local notation "Y₀" => model k
local notation "ι₀" => AFrame.inclusion k
variable {S : (space k).Modules}


def constant (u : Kˣ) : Γ(Z,⊤)ˣ :=
  Units.map (structureMap k).appTop.hom.toMonoidHom
    (Units.map (StructureSheaf.toOpen K ⊤).hom.toMonoidHom u)

theorem eval_constant (u : Kˣ) :
    (origin k).appTop (constant u).val = StructureSheaf.toOpen K ⊤ u.val := by
  change ((structureMap k).appTop ≫ (origin k).appTop) (StructureSheaf.toOpen K ⊤ u.val) = _
  rw [← Scheme.comp_appTop, section_base]
  rfl

theorem constants_inj : Function.Injective (constant (k := k)) := by
  intro a b h
  apply Units.ext
  apply (AFrame.poly_bij K).1
  rw [← eval_constant, ← eval_constant, h]

theorem constants_onto : Function.Surjective (constant (k := k)) := by
  intro v
  obtain ⟨a,ha⟩ := (AFrame.poly_bij K).2 ((origin k).appTop v.val)
  obtain ⟨b,hb⟩ := (AFrame.poly_bij K).2 ((origin k).appTop v.inv)
  have ab : a * b = 1 := by
    apply (AFrame.poly_bij K).1
    rw [map_mul,ha,hb,map_one]
    exact (map_mul (origin k).appTop.hom v.val v.inv).symm.trans
      ((congrArg (origin k).appTop v.val_inv).trans (map_one (origin k).appTop.hom))
  refine ⟨⟨a,b,ab,(mul_comm _ _).trans ab⟩,?_⟩
  apply Units.ext
  apply origin_inj
  rw [eval_constant]
  exact ha

theorem cross {P Q R W : Scheme.{u}} (j : Q ⟶ W) (p : P ⟶ Q)
    (o : R ⟶ W) (r : P ⟶ R) (h : p ≫ j = r ≫ o) (v : Γ(W,⊤)) :
    p.appTop (j.appTop v) = r.appTop (o.appTop v) :=
  congrArg (fun i : P ⟶ W => i.appTop v) h

theorem point_constant (u : Kˣ) :
    (point k).appTop ((ι₀).appTop (constant u).val) =
      StructureSheaf.toOpen k ⊤ u.val.fst := by
  refine (cross ι₀ (point k) (origin k) (drop k) (square k) (constant u).val).trans ?_
  exact (congrArg (drop k).appTop (eval_constant u)).trans (pull_const (thick k).π ⊤ u.val)

def shift (c : k) : 𝒪 Z ≅ 𝒪 Z := scalar (constant (step c))

theorem same_special (e : S ≅ 𝒪 Z) (u : Kˣ) :
    restrict ι₀ e = restrict ι₀ (e ≪≫ scalar (constant u)) ↔ u.val.fst = 1 := by
  rw [← ratio_eq, Units.ext_iff, ratio_restrict, ratio_post, Units.val_one,
    ← (point_inj k).eq_iff, point_constant, map_one, ← (AFrame.poly_bij k).1.eq_iff]
  rw [map_one]

theorem shifted (e : S ≅ 𝒪 Z) (c : k) :
    restrict ι₀ (e ≪≫ shift c) = restrict ι₀ e :=
  ((same_special e (step c)).mpr rfl).symm

theorem ambiguity (e f : S ≅ 𝒪 Z) (h : restrict ι₀ e = restrict ι₀ f) :
    ∃! c : k, f = e ≪≫ shift c := by
  obtain ⟨u,hu⟩ := constants_onto (ratioOf e f)
  have g : f = e ≪≫ scalar (constant u) := ratio_inj e (hu.symm.trans (ratio_post _ _).symm)
  rw [g] at h
  have d := step_all u ((same_special e u).mp h)
  refine ⟨u.val.snd, ?_,?_⟩
  · change f = e ≪≫ scalar (constant (step u.val.snd))
    rw [d,g]
  intro c hc
  apply step_injective
  apply constants_inj
  rw [d,hu,hc,shift,ratio_post]

theorem shift_add (a b : k) : shift (a+b) = shift a ≪≫ shift b := by
  apply read_inj
  apply Units.ext
  change (unitValue (scalar _)).val = coordEnd Z ((shift a).hom ≫ (shift b).hom)
  rw [coord_comp,read_scalar]
  change _ = (unitValue (scalar (constant (step a)))).val *
    (unitValue (scalar (constant (step b)))).val
  rw [read_scalar,read_scalar,step_add]
  unfold constant
  rw [map_mul,map_mul,Units.val_mul]

end
end GLC1.ProjectiveLine.RigidLine
