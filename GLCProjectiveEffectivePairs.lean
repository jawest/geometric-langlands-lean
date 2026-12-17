import GLCProjectiveEffectiveSpace

/-! Matching pairs of module sections on an arbitrary scheme. Glue additive operators, even when the source and target have different transition maps. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Cartier.Direct
open LaurentPolynomial (T)

variable {Y : Scheme.{u}} {F : Side.{u} → Y.Modules} {G : Y.Modules}
    (r s : ∀ i, F i ⟶ G)

def pairs : Y.Modules := pullback (r Side.zero) (r Side.infinity)

def pr : ∀ i, pairs r ⟶ F i
  | .zero => pullback.fst _ _
  | .infinity => pullback.snd _ _

theorem pb : IsPullback (pr r Side.zero) (pr r Side.infinity) (r Side.zero) (r Side.infinity) :=
  IsPullback.of_hasPullback _ _

theorem matched (U : Y.Opens) (x : Sec (pairs r) U) :
    (r Side.zero).val.app (op U) ((pr r Side.zero).val.app (op U) x) =
    (r Side.infinity).val.app (op U) ((pr r Side.infinity).val.app (op U) x) :=
  congrArg (fun f : pairs r ⟶ G => f.val.app (op U) x) (pb r).w

theorem unique (U : Y.Opens) {x y : Sec (pairs r) U}
    (h : ∀ i, (pr r i).val.app (op U) x = (pr r i).val.app (op U) y) : x = y :=
  ((Equalizer.lift_on_open _ _ (pb r) U _ _).mpr (matched r U y)).unique
    ⟨h Side.zero, h Side.infinity⟩ ⟨rfl,rfl⟩

variable (d : ∀ i, SectionOp (F i)) (e : SectionOp G)
def Covariant : Prop := ∀ i U (x : Sec (F i) U),
    (s i).val.app (op U) ((d i).app U x) = e.app U ((r i).val.app (op U) x)

variable (h : Covariant r s d e)
include h

theorem solution (U : Y.Opens) (x : Sec (pairs r) U) :
    ∃! y : Sec (pairs s) U, ∀ i, (pr s i).val.app (op U) y =
      (d i).app U ((pr r i).val.app (op U) x) := by
  have w := (h Side.zero U ((pr r Side.zero).val.app (op U) x)).trans
    ((congrArg (e.app U) (matched r U x)).trans (h Side.infinity U _).symm)
  obtain ⟨y, ⟨a,b⟩,hy⟩ := (Equalizer.lift_on_open _ _ (pb s) U _ _).mpr w
  exact ⟨y, fun i => by cases i; exact a; exact b, fun z hz => hy z ⟨hz _,hz _⟩⟩

def operation (U : Y.Opens) : Sec (pairs r) U →+ Sec (pairs s) U :=
  AddMonoidHom.mk' (fun x => (solution r s d e h U x).exists.choose) (by
    intro x y
    apply unique
    intro i
    dsimp only
    rw [(solution r s d e h U (x+y)).exists.choose_spec i, map_add, map_add, map_add,
      (solution r s d e h U x).exists.choose_spec i, (solution r s d e h U y).exists.choose_spec i])

theorem operation_chart (U : Y.Opens) (x : Sec (pairs r) U) (i : Side.{u}) :
    (pr s i).val.app (op U) (operation r s d e h U x) =
      (d i).app U ((pr r i).val.app (op U) x) :=
  (solution r s d e h U x).exists.choose_spec i

theorem operation_res {U V : Y.Opens} (a : V ⟶ U) (x : Sec (pairs r) U) :
    operation r s d e h V ((pairs r).val.map a.op x) =
      (pairs s).val.map a.op (operation r s d e h U x) := by
  apply unique
  intro i
  rw [operation_chart, PresheafOfModules.naturality_apply, PresheafOfModules.naturality_apply,
    operation_chart]
  exact (d i).res a _

end
end GLC1.ProjectiveLine.Effective
