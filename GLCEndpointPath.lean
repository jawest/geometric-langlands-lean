import GLCPathContraction
import Mathlib.CategoryTheory.Closed.FunctorToTypes

/-!
# The standard simplicial path object and the endpoint fiber

Use the internal Hom out of the simplicial interval. A based path
starts at zero and evaluation at its final endpoint gives the map
used to form the endpoint-path homotopy fiber.
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u

namespace GLCFoundations.EndpointPath
open PathExtension SimplicialModule

abbrev I : SSet.{u} := Δ[1]
local instance : Closed I.{u} := FunctorToTypes.closed.{u,0,0} I

variable {S T U : SSet.{u}}

abbrev path (Y : SSet.{u}) := (ihom I.{u}).obj Y

def swap (S : SSet.{u}) : I ⊗ S ⟶ S ⊗ I where
  app _ x := (x.2, x.1)
  naturality _ _ _ := rfl

def transpose (h : S ⊗ I ⟶ T) : S ⟶ path T :=
  MonoidalClosed.curry (swap S ≫ h)

def run (a : S ⟶ path T) : S ⊗ I ⟶ T :=
  (show S ⊗ I ⟶ I ⊗ S from { app := fun _ x => (x.2, x.1)
                             naturality := fun _ _ _ => rfl }) ≫ MonoidalClosed.uncurry a

theorem run_transpose (h : S ⊗ I ⟶ T) : run (transpose h) = h := by
  rw [run, transpose, MonoidalClosed.uncurry_curry]
  rfl

theorem transpose_run (a : S ⟶ path T) : transpose (run a) = a := by
  unfold transpose run
  exact MonoidalClosed.curry_uncurry a

theorem run_pre (f : U ⟶ S) (a : S ⟶ path T) :
    run (f ≫ a) = (f ▷ I) ≫ run a := by
  rw [run, MonoidalClosed.uncurry_natural_left, run]
  rfl

theorem run_injective : Function.Injective (run (S := S) (T := T)) :=
  Function.LeftInverse.injective transpose_run

def eval (T : SSet.{u}) (i : Fin 2) : path T ⟶ T :=
  endpoint (path T) i ≫ run (𝟙 (path T))

theorem run_eval (a : S ⟶ path T) (i : Fin 2) :
    endpoint S i ≫ run a = a ≫ eval T i := by
  have h := run_pre a (𝟙 _)
  rw [Category.comp_id] at h
  rw [h, eval]
  rfl

variable {k : Type u} [Field k] (Y : SimplicialObject (ModuleCat.{u} k))

abbrev based := equalizer (eval (underlying Y) 0) (zeroOn Y (path (underlying Y)))
abbrev incl : based Y ⟶ path (underlying Y) := equalizer.ι _ _
abbrev last : based Y ⟶ underlying Y := incl Y ≫ eval _ 1

theorem first : incl Y ≫ eval _ 0 = zeroOn Y (based Y) :=
  equalizer.condition _ _

def pack (h : S ⊗ I ⟶ underlying Y) (e : endpoint S 0 ≫ h = zeroOn Y S) : S ⟶ based Y :=
  equalizer.lift (transpose h) (by rw [← run_eval, run_transpose, e]; rfl)

theorem pack_incl (h : S ⊗ I ⟶ underlying Y) (e : endpoint S 0 ≫ h = zeroOn Y S) :
    pack Y h e ≫ incl Y = transpose h :=
  equalizer.lift_ι _ _

theorem pack_last (h : S ⊗ I ⟶ underlying Y) (e : endpoint S 0 ≫ h = zeroOn Y S) :
    pack Y h e ≫ last Y = endpoint S 1 ≫ h := by
  rw [last, ← Category.assoc, pack_incl, ← run_eval, run_transpose]

theorem based_ext {a b : S ⟶ based Y}
    (h : run (a ≫ incl Y) = run (b ≫ incl Y)) : a = b :=
  (cancel_mono (incl Y)).mp (run_injective h)

def base (S : SSet.{u}) : S ⟶ based Y := pack Y (zeroOn Y _) rfl

theorem run_base : run (base Y S ≫ incl Y) = zeroOn Y (S ⊗ I) := by
  rw [base, pack_incl, run_transpose]

theorem base_last : base Y S ≫ last Y = zeroOn Y S := by
  rw [base, pack_last]; rfl

variable {X : SSet.{u}}
abbrev fiber (f : X ⟶ underlying Y) := pullback f (last Y)

/-- A map to the endpoint fiber is a map to the source together with
a based path whose last value is its image. -/
def toFiber {f : X ⟶ underlying Y} (a : S ⟶ X) (b : S ⟶ based Y)
    (e : a ≫ f = b ≫ last Y) : S ⟶ fiber Y f := pullback.lift a b e

theorem toFiber_fst {f : X ⟶ underlying Y} (a : S ⟶ X) (b : S ⟶ based Y)
    (e : a ≫ f = b ≫ last Y) : toFiber Y a b e ≫ pullback.fst _ _ = a :=
  pullback.lift_fst _ _ _

theorem toFiber_snd {f : X ⟶ underlying Y} (a : S ⟶ X) (b : S ⟶ based Y)
    (e : a ≫ f = b ≫ last Y) : toFiber Y a b e ≫ pullback.snd _ _ = b :=
  pullback.lift_snd _ _ _

/-- Reindex along any map into the source, leaving the path unchanged. -/
def reindex (f : X ⟶ underlying Y) (g : S ⟶ X) :
    fiber Y (g ≫ f) ⟶ fiber Y f :=
  toFiber Y (pullback.fst _ _ ≫ g) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

def hold (S : SSet.{u}) : S ⊗ I ⟶ S where
  app _ x := x.1
  naturality _ _ _ := rfl

def diff (a b : S ⟶ underlying Y) : S ⟶ underlying Y where
  app j x := (a.app j x : Y.obj j) - b.app j x
  naturality i j f := by
    funext x
    change (a.app j (S.map f x) : Y.obj j) - b.app j (S.map f x) =
      (Y.map f).hom (a.app i x - b.app i x)
    rw [map_sub]
    exact congrArg₂ (fun r s : Y.obj j => r - s)
      (congrFun (a.naturality f) x) (congrFun (b.naturality f) x)

theorem diff_apply (a b : S ⟶ underlying Y) (j : SimplexCategoryᵒᵖ) (x : S.obj j) :
    (diff Y a b).app j x = (a.app j x : Y.obj j) - b.app j x := rfl

theorem pre_diff (g : T ⟶ S) (a b : S ⟶ underlying Y) :
    g ≫ diff Y a b = diff Y (g ≫ a) (g ≫ b) := rfl

theorem diff_self (a : S ⟶ underlying Y) : diff Y a a = zeroOn Y S := by
  apply NatTrans.ext
  funext j x
  exact sub_self (a.app j x : Y.obj j)

theorem diff_zero (a : S ⟶ underlying Y) : diff Y a (zeroOn Y S) = a := by
  apply NatTrans.ext
  funext j x
  exact sub_zero (a.app j x : Y.obj j)

section Comparison
variable (B : CochainComplex (ModuleCat.{u} k) ℤ)
variable (p : paths B ⟶ Y)

/-- Subtract the projected contraction from the constant projection.
This gives the required orientation without reversing the interval. -/
def cylinder : space B ⊗ I ⟶ underlying Y :=
  diff Y (hold _ ≫ underlyingMap p) (contraction B ≫ underlyingMap p)

theorem cylinder_start : endpoint (space B) 0 ≫ cylinder Y B p = zeroOn Y (space B) := by
  rw [cylinder, pre_diff, ← Category.assoc _ (contraction B), contraction_start, Category.id_comp]
  exact diff_self Y (underlyingMap p)

theorem cylinder_end : endpoint (space B) 1 ≫ cylinder Y B p = underlyingMap p := by
  rw [cylinder, pre_diff, ← Category.assoc _ (contraction B), contraction_end]
  have h : zeroOn (paths B) (space B) ≫ underlyingMap p = zeroOn Y (space B) := by
    apply NatTrans.ext
    funext j x
    exact map_zero (p.app j).hom
  rw [h]
  exact diff_zero Y (underlyingMap p)

def compare : space B ⟶ based Y := pack Y (cylinder Y B p) (cylinder_start Y B p)

theorem compare_run : run (compare Y B p ≫ incl Y) = cylinder Y B p := by
  rw [compare, pack_incl, run_transpose]

theorem compare_last : compare Y B p ≫ last Y = underlyingMap p := by
  rw [compare, pack_last, cylinder_end]

theorem compare_base : zeroOn (paths B) S ≫ compare Y B p = base Y S := by
  apply based_ext
  rw [Category.assoc, run_pre, compare_run, run_base]
  apply NatTrans.ext
  funext j x
  change (p.app j).hom 0 - (p.app j).hom ((contraction B).app j ((0 : (paths B).obj j), x.2)) = 0
  rw [contraction_zero_apply, sub_self]

def change (f : X ⟶ underlying Y) :
    pullback f (underlyingMap p) ⟶ fiber Y f :=
  toFiber Y (pullback.fst _ _) (pullback.snd _ _ ≫ compare Y B p)
    (by rw [Category.assoc, compare_last, pullback.condition])

theorem change_natural (f : X ⟶ underlying Y) (g : S ⟶ X) :
    pullback.lift (pullback.fst (g ≫ f) (underlyingMap p) ≫ g) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition]) ≫ change Y B p f =
      change Y B p (g ≫ f) ≫ reindex Y f g := by
  apply pullback.hom_ext <;> simp only [change, reindex, toFiber, Category.assoc,
    pullback.lift_fst, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_fst_assoc]

end Comparison
end GLCFoundations.EndpointPath
