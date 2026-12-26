import GLCAmitsurWindowTest
import GLCAmitsurSphereCycles

/-! A shifted identity disk over ℤ. Cutting one step too high creates a mod-two cohomology class which has no preimage. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 265000
set_option synthInstance.maxHeartbeats 180000
open GLCAmitsurWindow GLCAmitsurLong GLCAmitsurLoop GLCDoldKanLoop Simplicial
open CategoryTheory.Abelian.DoldKan (N)
namespace GLCAmitsurSphere
variable {A : Type u} [CommRing A]
variable {X Y U V : ZCh A}
variable (P : SimplicialObject (ModuleCat.{u} A))

open GLCAmitsurRoofTest (line)
open GLCAmitsurShiftTest (R two reduce reduce_ne doubled)
open GLCAmitsurUnsplit (lowerR)
attribute [local instance 2000] ModuleCat.instLinear
attribute [local instance] lowerR above

theorem missed (f : X ⟶ Y) [Epi (f.f (-3))] [Mono (f.f (-2))]
    (x : X.X (-2)) (hx : X.d (-2) (-1) x ≠ 0)
    (c : Y.cycles (-2)) (hc : Y.iCycles (-2) c = f.f (-2) x) (v : X.homology (-2)) :
    homologyMap f (-2) v ≠ Y.homologyπ (-2) c := by
  intro e
  obtain ⟨u,rfl⟩ := (ModuleCat.epi_iff_surjective (X.homologyπ (-2))).mp inferInstance v
  rw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply] at e
  obtain ⟨y,hy⟩ := (boundary Y (-3) (-2) (show (-3:ℤ)+1 = -2 by decide) (c - cyclesMap f (-2) u)).mp
    (by rw [map_sub,e,sub_self])
  obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective (f.f (-3))).mp inferInstance y
  rw [map_sub,hc,← ModuleCat.comp_apply,f.comm,ModuleCat.comp_apply,
      ← ModuleCat.comp_apply (cyclesMap _ _) _,cyclesMap_i,ModuleCat.comp_apply,← map_sub] at hy
  have t := (ModuleCat.mono_iff_injective (f.f (-2))).mp inferInstance hy
  apply hx
  rw [← sub_add_cancel x (X.iCycles (-2) u),← t,map_add,← ModuleCat.comp_apply,
    d_comp_d,← ModuleCat.comp_apply,iCycles_d]
  exact zero_add _

abbrev J := disk⟦(-1:ℤ)⟧
abbrev K := tail J 2

def seed : Cochain disk R (-1) :=
  Cochain.mk fun i j _ =>
    if hi : i = 1 then
      if hj : j = 0 then
        (disk.XIsoOfEq hi).hom ≫ (e₁ (𝟙 line)).hom ≫ reduce ≫
          (singleObjXSelf (ComplexShape.up ℤ) 0 two).inv ≫ (R.XIsoOfEq hj).inv
      else 0
    else 0

theorem seed_live : δ (-1) 0 seed ≠ 0 := by
  intro h
  have e := congrArg (fun z : Cochain disk R 0 => z.v 0 0 rfl) h
  dsimp only at e
  rw [δ_v (-1) 0 rfl seed 0 0 rfl (-1) 1 rfl rfl,
    (R.isZero_of_isStrictlyGE 0 (-1) (by decide)).eq_of_src (R.d _ _) 0,
    comp_zero,zero_add,show disk.d 0 1 = _ from read_d (𝟙 line)] at e
  have v : seed.v 1 0 rfl =
      (e₁ (𝟙 line)).hom ≫ reduce ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 two).inv := by
    simp [seed]
  rw [v] at e
  simp only [show (-1:ℤ)+1=0 by decide, Int.negOnePow_zero,one_smul,Category.assoc,
    Iso.inv_hom_id_assoc, Category.id_comp,Cochain.zero_v] at e
  have t := congrArg (fun z : disk.X 0 ⟶ R.X 0 =>
    (e₀ (𝟙 line)).inv ≫ z ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 two).hom) e
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id,
    zero_comp,comp_zero] at t
  exact reduce_ne t

def test : Cochain J R (-2) := seed.leftShift (-1) (-2) rfl

theorem test_live : δ (-2) (-1) test ≠ 0 := by
  rw [test,Cochain.δ_leftShift seed (-1) (-2) (-1) rfl 0 (zero_add _)]
  intro h
  have t := (MulAction.injective ((-1:ℤ).negOnePow)) (h.trans (smul_zero ((-1:ℤ).negOnePow)).symm)
  exact seed_live ((Cochain.leftShiftAddEquiv disk R 0 (-1) (-1) (zero_add _)).injective
    (t.trans (map_zero (Cochain.leftShiftAddEquiv disk R 0 (-1) (-1) (zero_add _))).symm))

theorem test_twice : test + test = 0 := by
  have h : seed + seed = 0 := by
    apply Cochain.ext
    intro i j e
    rw [Cochain.add_v,Cochain.zero_v]
    by_cases hi : i = 1
    · subst i
      obtain rfl : j = 0 := by omega
      simp [seed]
      rw [← Preadditive.comp_add,← Preadditive.add_comp,doubled]
      simp
    · simp [seed,hi]
  unfold test
  rw [← Cochain.leftShift_add,h,Cochain.leftShift_zero]

abbrev F := restrictHom J R 2
abbrev C := linearHomComplex ℤ K R

theorem now_closed : C.d (-2) (-1) (F.f (-2) test) = 0 := by
  change δ (-2) (-1) ((Cochain.ofHom (ι J 2)).comp test (zero_add (-2))) = 0
  apply Cochain.ext
  intro i j h
  by_cases e : i < 2
  · exact (off J 2 i e).eq_of_src _ _
  · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 two j (by omega)).eq_of_tgt _ _

def cycle : C.cycles (-2) := (realizeCycle C (-2) (-1) (show (-2:ℤ)+1 = -1 by decide) _ now_closed).choose
theorem cycle_read : C.iCycles (-2) cycle = F.f (-2) test :=
  (realizeCycle C (-2) (-1) (show (-2:ℤ)+1 = -1 by decide) _ now_closed).choose_spec

def torsion := C.homologyπ (-2) cycle

theorem absent (v : (linearHomComplex ℤ J R).homology (-2)) :
    homologyMap F (-2) v ≠ torsion := by
  haveI := window_iso J R 2 0 (-3) (by decide)
  haveI := window_iso J R 2 0 (-2) (by decide)
  exact missed F test test_live cycle cycle_read v

theorem twice : torsion + torsion = 0 := by
  unfold torsion
  rw [← map_add]
  suffices cycle + cycle = 0 by rw [this,map_zero]
  apply (ModuleCat.mono_iff_injective (C.iCycles (-2))).mp inferInstance
  rw [map_add,cycle_read,map_zero]
  let x : (linearHomComplex ℤ J R).X (-2) := test
  have h : x + x = 0 := test_twice
  change F.f (-2) x + F.f (-2) x = 0
  rw [← map_add,h,map_zero]

end GLCAmitsurSphere
