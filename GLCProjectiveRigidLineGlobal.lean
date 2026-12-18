import GLCProjectiveRigidLinePoint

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

/-! Evaluation at the origin detects global functions, including nilpotents. -/

theorem no_modes (a b : k[X]) (h : a.toLaurent = LaurentPolynomial.invert b.toLaurent)
    (ha : eval 0 a = 0) : a = 0 ∧ b = 0 := by
  have m : (a,b) ∈ matching k 0 := (mem_matching _ _).mpr (by simpa using h)
  have e : a = 0 := by
    by_contra hn
    have j := matching_bound m hn
    have d : a.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero d,eval_C] at ha
    exact hn ((eq_C_of_natDegree_eq_zero d).trans (by rw [ha,map_zero]))
  have t := matching_ext (s := ⟨(a,b),m⟩) (t := 0) e
  exact ⟨e,congrArg (fun z : matching k 0 => z.val.2) t⟩

section
variable {R D E : Type u} [CommRing R] [CommRing D] [CommRing E] {Y : Scheme.{u}}
local notation:max "B" R:max => Spec (CommRingCat.of R)
local notation:max "f" r:max => Spec.map (CommRingCat.ofHom r)

theorem read_comp (j : B R ⟶ Y) (r : R →+* D) (a : Γ(Y,⊤)) (x : R)
    (h : j.appTop a = StructureSheaf.toOpen R ⊤ x) :
    (f r ≫ j).appTop a = StructureSheaf.toOpen D ⊤ (r x) := by
  rw [Scheme.comp_appTop]
  exact (congrArg (f r).appTop h).trans (pull_const r ⊤ x)

theorem detect_sections (j : Side.{u} → (B R ⟶ Y)) (r : Side.{u} → (R →+* D)) (s : R →+* E)
    (cover : ∀ a b : Γ(Y,⊤), (∀ i, (j i).appTop a = (j i).appTop b) → a = b)
    (w : f (r Side.zero) ≫ j Side.zero = f (r Side.infinity) ≫ j Side.infinity)
    (test : ∀ a b : R, r Side.zero a = r Side.infinity b → s a = 0 → a = 0 ∧ b = 0) :
    Function.Injective (f s ≫ j Side.zero).appTop := by
  apply (injective_iff_map_eq_zero (f s ≫ j Side.zero).appTop.hom).2
  intro a ha
  obtain ⟨x,hx⟩ := (AFrame.poly_bij R).2 ((j Side.zero).appTop a)
  obtain ⟨y,hy⟩ := (AFrame.poly_bij R).2 ((j Side.infinity).appTop a)
  have h := read_comp _ (r Side.zero) a x hx.symm
  rw [w,read_comp _ _ a y hy.symm] at h
  have e := (read_comp _ s a x hx.symm).symm.trans ha
  have g : s x = 0 := (AFrame.poly_bij E).1 (e.trans (map_zero _).symm)
  obtain ⟨ex,ey⟩ := test x y ((AFrame.poly_bij D).1 h.symm) g
  apply cover
  intro i
  rw [map_zero]
  cases i
  · rw [← hx,ex,map_zero]
  · rw [← hy,ey,map_zero]
end

local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "Z" => space k
local notation:max "B" R:max => Spec (CommRingCat.of R)

variable (k)

theorem point_inj : Function.Injective (point k).appTop :=
  detect_sections (chartMap k) (fun i => (Forms.chartRing k i).toRingHom) (evalRingHom (0 : k))
    (fun a b h => Scheme.OpenCover.ext_elem a b (cover k) h)
    (Cartier.Global.laurentSquare k).w (no_modes)

theorem origin_inj : Function.Injective (origin k).appTop := by
  refine detect_sections (chart k) (Effective.res k) (dual (evalRingHom (0 : k)))
    (fun a b h => Scheme.OpenCover.ext_elem a b (Effective.glue k).openCover h)
    (Effective.square k).w ?_
  intro a b h e
  obtain ⟨ha,hb⟩ := no_modes a.fst b.fst (congrArg TrivSqZeroExt.fst h)
    (congrArg TrivSqZeroExt.fst e)
  obtain ⟨ga,gb⟩ := no_modes a.snd b.snd (congrArg TrivSqZeroExt.snd h)
    (congrArg TrivSqZeroExt.snd e)
  exact ⟨TrivSqZeroExt.ext ha ga,TrivSqZeroExt.ext hb gb⟩

end
end GLC1.ProjectiveLine.RigidLine
