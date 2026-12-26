import GLCJetSkySections
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.Skyscraper
namespace GLCJet.Sky
open DualNumber GLCJet.Incidence GLCJet.Upper
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
variable (k : Type u) [Field k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "sp" A:max => Spec (CommRingCat.of A)
local notation "Q" => patchRing k
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
variable [CharZero k]
local notation "F" => ambient k
variable {Y : Scheme.{u}} (f : ambient k ⟶ Y)
open scoped Classical

/-- These are the actual nilradical ideals of the scheme on every affine. -/
theorem affine (U : (ambient k).affineOpens) :
    (ambient k).nilradical.ideal U = _root_.nilradical Γ(F,U.1) := rfl

def restrictNil {U V : Y.Opens} (i : V ⟶ U) :
    atoms k (f ⁻¹ᵁ U) →+ atoms k (f ⁻¹ᵁ V) where
  toFun x := ⟨(ambient k).presheaf.map ((TopologicalSpace.Opens.map f.base).map i).op x.val,
    mem_nilradical.mpr ((mem_nilradical.mp x.property).map _)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

def raw : TopCat.Presheaf Ab.{u} Y where
  obj U := AddCommGrp.of (atoms k (f ⁻¹ᵁ U.unop))
  map i := AddCommGrp.ofHom (restrictNil k f i.unop)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change (ambient k).presheaf.map (𝟙 _) x.val = x.val
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp {U V W} i j := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    let m := TopologicalSpace.Opens.map f.base
    change (ambient k).presheaf.map ((m.map i.unop).op ≫ (m.map j.unop).op) x.val = _
    rw [Functor.map_comp]; rfl

def sky := skyscraperPresheaf (X := (Y : TopCat)) (f.base (vertex k)) (AddCommGrp.of k)

def chartIso (U : Y.Opens) (h : f.base (vertex k) ∈ U) :
    (raw k f).obj (op U) ≅ AddCommGrp.of k :=
  AddEquiv.toAddCommGrpIso (identify k (f ⁻¹ᵁ U) h)

def onOpen (U : Y.Opens) : (raw k f).obj (op U) ≅ (sky k f).obj (op U) :=
  if h : f.base (vertex k) ∈ U then
    (chartIso k f U h) ≪≫ eqToIso
      (by rw [sky,skyscraperPresheaf_obj,unop_op,if_pos h])
  else
    letI := missing k (f ⁻¹ᵁ U) h
    (AddCommGrp.isZero_of_subsingleton (AddCommGrp.of (atoms k (f ⁻¹ᵁ U)))).isTerminal.uniqueUpToIso
      terminalIsTerminal ≪≫ eqToIso (by rw [sky,skyscraperPresheaf_obj,unop_op,if_neg h])

theorem read_res {U V : Y.Opens} (i : V ⟶ U) (h : f.base (vertex k) ∈ V)
    (x : atoms k (f ⁻¹ᵁ U)) :
    value k (f ⁻¹ᵁ V) h (restrictNil k f i x) = value k (f ⁻¹ᵁ U) (i.le h) x := by
  change TrivSqZeroExt.snd (probe k ((ambient k).presheaf.germ _ (vertex k) _
    ((ambient k).presheaf.map ((TopologicalSpace.Opens.map f.base).map i).op x.val))) = _
  rw [← CommRingCat.comp_apply,TopCat.Presheaf.germ_res]; rfl

def comparison : raw k f ≅ sky k f :=
  NatIso.ofComponents (fun U => onOpen k f U.unop) (by
    intro U V i
    by_cases h : f.base (vertex k) ∈ V.unop
    · have e : (raw k f).map i ≫ (chartIso k f V.unop h).hom =
          (chartIso k f U.unop (i.unop.le h)).hom := by
        apply ConcreteCategory.hom_ext
        exact read_res k f i.unop h
      have hu : f.base (vertex k) ∈ U.unop := i.unop.le h
      simp only [onOpen,dif_pos h,dif_pos hu,Iso.trans_hom,eqToIso.hom,
        sky,skyscraperPresheaf_map,Category.assoc,eqToHom_trans]
      rw [← Category.assoc,e]
    · have t : IsTerminal ((sky k f).obj V) := by
        rw [sky,skyscraperPresheaf_obj,if_neg h]
        exact terminalIsTerminal
      exact t.hom_ext _ _)

def sheaf : TopCat.Sheaf Ab.{u} Y :=
  ⟨raw k f,TopCat.Presheaf.isSheaf_of_iso (comparison k f).symm
    (skyscraperPresheaf_isSheaf _ _)⟩

end
end GLCJet.Sky
