import GLCBoundedDerived
import GLCMappingKan
import GLCAlexanderWhitneyTensor
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-! Test against free simplicial modules. Normalization of a free test
is termwise projective over any commutative ring, by the Moore retract. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite HomologicalComplex
open CategoryTheory.Abelian.DoldKan (N)
open GLCFoundations.AlexanderWhitney
open GLCFoundations.SimplicialModule (underlying)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
namespace GLCDKFree
variable {R : Type u} [CommRing R]

abbrev SM (R : Type u) [CommRing R] := SimplicialObject (ModuleCat.{u} R)
abbrev F (R : Type u) [CommRing R] (S : SSet.{u}) : SM R := S ⋙ ModuleCat.free R
abbrev liftF (R : Type u) [CommRing R] {S T : SSet.{u}} (a : S ⟶ T) : F R S ⟶ F R T :=
  whiskerRight a (ModuleCat.free R)
local notation "E" => ComplexShape.embeddingDownNat

variable {X Y Z : SM R} {S T : SSet.{u}}

abbrev D (X : SM R) : CochainComplex (ModuleCat.{u} R) ℤ := (N.obj X).extend E
abbrev push (f : X ⟶ Y) := extendMap (N.map f) E
abbrev forgetMap (f : X ⟶ Y) : underlying X ⟶ underlying Y :=
  whiskerRight f (forget (ModuleCat R))

theorem push_comp (f : X ⟶ Y) (g : Y ⟶ Z) : push (f ≫ g) = push f ≫ push g := by
  rw [push, N.map_comp, extendMap_comp]

theorem upper (X : SM R) : (D X).IsStrictlyLE 0 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact (N.obj X).isZero_extend_X E i (fun n => by change -(n:ℤ) ≠ i; omega)

theorem projTerm (R : Type u) [CommRing R] (S : SSet.{u}) (n : ℕ) :
    Projective ((N.obj (F R S)).X n) := by
  letI : Projective ((F R S) _⦋n⦌) :=
    show Projective (ModuleCat.of R (S _⦋n⦌ →₀ R)) from IsProjective.iff_projective.mp inferInstance
  constructor
  intro U V f p _
  obtain ⟨g,h⟩ := Projective.factors (project (F R S) n ≫ f) p
  exact ⟨includeN (F R S) n ≫ g, by
    rw [Category.assoc,h,← Category.assoc,includeN_project]; exact Category.id_comp _⟩

theorem proj (R : Type u) [CommRing R] (S : SSet.{u}) (i : ℤ) :
    Projective ((D (F R S)).X i) := by
  by_cases h : ∃ n, (E).f n = i
  · obtain ⟨n,hn⟩ := h
    exact Projective.of_iso ((N.obj (F R S)).extendXIso E hn).symm (projTerm R S n)
  · exact ((N.obj (F R S)).isZero_extend_X E i (not_exists.mp h)).projective

abbrev slot (X : SM R) (n : ℕ) : (D X).X ((E).f n) ≅ (N.obj X).X n :=
  (N.obj X).extendXIso E rfl

def drop (f : D X ⟶ D Y) : N.obj X ⟶ N.obj Y where
  f n := (slot X n).inv ≫ f.f ((E).f n) ≫ (slot Y n).hom
  comm' := by
    intro i j _
    have h := f.comm ((E).f i) ((E).f j)
    rw [extend_d_eq _ E (i := i) (j := j) rfl rfl,
        extend_d_eq _ E (i := i) (j := j) rfl rfl] at h
    have e := congrArg (fun g => (slot X i).inv ≫ g ≫ (slot Y j).hom) h
    simpa only [slot, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      using e

theorem drop_push (f : X ⟶ Y) : drop (push f) = N.map f := by
  apply HomologicalComplex.hom_ext
  intro i
  change (slot X i).inv ≫ (extendMap (N.map f) E).f ((E).f i) ≫ (slot Y i).hom = _
  rw [extendMap_f _ E (i := i) rfl]
  simp only [slot,Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]

local instance eqv : (N (A := ModuleCat.{u} R)).IsEquivalence :=
  inferInstanceAs (Abelian.DoldKan.equivalence (A := ModuleCat.{u} R)).functor.IsEquivalence

theorem faithful {f g : X ⟶ Y} (h : push f = push g) : f = g := by
  apply N.map_injective
  rw [← drop_push f,← drop_push g,h]

theorem full (f : D X ⟶ D Y) : ∃ g : X ⟶ Y, push g = f := by
  refine ⟨N.preimage (drop f), ?_⟩
  rw [push,N.map_preimage]
  apply HomologicalComplex.hom_ext
  intro i
  by_cases h : ∃ n, (E).f n = i
  · obtain ⟨n,rfl⟩ := h
    rw [extendMap_f _ E (i := n) rfl]
    simp only [drop,slot,Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id]
  · exact ((N.obj X).isZero_extend_X E i (not_exists.mp h)).eq_of_src _ _

def linear (a : S ⟶ underlying X) : F R S ⟶ X where
  app t := ModuleCat.freeDesc (a.app t)
  naturality := by
    intro i j b
    apply ModuleCat.free_hom_ext
    intro x
    change ModuleCat.freeDesc (M := X.obj j) (a.app j)
        ((ModuleCat.free R).map (S.map b) (ModuleCat.freeMk x)) =
      X.map b (ModuleCat.freeDesc (M := X.obj i) (a.app i) (ModuleCat.freeMk x))
    rw [ModuleCat.free_map_apply,ModuleCat.freeDesc_apply,ModuleCat.freeDesc_apply]
    exact congrFun (a.naturality b) x

def decode (a : F R S ⟶ X) : S ⟶ underlying X where
  app t x := a.app t (ModuleCat.freeMk x)
  naturality := by
    intro i j b
    funext x
    have h := congrArg (fun g => g (ModuleCat.freeMk x)) (a.naturality b)
    change a.app j ((ModuleCat.free R).map (S.map b) (ModuleCat.freeMk x)) =
      X.map b (a.app i (ModuleCat.freeMk x)) at h
    rw [ModuleCat.free_map_apply] at h
    exact h

theorem decode_linear (a : S ⟶ underlying X) : decode (linear a) = a := by
  apply NatTrans.ext
  funext t x
  exact ModuleCat.freeDesc_apply (M := X.obj t) (a.app t) x

theorem linear_decode (a : F R S ⟶ X) : linear (decode a) = a := by
  apply NatTrans.ext
  funext t
  apply ModuleCat.free_hom_ext
  intro x
  exact ModuleCat.freeDesc_apply (M := X.obj t) ((decode a).app t) x

theorem linear_left (a : T ⟶ S) (b : S ⟶ underlying X) :
    linear (a ≫ b) = liftF R a ≫ linear b := by
  apply NatTrans.ext
  funext t
  apply ModuleCat.free_hom_ext
  intro x
  change ModuleCat.freeDesc (M := X.obj t) (b.app t ∘ a.app t) (ModuleCat.freeMk x) =
    ModuleCat.freeDesc (M := X.obj t) (b.app t)
      ((ModuleCat.free R).map (a.app t) (ModuleCat.freeMk x))
  rw [ModuleCat.free_map_apply,ModuleCat.freeDesc_apply,ModuleCat.freeDesc_apply]
  rfl

theorem linear_right (a : S ⟶ underlying X) (f : X ⟶ Y) :
    linear (a ≫ forgetMap f) = linear a ≫ f := by
  apply NatTrans.ext
  funext t
  apply ModuleCat.free_hom_ext
  intro x
  change ModuleCat.freeDesc (M := Y.obj t) (fun z => f.app t (a.app t z)) (ModuleCat.freeMk x) =
    f.app t (ModuleCat.freeDesc (M := X.obj t) (a.app t) (ModuleCat.freeMk x))
  rw [ModuleCat.freeDesc_apply,ModuleCat.freeDesc_apply]

end GLCDKFree
