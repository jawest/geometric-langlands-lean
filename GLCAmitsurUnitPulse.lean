import GLCAmitsurUnitTile

/-! Realizing a prescribed family of edge boundaries with relative zero
conditions. Use the free simplicial module and take the differential
of a degree-one operator supported in chain degree one. -/
open CategoryTheory MonoidalCategory Simplicial Opposite
open GLCFoundations.SimplicialModule (underlying)
open GLCDKFree (SM value endAt forgetMap)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 200000
namespace GLCAmitsurUnit

open HomologicalComplex AlgebraicTopology GLCFoundations.AlexanderWhitney
open GLCDKFree CategoryTheory.Limits
open CategoryTheory.Abelian.DoldKan (N)

variable {k : Type u} [Field k] {X Y : SM k} {S T : SSet.{u}}
local instance additive : Preadditive (SimplicialObject (ModuleCat.{u} k)) :=
  inferInstanceAs (Preadditive (SimplexCategoryᵒᵖ ⥤ ModuleCat.{u} k))
local instance eqv : (N (A := ModuleCat.{u} k)).IsEquivalence :=
  inferInstanceAs (Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).functor.IsEquivalence

open AlgebraicTopology.DoldKan in
theorem edge_projection (X : SM k) :
    project X 1 ≫ includeN X 1 = 𝟙 _ - X.δ 1 ≫ X.σ 0 := by
  have h : HigherFacesVanish (X := X) (n := 0) 0 (𝟙 _) := by
    intro j hj
    omega
  have e := h.comp_Hσ_eq (a := 0) rfl
  rw [Category.id_comp,Category.id_comp] at e
  rw [project_includeN,PInfty_f,P_succ,P_zero,Category.id_comp,
    HomologicalComplex.add_f_apply,HomologicalComplex.id_f,e,sub_eq_add_neg]
  rfl

variable (a : S _⦋1⦌ → (N.obj Y).X 2)

def kick (i j : ℕ) : (N.obj (F k S)).X i ⟶ (N.obj Y).X j :=
  if h : i = 1 ∧ j = 2 then ((N.obj (F k S)).XIsoOfEq h.1).hom ≫
    includeN (F k S) 1 ≫ ModuleCat.freeDesc a ≫ ((N.obj Y).XIsoOfEq h.2).inv else 0

def pulseMap : F k S ⟶ Y :=
  N.preimage (Homotopy.nullHomotopicMap (C := N.obj (F k S)) (D := N.obj Y) (kick a))

def pulse : S ⟶ underlying Y := decode (pulseMap a)

theorem zero_on (u : T ⟶ S) (z : ∀ x, a (u.app (op ⦋1⦌) x) = 0)
    (t) (x : T.obj t) : (pulse a).app t (u.app t x) = (0 : Y.obj t) := by
  have h₀ : (liftF k u).app (op ⦋1⦌) ≫ ModuleCat.freeDesc a = 0 := by
    apply ModuleCat.free_hom_ext
    intro y
    change ModuleCat.freeDesc (M := (N.obj Y).X 2) a
      ((ModuleCat.free k).map (u.app (op ⦋1⦌)) (ModuleCat.freeMk y)) = 0
    rw [ModuleCat.free_map_apply,ModuleCat.freeDesc_apply,z]
  have h₁ : (N.map (liftF k u)).f 1 ≫ includeN (F k S) 1 =
      includeN (F k T) 1 ≫ (liftF k u).app (op ⦋1⦌) := by
    change (AlgebraicTopology.NormalizedMooreComplex.map _).f 1 ≫
      (AlgebraicTopology.NormalizedMooreComplex.objX _ 1).arrow = _
    simp only [AlgebraicTopology.NormalizedMooreComplex.map_f,Subobject.factorThru_arrow]
    rfl
  have h : liftF k u ≫ pulseMap a = 0 := by
    apply N.map_injective
    rw [N.map_comp,pulseMap,N.map_preimage,N.map_zero,Homotopy.comp_nullHomotopicMap]
    have e : (fun i j => (N.map (liftF k u)).f i ≫ kick a i j) =
        (fun i j => (0 : (N.obj (F k T)).X i ⟶ (N.obj Y).X j)) := by
      funext i j
      unfold kick
      split
      · rename_i h
        obtain ⟨rfl,rfl⟩ := h
        simp only [XIsoOfEq_rfl,Iso.refl_hom,Iso.refl_inv,Category.id_comp,Category.comp_id]
        rw [← Category.assoc,h₁,Category.assoc,h₀,comp_zero]
      · rw [comp_zero]
    rw [e]
    apply HomologicalComplex.hom_ext
    intro i
    change dNext i _ + prevD i _ = _
    simp [dNext,prevD]
  have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app h t))
    (ModuleCat.freeMk x)
  change (pulseMap a).app t ((ModuleCat.free k).map (u.app t) (ModuleCat.freeMk x)) = 0 at e
  rw [ModuleCat.free_map_apply] at e
  exact e

theorem pulse_read (z : ∀ x, a (S.σ 0 x) = 0) (s : S _⦋1⦌) :
    (project Y 1).hom ((pulse a).app (op ⦋1⦌) s) =
      ((N.obj Y).d 2 1).hom (a s) := by
  have h₀ : (F k S).σ 0 ≫ ModuleCat.freeDesc a = 0 := by
    apply ModuleCat.free_hom_ext
    intro y
    change ModuleCat.freeDesc (M := (N.obj Y).X 2) a
      ((ModuleCat.free k).map (S.σ 0) (ModuleCat.freeMk y)) = 0
    rw [ModuleCat.free_map_apply,ModuleCat.freeDesc_apply,z]
  have h : (pulseMap a).app (op ⦋1⦌) ≫ project Y 1 = ModuleCat.freeDesc a ≫ (N.obj Y).d 2 1 := by
    rw [project_naturality]
    change _ ≫ (N.map (pulseMap a)).f 1 = _
    rw [pulseMap,N.map_preimage, Homotopy.nullHomotopicMap_f
      (show (ComplexShape.down ℕ).Rel 2 1 from rfl) (show (ComplexShape.down ℕ).Rel 1 0 from rfl)]
    have w : kick a 1 2 = includeN _ _ ≫ ModuleCat.freeDesc a := by
      simp [kick]
    rw [show kick a 0 1 = 0 by simp [kick],comp_zero,zero_add,w,Category.assoc,
      ← Category.assoc,edge_projection,Preadditive.sub_comp,Category.id_comp,Category.assoc,
      ← Category.assoc ((F k S).σ 0), h₀,zero_comp,comp_zero,sub_zero]
  have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (ModuleCat.freeMk s)
  change _ = (N.obj Y).d 2 1 (ModuleCat.freeDesc (M := (N.obj Y).X 2) a (ModuleCat.freeMk s)) at e
  rw [ModuleCat.freeDesc_apply] at e
  exact e

end GLCAmitsurUnit
