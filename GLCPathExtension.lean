import GLCMappingPathKan
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Extension into the based-path simplicial set

Maps into the connective fiber of the identity can be reconstructed
from their homotopy coordinates alone. This makes it possible to turn
a family of simplex functions into a simplicial map while preserving
every restriction on which the original family was already simplicial.
-/

open CategoryTheory CategoryTheory.Limits Opposite Simplicial HomologicalComplex
open AlgebraicTopology
set_option warningAsError true
noncomputable section
universe u

namespace GLCFoundations.PathExtension
open ConnectiveFiber AlexanderWhitney SimplicialModule

variable {k : Type u} [Field k] (B : CochainComplex (ModuleCat.{u} k) ℤ)

section Chains
variable {D E : ChainComplex (ModuleCat.{u} k) ℕ}
variable (g : ∀ i, D.X i ⟶ (fiber (𝟙 B)).X i)

private def coord (i j : ℕ) : D.X i ⟶ (tr.obj B).X j :=
  g i ≫ (null (𝟙 B)).hom i j

private def coordHomotopy :
    Homotopy (Homotopy.nullHomotopicMap (coord B g) ≫ tr.map (𝟙 B)) 0 where
  hom := coord B g
  zero i j h := by rw [coord, (null (𝟙 B)).zero i j h, comp_zero]
  comm i := by
    rw [tr.map_id, Category.comp_id, zero_f, add_zero]
    rfl

/-- Rebuild a chain map using the homotopy coordinates of graded data.
Its projection is the boundary of that homotopy. -/
def rebuild : D ⟶ fiber (𝟙 B) :=
  ConnectiveFiber.lift (𝟙 B) (Homotopy.nullHomotopicMap (coord B g)) (coordHomotopy B g)

/-- If the original graded data restrict to a chain map along u,
rebuilding preserves that restriction exactly. -/
theorem rebuild_restrict (u : E ⟶ D) (v : E ⟶ fiber (𝟙 B)) (h : ∀ i, u.f i ≫ g i = v.f i) :
    u ≫ rebuild B g = v := by
  apply ConnectiveFiber.ext (𝟙 B)
  · rw [Category.assoc, rebuild, lift_projection, Homotopy.comp_nullHomotopicMap]
    have e : (fun i j => u.f i ≫ coord B g i j) =
        ((null (𝟙 B)).compLeft v).hom := by
      funext i j
      rw [coord, ← Category.assoc, h]
      rfl
    rw [e]
    ext1 i
    have t := ((null (𝟙 B)).compLeft v).comm i
    conv_lhs at t => rw [tr.map_id, Category.comp_id]
    conv_rhs at t => arg 2; rw [comp_zero, zero_f]
    rw [add_zero] at t
    exact t.symm
  · intro i
    rw [comp_f, Category.assoc, rebuild, lift_path]
    change u.f i ≫ coord B g i (i + 1) = _
    rw [coord, ← Category.assoc, h, null_hom]

end Chains

/-- The based-path simplicial module and its underlying simplicial set. -/
abbrev paths := Abelian.DoldKan.Γ.obj (fiber (𝟙 B))
abbrev space := underlying (paths B)

section Linear
variable {X Y : SimplicialObject (ModuleCat.{u} k)}

private theorem include_natural (f : X ⟶ Y) (i : ℕ) :
    ((normalizedMooreComplex _).map f).f i ≫ includeN Y i =
      includeN X i ≫ f.app (op ⦋i⦌) := by
  change (NormalizedMooreComplex.map f).f i ≫ (NormalizedMooreComplex.objX Y i).arrow =
    (NormalizedMooreComplex.objX X i).arrow ≫ f.app _
  simp only [NormalizedMooreComplex.map_f, Subobject.factorThru_arrow]

private abbrev counit := (normalizationAdjunction k).counit.app (fiber (𝟙 B))

private def graded (g : ∀ n, X _⦋n⦌ ⟶ (paths B) _⦋n⦌) (n : ℕ) :
    (chains X).X n ⟶ (fiber (𝟙 B)).X n :=
  includeN X n ≫ g n ≫ project (paths B) n ≫ (counit B).f n

/-- Pass the reconstructed chain map through the Dold–Kan adjunction. -/
def realizeLinear (g : ∀ n, X _⦋n⦌ ⟶ (paths B) _⦋n⦌) : X ⟶ paths B :=
  (normalizationAdjunction k).homEquiv _ _ (rebuild B (graded B g))

theorem realizeLinear_restrict (g : ∀ n, X _⦋n⦌ ⟶ (paths B) _⦋n⦌)
    (u : Y ⟶ X) (v : Y ⟶ paths B) (h : ∀ n, u.app (op ⦋n⦌) ≫ g n = v.app (op ⦋n⦌)) :
    u ≫ realizeLinear B g = v := by
  rw [realizeLinear, ← (normalizationAdjunction k).homEquiv_naturality_left,
    ← Equiv.eq_symm_apply, Adjunction.homEquiv_symm_apply]
  apply rebuild_restrict
  intro i
  rw [graded, ← Category.assoc, include_natural, Category.assoc,
    ← Category.assoc (u.app _), h, ← Category.assoc (v.app _), project_naturality,
    ← Category.assoc, ← Category.assoc, includeN_project, Category.id_comp]
  rfl

open AlgebraicTopology.DoldKan in
/-- In degree one the Moore projection subtracts the constant edge
at the source vertex. -/
theorem edge_projection (X : SimplicialObject (ModuleCat.{u} k)) :
    project X 1 ≫ includeN X 1 = 𝟙 _ - X.δ 1 ≫ X.σ 0 := by
  have h : HigherFacesVanish (X := X) (n := 0) 0 (𝟙 _) := by
    intro j hj
    omega
  have e := h.comp_Hσ_eq (a := 0) rfl
  rw [Category.id_comp, Category.id_comp] at e
  rw [project_includeN, PInfty_f, P_succ, P_zero, Category.id_comp,
    HomologicalComplex.add_f_apply, HomologicalComplex.id_f, e, sub_eq_add_neg]
  rfl

/-- Read the normalized homotopy coordinate of a simplex in based paths. -/
def slot (n : ℕ) : (paths B) _⦋n⦌ ⟶ (tr.obj B).X (n+1) :=
  project (paths B) n ≫ (counit B).f n ≫ path (𝟙 B) n

private theorem realizeLinear_slot (g : ∀ n, X _⦋n⦌ ⟶ (paths B) _⦋n⦌) (n : ℕ) :
    (realizeLinear B g).app (op ⦋n⦌) ≫ slot B n =
      project X n ≫ includeN X n ≫ g n ≫ slot B n := by
  have e : (normalizedMooreComplex _).map (realizeLinear B g) ≫ counit B =
      rebuild B (graded B g) :=
    ((normalizationAdjunction k).homEquiv _ _).symm_apply_apply _
  rw [slot, ← Category.assoc, project_naturality, Category.assoc, ← Category.assoc
    (((normalizedMooreComplex _).map (realizeLinear B g)).f _), ← comp_f, e,
    rebuild, lift_path]
  change project X n ≫ coord B (graded B g) n (n+1) = _
  simp only [coord, graded, null_hom, Category.assoc]

end Linear

section Free
variable {S T : SSet.{u}}
private abbrev free (k : Type u) [Field k] (S : SSet.{u}) := S ⋙ ModuleCat.free k

private def linearize (v : T ⟶ space B) : free k T ⟶ paths B where
  app j := ModuleCat.freeDesc (v.app j)
  naturality := by
    intro i j a
    apply ModuleCat.free_hom_ext
    intro x
    change ModuleCat.freeDesc (M := (paths B).obj j) (v.app j)
        ((ModuleCat.free k).map (T.map a) (ModuleCat.freeMk x)) =
      (paths B).map a (ModuleCat.freeDesc (M := (paths B).obj i) (v.app i) (ModuleCat.freeMk x))
    rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
    exact congrFun (v.naturality a) x

private def generators (k : Type u) [Field k] (S : SSet.{u}) :
    S ⟶ underlying (free k S) where
  app _ x := ModuleCat.freeMk x
  naturality i j a := by
    funext x
    exact (ModuleCat.free_map_apply (R := k) (S.map a) x).symm

/-- Convert degreewise data on simplices into a simplicial map. -/
def realize (g : ∀ n, S _⦋n⦌ → (paths B) _⦋n⦌) : S ⟶ space B :=
  generators k S ≫ underlyingMap (realizeLinear B (X := free k S)
    (fun i => ModuleCat.freeDesc (g i)))

/-- A prescribed simplicial restriction is unchanged. No naturality of g
away from the restriction is needed. -/
theorem realize_restrict (g : ∀ n, S _⦋n⦌ → (paths B) _⦋n⦌)
    (u : T ⟶ S) (v : T ⟶ space B)
    (h : ∀ n x, g n (u.app (op ⦋n⦌) x) = v.app (op ⦋n⦌) x) :
    u ≫ realize B g = v := by
  let U : free k T ⟶ free k S := CategoryTheory.whiskerRight u (ModuleCat.free k)
  let G : ∀ i, (free k S) _⦋i⦌ ⟶ (paths B) _⦋i⦌ := fun i => ModuleCat.freeDesc (g i)
  have he : U ≫ realizeLinear B G = linearize B v := by
    apply realizeLinear_restrict
    intro i
    apply ModuleCat.free_hom_ext
    intro x
    change ModuleCat.freeDesc (M := (paths B) _⦋i⦌) (g i)
      ((ModuleCat.free k).map (u.app _) (ModuleCat.freeMk x)) =
      ModuleCat.freeDesc (M := (paths B) _⦋i⦌) (v.app _) (ModuleCat.freeMk x)
    rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
    exact h i x
  apply NatTrans.ext
  funext j x
  have hz := congrArg (fun f => (f.app j).hom (ModuleCat.freeMk x)) he
  change (realizeLinear B G).app j ((ModuleCat.free k).map (u.app j) (ModuleCat.freeMk x)) =
    ModuleCat.freeDesc (M := (paths B).obj j) (v.app j) (ModuleCat.freeMk x) at hz
  rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply] at hz
  exact hz

/-- If the data agree on an edge and the constant edge at its source,
the reconstructed edge has zero normalized homotopy coordinate. -/
theorem realize_slot_zero (g : ∀ n, S _⦋n⦌ → (paths B) _⦋n⦌)
    (x : S _⦋1⦌) (h : g 1 x = g 1 (S.σ 0 (S.δ 1 x))) :
    (slot B 1).hom ((realize B g).app (op ⦋1⦌) x) = 0 := by
  let D : SimplicialObject (ModuleCat.{u} k) := free k S
  let G : ∀ n, D _⦋n⦌ ⟶ (paths B) _⦋n⦌ := fun n => ModuleCat.freeDesc (g n)
  change ((realizeLinear B G).app (op ⦋1⦌) ≫ slot B 1).hom (ModuleCat.freeMk x) = 0
  rw [realizeLinear_slot, ← Category.assoc, edge_projection, Preadditive.sub_comp,
    Category.id_comp, Category.assoc, ModuleCat.hom_sub, LinearMap.sub_apply]
  have eq : (G 1).hom (ModuleCat.freeMk x) =
      (G 1).hom ((D.σ 0).hom ((D.δ 1).hom (ModuleCat.freeMk x))) := by
    change ModuleCat.freeDesc (M := (paths B) _⦋1⦌) (g 1) (ModuleCat.freeMk x) =
      ModuleCat.freeDesc (M := (paths B) _⦋1⦌) (g 1)
        ((ModuleCat.free k).map (S.σ 0) ((ModuleCat.free k).map (S.δ 1) (ModuleCat.freeMk x)))
    rw [ModuleCat.free_map_apply, ModuleCat.free_map_apply, ModuleCat.freeDesc_apply,
      ModuleCat.freeDesc_apply, h]
  exact sub_eq_zero.mpr (congrArg (slot B 1).hom eq)

end Free

/-- The based-path simplicial set extends across *every* monomorphism.
Extend degree by degree, then restore simplicial compatibility. -/
theorem injective : CategoryTheory.Injective (space B) where
  factors {S T} v u hu := by
    let g (n : ℕ) : T _⦋n⦌ → (paths B) _⦋n⦌ :=
      Function.extend (u.app (op ⦋n⦌)) (v.app (op ⦋n⦌)) (fun _ => 0)
    refine ⟨realize B g, realize_restrict B g u v ?_⟩
    intro n x
    have hi := (mono_iff_injective (u.app (op ⦋n⦌))).mp
      ((NatTrans.mono_iff_mono_app u).mp hu _)
    exact hi.extend_apply _ _ x

open SSet.modelCategoryQuillen in
/-- Right lifting against all the simplicial cofibrations on this pin. -/
theorem terminal_rlp :
    (HomotopicalAlgebra.cofibrations SSet.{u}).rlp (terminal.from (space B)) := by
  rw [cofibrations_eq]
  intro S T u hu
  haveI : Mono u := hu
  constructor
  intro a b sq
  obtain ⟨l, hl⟩ := (injective B).factors a u
  exact CommSq.HasLift.mk' ⟨l, hl, terminalIsTerminal.hom_ext _ _⟩

end GLCFoundations.PathExtension
