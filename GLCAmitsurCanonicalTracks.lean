import GLCAmitsurStrictLocalization
import GLCAmitsurCanonicalCosimplicialMap
import Mathlib.Algebra.Homology.Homotopy

/-! Homotopies on the canonical strict Amitsur diagrams, before localization.
The compatibility here is equality of graded maps, including the homotopies themselves. -/

open CategoryTheory TensorProduct
open scoped TensorProduct
namespace GLCAmitsurCanonicalTracks
open GLCAmitsurCofaceAlgebra GLCAmitsurSignedFaces
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

private def gen (M : ModuleCat.{u} A) (p : ℕ) :
    M →ₗ[A] power A B (p+1) ⊗[A] M :=
  TensorProduct.mk A _ _ 1

private theorem read_gen (M : ModuleCat.{u} A) (x : M) :
    coefficientTensor A B M 1 (gen (B := B) M 0 x) =
      GLCAmitsurModule.unit A B M x := by
  change (1 : B) ⊗ₜ[A] ((1 : A) • x) = (1 : B) ⊗ₜ[A] x
  rw [one_smul]

variable [Module.FaithfullyFlat A B]

private theorem gen_injective (M : ModuleCat.{u} A) :
    Function.Injective (gen (B := B) M 0) := by
  intro x y h
  apply GLCAmitsurModule.unit_injective A B M
  rw [← read_gen, ← read_gen, h]

private theorem in_range (M : ModuleCat.{u} A) (x : power A B 1 ⊗[A] M)
    (hx : ((face A B 1 0).toLinearMap.rTensor M) x =
      ((face A B 1 1).toLinearMap.rTensor M) x) :
    x ∈ LinearMap.range (gen (B := B) M 0) := by
  have e : GLCAmitsurModule.faceZero A B M (coefficientTensor A B M 1 x) =
      GLCAmitsurModule.faceOne A B M (coefficientTensor A B M 1 x) := by
    change ((moduleInsert A B M 1 0).comp (coefficientTensor A B M 1).toLinearMap) x =
      ((moduleInsert A B M 1 1).comp (coefficientTensor A B M 1).toLinearMap) x
    rw [← coefficientTensor_insert, ← coefficientTensor_insert]
    exact congrArg (coefficientTensor A B M 2) hx
  obtain ⟨y, hy, _⟩ := (GLCAmitsurModule.equalizer A B M _).mp e
  refine ⟨y, (coefficientTensor A B M 1).injective ?_⟩
  rw [read_gen, hy]

open GLCAmitsurCanonicalDiagram GLCAmitsurCohomologyRows GLCAmitsurCanonicalFunctor
open GLCAmitsurTotalNaturality GLCAmitsurStrictLocalization

variable {X Y : Complex A} {i j : ℕ}
local notation "F" => (fun p => tensorFunctor (scalarObj (A := A) (B := B) p))

/-- A homogeneous component with the two strict naturality conditions, without
imposing a chain map equation or restricting its bidegree. -/
@[ext] structure Component (B : Type u) [CommRing B] [Algebra A B]
    (X Y : Complex A) (i j : ℕ) where
  val (p : ℕ) : (obj (B := B) X p).X i ⟶ (obj (B := B) Y p).X j
  face_comm (p : ℕ) (k : Fin (p+2)) :
    (coface X p k).f i ≫ val (p+1) = val p ≫ (coface Y p k).f j
  action_comm (p : ℕ) (a : power A B (p+1)) :
    (action X p a).f i ≫ val p = val p ≫ (action Y p a).f j

def extend (g : X.X i ⟶ Y.X j) : Component B X Y i j where
  val p := (F p).map g
  face_comm _ _ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b x
    rfl
  action_comm _ _ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b x
    rfl

private theorem vertex_injective {M N : ModuleCat.{u} A} :
    Function.Injective (fun f : M ⟶ N => (F 0).map f) := by
  intro f g h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply gen_injective (B := B) N
  exact congrArg (fun z => z (gen (B := B) M 0 x)) h

variable (c : Component B X Y i j)

omit [Module.FaithfullyFlat A B] in
private theorem step (p : ℕ) (k : Fin (p+2)) (x : X.X i) :
    ((face A B (p+1) k).toLinearMap.rTensor (Y.X j)) (c.val p (gen (X.X i) p x)) =
      c.val (p+1) (gen (X.X i) (p+1) x) := by
  have h := congrArg (fun z => z (gen (B := B) (X.X i) p x)) (c.face_comm p k).symm
  refine h.trans ?_
  change c.val (p+1) ((face A B (p+1) k 1) ⊗ₜ[A] x) = _
  rw [map_one]
  rfl

private def readBase : X.X i ⟶ Y.X j :=
  ModuleCat.ofHom (((LinearEquiv.ofInjective _ (gen_injective (B := B) (Y.X j))).symm.toLinearMap).comp
    (((c.val 0).hom.comp (gen (B := B) (X.X i) 0)).codRestrict
      (LinearMap.range (gen (B := B) (Y.X j) 0))
      (fun x => in_range _ _ ((step c 0 0 x).trans (step c 0 1 x).symm))))

private theorem value (p : ℕ) (x : X.X i) :
    c.val p (gen (X.X i) p x) = gen (B := B) (Y.X j) p (readBase c x) := by
  induction p with
  | zero =>
    symm
    unfold readBase
    exact LinearEquiv.ofInjective_symm_apply _ (h := gen_injective (B := B) (Y.X j)) _
  | succ p ih =>
    rw [← step c p 0, ih]
    change (face A B (p+1) 0 1) ⊗ₜ[A] (readBase c x) = _
    rw [map_one]
    rfl

private theorem recover : extend (readBase c) = c := by
  apply Component.ext
  funext p
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a x
  have h := congrArg (fun z => z (gen (B := B) (X.X i) p x)) (c.action_comm p a)
  change c.val p ((a * 1) ⊗ₜ[A] x) =
    (action Y p a).f j (c.val p (gen (X.X i) p x)) at h
  rw [value c] at h
  change c.val p ((a * 1) ⊗ₜ[A] x) = (a * 1) ⊗ₜ[A] readBase c x at h
  rw [mul_one] at h
  exact h.symm

/-- Faithfully flat recovery in arbitrary bidegree on canonical diagrams. -/
def componentEquiv : (X.X i ⟶ Y.X j) ≃ Component B X Y i j where
  toFun := extend
  invFun := readBase
  left_inv g := vertex_injective (B := B) (congrArg (fun w => w.val 0)
    (recover (extend (B := B) (X := X) (Y := Y) (i := i) (j := j) g)))
  right_inv := recover

theorem read_component (p : ℕ) :
    (F p).map (componentEquiv.symm c) = c.val p :=
  congrArg (fun w => w.val p) (recover c)

/-- A homotopy on strict maps commutes componentwise with both the cofaces
and the full scalar actions. These are equalities, not higher chosen fillers. -/
@[ext] structure Track {D E : Diagram A B} (f g : Map D E) where
  stage (p : ℕ) : Homotopy (f.comp p) (g.comp p)
  face_comm (p : ℕ) (k : Fin (p+2)) (i j : ℕ) :
    (D.face p k).f i ≫ (stage (p+1)).hom i j = (stage p).hom i j ≫ (E.face p k).f j
  action_comm (p : ℕ) (a : power A B (p+1)) (i j : ℕ) :
    (D.action p a).f i ≫ (stage p).hom i j = (stage p).hom i j ≫ (E.action p a).f j

variable {f g : X ⟶ Y}
local notation "C" => strictCanonical A B

/-- Lift a specified homotopy, preserving both endpoint maps. -/
def lift (h : Homotopy f g) : Track ((C).map f) ((C).map g) where
  stage p := (F p).mapHomotopy h
  face_comm p k i j := (extend (B := B) (X := X) (Y := Y) (i := i) (j := j)
    (h.hom i j)).face_comm p k
  action_comm p a i j := (extend (B := B) (X := X) (Y := Y) (i := i) (j := j)
    (h.hom i j)).action_comm p a

variable (t : Track (canonicalMap (B := B) f) (canonicalMap (B := B) g))

private def coord (i j : ℕ) : Component B X Y i j where
  val p := (t.stage p).hom i j
  face_comm p k := t.face_comm p k i j
  action_comm p a := t.action_comm p a i j

private def base (i j : ℕ) : X.X i ⟶ Y.X j := componentEquiv.symm (coord t i j)

private theorem base_map (i j p : ℕ) :
    (F p).map (base t i j) = (t.stage p).hom i j := read_component (coord t i j) p

/-- Descent of the homotopy equations uses faithfulness at the vertex. -/
def descend : Homotopy f g where
  hom := base t
  zero i j hij := by
    apply vertex_injective (B := B)
    simp only [base_map, (t.stage 0).zero i j hij, Functor.map_zero]
  comm i := by
    apply vertex_injective (B := B)
    dsimp [dNext, prevD]
    simp only [Functor.map_add, Functor.map_comp, base_map]
    exact (t.stage 0).comm i

/-- The actual strict canonical functor induces a bijection on specified
chain homotopies between any fixed pair of maps. -/
def trackEquiv : Homotopy f g ≃ Track ((C).map f) ((C).map g) where
  toFun := lift
  invFun := descend (B := B) (f := f) (g := g)
  left_inv h := by
    apply Homotopy.ext
    funext i j
    apply vertex_injective (B := B)
    exact base_map (lift (B := B) h) i j 0
  right_inv s := by
    apply Track.ext
    funext p
    apply Homotopy.ext
    funext i j
    exact base_map s i j p

theorem trackEquiv_hom (h : Homotopy f g) (p i j : ℕ) :
    ((trackEquiv (B := B) h).stage p).hom i j = (F p).map (h.hom i j) := rfl

/-- Vertical pasting is preserved at every stage. -/
theorem trackEquiv_trans {l : X ⟶ Y} (h : Homotopy f g) (k : Homotopy g l) (p : ℕ) :
    ((trackEquiv (B := B) (h.trans k)).stage p) =
      ((trackEquiv (B := B) h).stage p).trans ((trackEquiv (B := B) k).stage p) := by
  apply Homotopy.ext
  funext i j
  simp only [trackEquiv_hom, Homotopy.trans_hom, Functor.map_add]

open GLCAmitsurCanonicalCosimplicial (cosimplicialFunctor)

/-- A strict homogeneous component automatically respects even the codegeneracies. -/
theorem all_operators {Δ Θ : SimplexCategory} (a : Δ ⟶ Θ) :
    (((cosimplicialFunctor (B := B)).obj X).map a).f i ≫ c.val Θ.len =
      c.val Δ.len ≫ (((cosimplicialFunctor (B := B)).obj Y).map a).f j := by
  rw [← read_component c, ← read_component c]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b x
  rfl

/-- Full simplex naturality of an arbitrary strict track, with no codegeneracy
condition in its input. -/
theorem track_naturality {Δ Θ : SimplexCategory} (a : Δ ⟶ Θ) (i j : ℕ) :
    (((cosimplicialFunctor (B := B)).obj X).map a).f i ≫ (t.stage Θ.len).hom i j =
      (t.stage Δ.len).hom i j ≫ (((cosimplicialFunctor (B := B)).obj Y).map a).f j :=
  all_operators (coord t i j) a


/-- Difference of two paths is the Hom differential of a degree −2 map.
At q = 0 the first summand vanishes by the shape of the target. -/
def Boundary (h k : Homotopy f g) : Prop :=
  ∃ r : ∀ i j, X.X i ⟶ Y.X j, (∀ i j, j+2 ≠ i → r i j = 0) ∧
    ∀ q, h.hom (q+1) q - k.hom (q+1) q =
      r (q+1) (q-1) ≫ Y.d (q-1) q - X.d (q+1) (q+2) ≫ r (q+2) q

/-- A single compatible degree −2 witness across the entire diagram. -/
def TrackBoundary (s t : Track (canonicalMap (B := B) f) (canonicalMap (B := B) g)) : Prop :=
  ∃ r : ∀ i j, Component B X Y i j, (∀ i j, j+2 ≠ i → ∀ p, (r i j).val p = 0) ∧
    ∀ p q, (s.stage p).hom (q+1) q - (t.stage p).hom (q+1) q =
      (r (q+1) (q-1)).val p ≫ (obj (B := B) Y p).d (q-1) q -
      (obj (B := B) X p).d (q+1) (q+2) ≫ (r (q+2) q).val p

/-- Preservation and reflection of the degree −2 boundary relation. -/
theorem boundary_iff (h k : Homotopy f g) :
    TrackBoundary (B := B) (trackEquiv h) (trackEquiv k) ↔ Boundary h k := by
  constructor
  · rintro ⟨r, hz, hr⟩
    refine ⟨fun i j => componentEquiv.symm (r i j), ?_, ?_⟩
    · intro i j e
      apply vertex_injective (B := B)
      simp only [read_component, hz i j e, Functor.map_zero]
    · intro q
      apply vertex_injective (B := B)
      simp only [Functor.map_sub, Functor.map_comp, read_component]
      exact hr 0 q
  · rintro ⟨r, hz, hr⟩
    refine ⟨fun i j => extend (r i j), ?_, ?_⟩
    · intro i j e p
      change (F p).map (r i j) = 0
      rw [hz i j e, Functor.map_zero]
    · intro p q
      have e := congrArg (fun z => (F p).map z) (hr q)
      simp only [Functor.map_sub, Functor.map_comp] at e
      exact e

end
end GLCAmitsurCanonicalTracks
