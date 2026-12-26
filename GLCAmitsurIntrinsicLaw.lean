import GLCAmitsurIntrinsicComp

/-! Identity simplices from degree-zero cycles and both unit laws.
The cut identities follow the good-truncation calculation of
GLCMappingSimplicialComp, now for arbitrary dg identities. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
universe u v
namespace GLCAmitsurIntrinsic
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom

open ComplexShape
variable {k : Type u} [CommRing k] {X : Type v} (C : DgModel.{u,u,v} k X) (E F G H : X)

def realize (n : ℕ) (x : (obj C E F).X n) : (space C E F) _⦋n⦌ :=
  ((iso C E F).inv.f n ≫ includeN (space C E F) n).hom x

theorem read_realize (n : ℕ) (x : (obj C E F).X n) :
    (topRead C E F n).hom (realize C E F n x) = (read (C.hom E F) n).hom x := by
  have h : (iso C E F).inv.f n ≫ (iso C E F).hom.f n = 𝟙 _ :=
    HomologicalComplex.congr_hom (iso C E F).inv_hom_id n
  rw [realize,← LinearMap.comp_apply,← ModuleCat.hom_comp,topRead,Category.assoc,
    ← Category.assoc (includeN _ _),includeN_project,Category.id_comp,
    ← Category.assoc,h,Category.id_comp]
  rfl

theorem bd : embeddingDownNat.BoundaryLE 0 :=
  embeddingDownNat.boundaryLE (j := 0) (k' := 1) (by decide)
    (by intro i; change -(i : ℤ) ≠ 1; omega)

def vertexLift (x : (C.hom E F).X 0) (hx : ((C.hom E F).d 0 1).hom x = 0) :
    ModuleCat.of k k ⟶ (obj C E F).X 0 := by
  let f : ModuleCat.of k k ⟶ (C.hom E F).X 0 :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
  have hf : f ≫ (C.hom E F).d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change ((C.hom E F).d 0 1).hom (t • x) = 0
    rw [map_smul,hx,smul_zero]
  exact (C.hom E F).liftCycles f 1 ((up ℤ).next_eq' (by decide : (up ℤ).Rel 0 1)) hf ≫
    ((C.hom E F).truncLE'XIsoCycles embeddingDownNat (i := 0) (i' := 0) rfl bd).inv

def vertex (x : (C.hom E F).X 0) (hx : ((C.hom E F).d 0 1).hom x = 0) :
    (space C E F) _⦋0⦌ := realize C E F 0 ((vertexLift C E F x hx).hom 1)

theorem read_vertex (x : (C.hom E F).X 0) (hx : ((C.hom E F).d 0 1).hom x = 0) :
    (topRead C E F 0).hom (vertex C E F x hx) = x := by
  rw [vertex,read_realize,← LinearMap.comp_apply,← ModuleCat.hom_comp]
  unfold vertexLift
  dsimp only
  erw [TruncatedHom.read,Category.assoc,Iso.inv_hom_id_assoc,HomologicalComplex.liftCycles_i]
  exact LinearMap.toSpanSingleton_one k _ x

def edge (x : (C.hom E F).X (-1)) : (space C E F) _⦋1⦌ :=
  realize C E F 1 ((atSucc (C.hom E F) 0).inv.hom x)

theorem read_edge (x : (C.hom E F).X (-1)) :
    (topRead C E F 1).hom (edge C E F x) = x := by
  rw [edge,read_realize,← LinearMap.comp_apply,← ModuleCat.hom_comp]
  erw [TruncatedHom.read,Iso.inv_hom_id]
  rfl

/-- The totally degenerate simplex of the identity chain map. -/
def identitySimplex (n : ℕ) : (space C E E) _⦋n⦌ :=
  ((space C E E).map (⦋n⦌.const ⦋0⦌ 0).op).hom
    (vertex C E E (C.id E) (C.id_closed E))

theorem identitySimplex_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    ((space C E E).map θ.op).hom (identitySimplex C E n) =
      identitySimplex C E m := by
  have h : (⦋n⦌.const ⦋0⦌ 0).op ≫ θ.op = (⦋m⦌.const ⦋0⦌ 0).op := by
    rw [← op_comp]
    exact congrArg Quiver.Hom.op (Subsingleton.elim _ _)
  unfold identitySimplex
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← CategoryTheory.Functor.map_comp, h]

theorem read_identityZero :
    (topRead C E E 0).hom (identitySimplex C E 0) = C.id E := by
  rw [identitySimplex,
    show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply,
    read_vertex]

theorem read_identitySucc (n : ℕ) :
    (topRead C E E (n+1)).hom (identitySimplex C E (n+1)) = 0 := by
  rw [← identitySimplex_map C E (SimplexCategory.σ (0 : Fin (n + 1)))]
  exact topRead_degenerate C E E 0 _

theorem read_leftId {n : ℕ} (x : (space C E F) _⦋n⦌) :
    (topRead C E F n).hom (multiply C E F F (identitySimplex C F n) x) =
      (topRead C E F n).hom x := by
  rw [multiply_read]
  simp only [identitySimplex_map]
  cases n with
  | zero =>
    rw [sumCuts_zero, back_full, op_id, CategoryTheory.Functor.map_id,
      ModuleCat.hom_id, LinearMap.id_apply, read_identityZero]
    exact C.comp_id _
  | succ n =>
    rw [sumCuts_left, back_full, op_id, CategoryTheory.Functor.map_id,
      ModuleCat.hom_id, LinearMap.id_apply, read_identityZero]
    simp only [sumCuts, read_identitySucc, map_zero, Finset.sum_const_zero, add_zero]
    exact C.comp_id _

theorem read_rightId {n : ℕ} (x : (space C E F) _⦋n⦌) :
    (topRead C E F n).hom (multiply C E E F x (identitySimplex C E n)) =
      (topRead C E F n).hom x := by
  rw [multiply_read]
  simp only [identitySimplex_map]
  cases n with
  | zero =>
    rw [sumCuts_zero, front_full, op_id, CategoryTheory.Functor.map_id,
      ModuleCat.hom_id, LinearMap.id_apply, read_identityZero]
    exact C.id_comp _
  | succ n =>
    rw [sumCuts_right, front_full, op_id, CategoryTheory.Functor.map_id,
      ModuleCat.hom_id, LinearMap.id_apply, read_identityZero]
    simp only [sumCuts, read_identitySucc, map_zero, LinearMap.zero_apply, Finset.sum_const_zero, zero_add]
    exact C.id_comp _

/-- The simplicial unit selects the identity chain map. -/
def simpId : pointwiseUnit k ⟶ space C E E where
  app a := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (identitySimplex C E a.unop.len))
  naturality a b θ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change r • identitySimplex C E b.unop.len =
      ((space C E E).map θ).hom (r • identitySimplex C E a.unop.len)
    rw [map_smul]
    exact congrArg (fun z => (r : k) • z) (identitySimplex_map C E
      (m := b.unop.len) (n := a.unop.len) θ.unop).symm

theorem simpId_one (n : ℕ) :
    ((simpId C E).app (op ⦋n⦌)).hom (1 : k) = identitySimplex C E n :=
  LinearMap.toSpanSingleton_one k _ _

theorem compose_leftId :
    pointwiseMap _ _ (simpId C F) (𝟙 (space C E F)) ≫ compose C E F F =
      (pointwiseLeft (space C E F)).hom := by
  rw [← cancel_epi (pointwiseLeft (space C E F)).inv, Iso.inv_hom_id]
  apply topRead_ext
  intro n x
  let u := (simpId C F).app (op ⦋n⦌)
  change (topRead C E F n).hom
    (multiply C E F F (u.hom (1 : k)) x) = (topRead C E F n).hom x
  rw [simpId_one, read_leftId]

theorem compose_rightId :
    pointwiseMap _ _ (𝟙 (space C E F)) (simpId C E) ≫ compose C E E F =
      (pointwiseRight (space C E F)).hom := by
  rw [← cancel_epi (pointwiseRight (space C E F)).inv, Iso.inv_hom_id]
  apply topRead_ext
  intro n x
  let u := (simpId C E).app (op ⦋n⦌)
  change (topRead C E F n).hom
    (multiply C E E F x (u.hom (1 : k))) = (topRead C E F n).hom x
  rw [simpId_one, read_rightId]

end GLCAmitsurIntrinsic
