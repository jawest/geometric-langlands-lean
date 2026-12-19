import GLCAffinePullbackTowerPaths

/-! Three successive affine extensions. Compare the two orders of tensor cancellation
inside the actual sheaf pullback, then compute their common mate on global numerators. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineTildeFunctor
open GLCAffineTildeBaseChangeMap GLCAffineTildeHomUnique GLCAffinePullbackHom
open GLCAffinePullbackNatural GLCAffinePullbackTower GLCAffinePullbackCoherence
namespace GLCAffinePullbackThree
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option quotPrecheck false

variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R S] [Algebra S T] [Algebra T U] [Algebra R T] [Algebra S U] [Algebra R U]
    [IsScalarTower R S T] [IsScalarTower S T U] [IsScalarTower R S U] [IsScalarTower R T U]
    (M : ModuleCat.{u} R)

local notation "MS" => GLCAffineLocalizedBaseChange.Over (S := S)
local notation "MT" => GLCAffineLocalizedBaseChange.Over (S := T)
local notation "MU" => GLCAffineLocalizedBaseChange.Over (S := U)
local notation "kST" => cancelTensor (S := S) (T := T) M
local notation "kTU" => cancelTensor (S := T) (T := U) M
local notation "kSU" => cancelTensor (S := S) (T := U) M
local notation "kOut" => cancelTensor (S := T) (T := U) (MS M)

/-- Cancel S before T, extending the first cancellation to U. -/
def inner : MU (MT (MS M)) ⟶ MU M :=
  (tensorFunctor T U).map (kST).toModuleIso.hom ≫ (kTU).toModuleIso.hom

/-- Cancel T before S. -/
def outer : MU (MT (MS M)) ⟶ MU M :=
  (kOut).toModuleIso.hom ≫ (kSU).toModuleIso.hom

local notation "I₃" => inner (S := S) (T := T) (U := U) M
local notation "O₃" => outer (S := S) (T := T) (U := U) M

omit [Algebra S U] [IsScalarTower S T U] [IsScalarTower R S U] in
theorem inner_tmul (v : U) (t : T) (s : S) (m : M) :
    I₃ (v ⊗ₜ[T] (t ⊗ₜ[S] (s ⊗ₜ[R] m))) = ((s • t) • v) ⊗ₜ[R] m := rfl

omit [Algebra R T] [IsScalarTower R S T] [IsScalarTower R T U] in
theorem outer_tmul (v : U) (t : T) (s : S) (m : M) :
    O₃ (v ⊗ₜ[T] (t ⊗ₜ[S] (s ⊗ₜ[R] m))) = (s • (t • v)) ⊗ₜ[R] m := rfl

theorem cancel_assoc : I₃ = O₃ := by
  apply ModuleCat.hom_ext
  apply AlgebraTensorModule.ext
  intro v x
  induction x using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, LinearMap.map_zero]
  | add x y hx hy => simp only [TensorProduct.tmul_add, LinearMap.map_add, hx, hy]
  | tmul t y =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, LinearMap.map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, LinearMap.map_add, hx, hy]
    | tmul s m =>
      change ((s • t) • v) ⊗ₜ[R] m = (s • (t • v)) ⊗ₜ[R] m
      rw [smul_assoc]

local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "h" => Spec.map (CommRingCat.ofHom (algebraMap T U))
local notation "p" => pullToTensor (S := S) M
local notation "q" => pullToTensor (S := T) (MS M)
local notation "r" => pullToTensor (S := U) (MT (MS M))
local notation "q₀" => pullToTensor (S := U) (MT M)
local notation "src" => (pull h).obj ((pull g).obj ((pull f).obj (tilde M)))
local notation "pairST" => (pull g).map p ≫ q ≫ (sheafIso kST).hom

/-- Pull the two-step comparison to Spec U, then cancel T. -/
def innerPull : src ⟶ tilde (MU M) :=
  (pull h).map pairST ≫ q₀ ≫ (sheafIso kTU).hom

/-- First pull the R → S map twice, then compare the last two steps and cancel S. -/
def outerPull : src ⟶ tilde (MU M) :=
  (pull h).map ((pull g).map p) ≫ (pull h).map q ≫ r ≫
    (sheafIso kOut).hom ≫ (sheafIso kSU).hom

local notation "IP" => innerPull (S := S) (T := T) (U := U) M
local notation "OP" => outerPull (S := S) (T := T) (U := U) M

/-- The two parenthesizations give the same morphism on the threefold pullback. -/
theorem pull_assoc : IP = OP := by
  have n := pullToTensor_natural (S := U) (kST).toModuleIso.hom
  change (pull h).map (sheafIso kST).hom ≫ q₀ =
    r ≫ (tildeFunctor U).map ((tensorFunctor T U).map (kST).toModuleIso.hom) at n
  have c := congrArg ((tildeFunctor U).map) (cancel_assoc (S := S) (T := T) (U := U) M)
  rw [inner,outer,Functor.map_comp,Functor.map_comp] at c
  unfold innerPull outerPull
  simp only [Functor.map_comp,Category.assoc]
  rw [← Category.assoc ((pull h).map (sheafIso kST).hom), n, Category.assoc]
  exact congrArg (fun z => (pull h).map ((pull g).map p) ≫ (pull h).map q ≫ r ≫ z) c

local notation "adj" => (schemeAdj f).comp (schemeAdj g)
local notation "pairMate" => toPush (S := S) M ≫ (push f).map
  (toPush (S := T) (MS M) ≫ (push g).map (sheafIso kST).hom)
local notation "lastMate" => toPush (S := U) (MT M) ≫ (push h).map (sheafIso kTU).hom
local notation "mate₃" => ((adj).comp (schemeAdj h)).homEquiv (tilde M) (tilde (MU M))

/-- Transpose the outer-first comparison by composing the inner-first two-step mate
with the last unit and cancellation. -/
theorem triple_transpose :
    mate₃ OP = pairMate ≫ (push f).map ((push g).map lastMate) := by
  rw [← pull_assoc, innerPull]
  let a := adj
  let b := schemeAdj h
  let k := (sheafIso kTU).hom
  have e : b.homEquiv _ _ (q₀ ≫ k) = lastMate :=
    (b.homEquiv_naturality_right q₀ k).trans
      (congrArg (fun x => x ≫ (push h).map k) (pullToTensor_transpose (S := U) (MT M)))
  calc
    _ = a.homEquiv _ _ (b.homEquiv _ _ ((pull h).map pairST ≫ q₀ ≫ k)) :=
      congrArg (fun E => E (tilde M) (tilde (MU M)) ((pull h).map pairST ≫ q₀ ≫ k))
        (Adjunction.comp_homEquiv a b)
    _ = a.homEquiv _ _ (pairST ≫ lastMate) := by
      rw [b.homEquiv_naturality_left,e]
    _ = _ := (a.homEquiv_naturality_right pairST lastMate).trans
      (congrArg (fun x => x ≫ (push f).map ((push g).map lastMate))
        (iterated_pull_transpose (S := S) (T := T) M))

private theorem top_three {X Y Z W : Scheme.{u}}
    (a : Y ⟶ X) (b : Z ⟶ Y) (c : W ⟶ Z)
    {A : X.Modules} {B : Z.Modules} {C D : W.Modules}
    (i : A ⟶ (push a).obj ((push b).obj B)) (j : B ⟶ (push c).obj C) (k : C ⟶ D)
    (x : A.val.obj (Opposite.op ⊤)) (y : B.val.obj (Opposite.op ⊤)) (z : C.val.obj (Opposite.op ⊤))
    (hi : topApply i x = y) (hj : topApply j y = z) :
    topApply (i ≫ (push a).map ((push b).map (j ≫ (push c).map k))) x = topApply k z := by
  have l := congrArg (fun u : ((push a).obj ((push b).obj B)).val.obj (Opposite.op ⊤) =>
    @topApply W C D k (@topApply Z B ((push c).obj C) j u)) hi
  have r' := congrArg (fun v : ((push c).obj C).val.obj (Opposite.op ⊤) =>
    @topApply W C D k v) hj
  exact l.trans r'

/-- The actual threefold mate still carries each global numerator to 1 ⊗ m. -/
theorem triple_numerator (m : M) :
    topApply (mate₃ OP) (numerator M ⊤ m) =
      numerator (MU M) ⊤ ((1 : U) ⊗ₜ[R] m) := by
  let z : MT M := (1 : T) ⊗ₜ[R] m
  let w : MU (MT M) := (1 : U) ⊗ₜ[T] z
  have a := top_three f g h (A := tilde M) (B := tilde (MT M)) (C := tilde (MU (MT M)))
    (D := tilde (MU M)) pairMate (toPush (S := U) (MT M)) (sheafIso kTU).hom
    (numerator M ⊤ m) (numerator (MT M) ⊤ z) (numerator (MU (MT M)) ⊤ w)
    (GLCAffinePullbackTowerPaths.iterated_numerator (S := S) (T := T) M m)
    (toPush_numerator (S := U) (MT M) z)
  have b : topApply (sheafIso kTU).hom (numerator (MU (MT M)) ⊤ w) =
      numerator (MU M) ⊤ ((1 : U) ⊗ₜ[R] m) := by
    refine (sheafIso_const kTU ⊤ w 1 (fun _ _ => Submonoid.one_mem _)).trans ?_
    apply congrArg (numerator (MU M) ⊤)
    dsimp only [w,z]
    rw [cancelTensor_tmul,one_smul]
  rw [triple_transpose]
  exact a.trans b

/-- Reassociating the three adjunctions and changing the cancellation order
give the same forward mate. -/
theorem mate_assoc :
    mate₃ IP =
      ((schemeAdj f).comp ((schemeAdj g).comp (schemeAdj h))).homEquiv
        (tilde M) (tilde (MU M)) OP := by
  rw [pull_assoc]
  simp only [Adjunction.comp_homEquiv]
  rfl

end
end GLCAffinePullbackThree
