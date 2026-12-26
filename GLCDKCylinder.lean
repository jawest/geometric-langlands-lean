import GLCDKFree

/-! An actual cartesian cylinder. A graded projection selects the last
endpoint. Its composite with a chain homotopy need not commute with d.
Taking the boundary produces a chain map with the prescribed restrictions. -/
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
open MonoidalCategory
local notation "E" => ComplexShape.embeddingDownNat

def endAt (S : SSet.{u}) (i : Fin 2) : S ⟶ S ⊗ Δ[1] where
  app j x := (x, SSet.stdSimplex.const 1 i j)
  naturality _ _ _ := rfl

def fst (S : SSet.{u}) : S ⊗ Δ[1] ⟶ S where
  app _ z := z.1
  naturality _ _ _ := rfl

def pick (R : Type u) [CommRing R] (S : SSet.{u}) (n : ℕ) :
    (S ⊗ Δ[1] : SSet.{u}) _⦋n⦌ → (F R S) _⦋n⦌ :=
  fun z => if z.2.down.toOrderHom 0 = 0 then 0 else ModuleCat.freeMk z.1

def chooseEnd (R : Type u) [CommRing R] (S : SSet.{u}) (n : ℕ) :
    (F R (S ⊗ Δ[1])) _⦋n⦌ ⟶ (F R S) _⦋n⦌ :=
  ModuleCat.freeDesc (pick R S n)

theorem chooseEnd_spec (R : Type u) [CommRing R] (S : SSet.{u}) (n : ℕ) (i : Fin 2) :
    (liftF R (endAt S i)).app (op ⦋n⦌) ≫ chooseEnd R S n =
      if i = 0 then 0 else 𝟙 _ := by
  apply ModuleCat.free_hom_ext
  intro x
  change chooseEnd R S n ((ModuleCat.free R).map ((endAt S i).app _) (ModuleCat.freeMk x)) = _
  rw [ModuleCat.free_map_apply]
  refine (ModuleCat.freeDesc_apply (M := (F R S) _⦋n⦌) (pick R S n) ((endAt S i).app _ x)).trans ?_
  change (if i = 0 then 0 else ModuleCat.freeMk x) = _
  split <;> rfl

def axis (R : Type u) [CommRing R] (S : SSet.{u}) (n : ℕ) :
    (N.obj (F R (S ⊗ Δ[1]))).X n ⟶ (N.obj (F R S)).X n :=
  includeN _ n ≫ chooseEnd R S n ≫ project _ n

theorem axis_spec (R : Type u) [CommRing R] (S : SSet.{u}) (n : ℕ) (i : Fin 2) :
    (N.map (liftF R (endAt S i))).f n ≫ axis R S n =
      if i = 0 then 0 else 𝟙 _ := by
  let f := liftF R (endAt S i)
  have v : (N.map f).f n ≫ includeN _ n = includeN _ n ≫ f.app (op ⦋n⦌) := by
    change (AlgebraicTopology.NormalizedMooreComplex.map f).f n ≫
        (AlgebraicTopology.NormalizedMooreComplex.objX _ n).arrow =
      (AlgebraicTopology.NormalizedMooreComplex.objX _ n).arrow ≫ f.app _
    simp only [AlgebraicTopology.NormalizedMooreComplex.map_f,Subobject.factorThru_arrow]
  rw [axis,← Category.assoc, v, Category.assoc, ← Category.assoc (f.app _),chooseEnd_spec]
  split
  · rw [zero_comp,comp_zero]
  · rw [Category.id_comp,includeN_project]; rfl

theorem selector (R : Type u) [CommRing R] (S : SSet.{u}) (d : ℤ) :
    ∃ a : (D (F R (S ⊗ Δ[1]))).X d ⟶ (D (F R S)).X d,
      (push (liftF R (endAt S 0))).f d ≫ a = 0 ∧
      (push (liftF R (endAt S 1))).f d ≫ a = 𝟙 _ := by
  by_cases h : ∃ n, (E).f n = d
  · obtain ⟨n,rfl⟩ := h
    refine ⟨(slot _ n).hom ≫ axis R S n ≫ (slot _ n).inv,?_,?_⟩
    · rw [push,extendMap_f _ E (i := n) rfl]
      simp only [slot,Category.assoc,Iso.inv_hom_id_assoc]
      rw [← Category.assoc ((N.map _).f n),axis_spec,if_pos rfl,zero_comp,comp_zero]
    · rw [push,extendMap_f _ E (i := n) rfl]
      simp only [slot,Category.assoc,Iso.inv_hom_id_assoc]
      rw [← Category.assoc ((N.map _).f n),axis_spec,if_neg (by decide),Category.id_comp,
        Iso.hom_inv_id]
  · have z := (N.obj (F R S)).isZero_extend_X E d (not_exists.mp h)
    exact ⟨0,z.eq_of_src _ _,z.eq_of_src _ _⟩

variable {X : SM R} {S : SSet.{u}}

theorem restrict_map (i : Fin 2) (a : S ⟶ underlying X) :
    push (liftF R (endAt S i)) ≫ push (linear (fst S ≫ a)) = push (linear a) := by
  rw [← push_comp,← linear_left]
  have e : endAt S i ≫ fst S = 𝟙 S := rfl
  rw [← Category.assoc,e,Category.id_comp]

theorem cylinder (a b : S ⟶ underlying X) (h : Homotopy (push (linear b)) (push (linear a))) :
    ∃ H : S ⊗ Δ[1] ⟶ underlying X, endAt S 0 ≫ H = a ∧ endAt S 1 ≫ H = b := by
  let g := fun i j => (selector R S i).choose ≫ h.hom i j
  let d := Homotopy.nullHomotopicMap (C := D (F R (S ⊗ Δ[1]))) (D := D X) g
  have left : push (liftF R (endAt S 0)) ≫ d = 0 := by
    unfold d
    rw [Homotopy.comp_nullHomotopicMap]
    have e : (fun i j => (push (liftF R (endAt S 0))).f i ≫ g i j) =
        (fun i j => (0 : (D (F R S)).X i ⟶ (D X).X j)) := by
      funext i j
      unfold g
      rw [← Category.assoc,(selector R S i).choose_spec.1,zero_comp]
    rw [e]
    apply HomologicalComplex.hom_ext
    intro i
    change dNext i _ + prevD i _ = _
    simp [dNext,prevD]
  have right : push (liftF R (endAt S 1)) ≫ d + push (linear a) = push (linear b) := by
    unfold d
    rw [Homotopy.comp_nullHomotopicMap]
    have e : (fun i j => (push (liftF R (endAt S 1))).f i ≫ g i j) = h.hom := by
      funext i j
      unfold g
      rw [← Category.assoc,(selector R S i).choose_spec.2,Category.id_comp]
    rw [e]
    apply HomologicalComplex.hom_ext
    intro i
    exact (h.comm i).symm
  obtain ⟨q,hq⟩ := full (d + push (linear (fst S ≫ a)))
  refine ⟨decode q,?_,?_⟩
  · apply (Function.LeftInverse.injective (g := decode) (f := linear) decode_linear)
    apply faithful
    rw [linear_left,linear_decode,push_comp,hq,Preadditive.comp_add,restrict_map,left,zero_add]
  · apply (Function.LeftInverse.injective (g := decode) (f := linear) decode_linear)
    apply faithful
    rw [linear_left,linear_decode,push_comp,hq,Preadditive.comp_add,restrict_map,right]

end GLCDKFree
