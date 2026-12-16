import GLCSpanSection
/-!
# Contract the redundant branch of a zero-span cocone

Advance the second path by taking the maximum of its interval parameter
and the deformation parameter pulled back along the last-vertex cut.
Add that same path to the based difference. The comparison is fixed
throughout and the deformation fixes the section.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.ConeTrack
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open SimplicialModule MappingFiber PathExtension EndpointPath
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G Z : CochainComplex A ℤ} (f : F ⟶ G)
  {n m : ℕ} {i j : V.{u} n}

private def later {s : SimplexCategoryᵒᵖ} (b : I.{u}.obj s) (θ : s.unop ⟶ ⦋1⦌) : I.{u}.obj s :=
  SSet.stdSimplex.objMk ⟨fun x => max (b.down.toOrderHom x) (θ.toOrderHom x),
    fun _ _ h => max_le_max (b.down.toOrderHom.monotone h) (θ.toOrderHom.monotone h)⟩

private theorem time_ext {s : SimplexCategoryᵒᵖ} {b c : I.{u}.obj s}
    (h : ∀ x, b.down.toOrderHom x = c.down.toOrderHom x) : b = c := by
  apply ULift.ext
  exact (show ∀ (x y : s.unop ⟶ ⦋1⦌), (∀ r, x.toOrderHom r = y.toOrderHom r) → x = y from
    by intro x y he; ext r : 3; exact he r) _ _ h

private theorem done {s : SimplexCategoryᵒᵖ} (θ : s.unop ⟶ ⦋1⦌) :
    later (clock.{u} s 1) θ = clock s 1 := time_ext (fun _ => max_eq_left (Fin.le_last _))

variable (z : (fixedOpp k T f Z) _⦋n⦌) (θ : ⦋n⦌ ⟶ ⦋1⦌)

def advance : Extra k T F n := by
  letI := mappingSimplicialCategory (A := A) k
  refine ⟨?_,?_,?_⟩
  · intro i
    refine { app := fun s a => (track z.right i).app s (a.1,later a.2 (cut a.1 ≫ θ)),
             naturality := ?_ }
    intro r s ψ
    funext a
    exact congrFun ((track z.right i).naturality ψ) (a.1,later a.2 (cut a.1 ≫ θ))
  · intro i j t p a b
    dsimp only
    rw [cut_join]
    exact value_join z.right (d := 0) (at_src z.right) p a _
  intro i
  apply NatTrans.ext
  funext t a
  change (track z.right i).app t (a,later (clock _ 1) (cut a ≫ θ)) = _
  rw [done,track_end]
  exact zero_comp_apply (F := F) (Z := Z) k T t ((arm z.right i).app t a)

theorem advance_pull (ψ : ⦋m⦌ ⟶ ⦋n⦌) (y : V.{u} m) :
    (advance k T f ((fixedOpp k T f Z).map ψ.op z) (ψ ≫ θ)).val y =
      (induced ψ ▷ I) ≫ (advance k T f z θ).val (act ψ y) := by
  letI := mappingSimplicialCategory (A := A) k
  apply NatTrans.ext
  funext t a
  change (track (z.right.pull (turn ψ)) y).app t (a.1,later a.2 (cut a.1 ≫ ψ ≫ θ)) =
    (track z.right (act ψ y)).app t ((induced ψ).app t a.1,later a.2
      (cut ((induced ψ).app t a.1) ≫ θ))
  rw [track_pull, show cut ((induced ψ).app t a.1) = _ from cut_push ψ a.1,Category.assoc]
  rfl

theorem advance_start :
    letI := mappingSimplicialCategory (A := A) k
    (advance k T f z (SimplexCategory.const _ _ 0)).val i = track z.right i := by
  letI := mappingSimplicialCategory (A := A) k
  apply NatTrans.ext
  funext t a
  apply congrArg ((track z.right i).app t)
  exact Prod.ext rfl (time_ext (fun _ => max_eq_left (Fin.zero_le _)))

theorem advance_end :
    (advance k T f z (SimplexCategory.const _ _ 1)).val i = (noExtra k T F n).val i := by
  letI := mappingSimplicialCategory (A := A) k
  apply NatTrans.ext
  funext t a
  have e : later a.2 (cut a.1 ≫ SimplexCategory.const _ ⦋1⦌ 1) = clock t 1 :=
    time_ext (fun _ => max_eq_right (Fin.le_last _))
  change (track z.right i).app t (a.1,later a.2 (cut a.1 ≫ SimplexCategory.const _ ⦋1⦌ 1)) = _
  rw [e,track_end]
  exact zero_comp_apply (F := F) (Z := Z) k T t ((arm z.right i).app t a.1)

theorem arm_zero (hZ : IsZero Z) :
    letI := mappingSimplicialCategory (A := A) k
    arm z.right i = zeroOn (mappingModule k Z T) _ := by
  letI := mappingSimplicialCategory (A := A) k
  apply NatTrans.ext
  funext t a
  have e : (eHomEquiv SSet (𝟙 Z)).app t PUnit.unit = (mappingUnitEquiv k Z Z 0).app t PUnit.unit :=
    congrArg (fun f => (mappingUnitEquiv k Z Z f).app t PUnit.unit) (hZ.eq_of_src (𝟙 Z) 0)
  rw [eHomEquiv_id] at e
  have h := congrFun (NatTrans.congr_app (e_id_comp SSet Z T) t) ((arm z.right i).app t a)
  change (sHomComp Z Z T).app t ((eId SSet Z).app t PUnit.unit, (arm z.right i).app t a) = _ at h
  rw [e] at h
  exact h.symm.trans (zero_comp_apply (F := Z) (Z := Z) k T t _)

def deformPair : (fixedOpp k T f Z) _⦋n⦌ :=
  realizePair k T f (endpointFamily k T f z) (advance k T f z θ) Z

theorem deformPair_start (hZ : IsZero Z) :
    deformPair k T f z (SimplexCategory.const _ _ 0) = z := by
  letI := mappingSimplicialCategory (A := A) k
  unfold deformPair
  apply Pair.ext
  · apply side_ext
    · intro i
      rw [realize_arm]
      exact toEndpoint_arm k T f z
    intro i
    rw [realize_left]
    have h : movie k T f (endpointFamily k T f z) i = difference k T f z i := toEndpoint_run k T f z
    apply NatTrans.ext
    funext t a
    simp only [combine,h,advance_start,difference,diff_apply]
    exact sub_add_cancel _ _
  apply side_ext
  · intro i
    rw [realize_zero,arm_zero k T f z hZ]
  intro i
  rw [realize_right,advance_start]

theorem deformPair_end :
    deformPair k T f z (SimplexCategory.const _ _ 1) =
      realizePair k T f (endpointFamily k T f z) (noExtra k T F n) Z := by
  unfold deformPair
  congr 1
  cases ha : advance k T f z (SimplexCategory.const _ _ 1) with
  | mk u _ _ =>
    have h : u = (noExtra k T F n).val := funext fun i =>
      (congrArg (fun b => b.val i) ha).symm.trans (advance_end k T f z)
    subst u
    rfl

def pairHomotopy (Z : CochainComplex A ℤ) : fixedOpp k T f Z ⊗ I ⟶ fixedOpp k T f Z where
  app s a := deformPair (Z := Z) (n := s.unop.len) k T f a.1 a.2.down
  naturality r s ψ := by
    funext a
    let x : (fixedOpp k T f Z) _⦋r.unop.len⦌ := a.1
    let η := arr ψ.unop
    change deformPair k T f ((fixedOpp k T f Z).map η.op x) (η ≫ a.2.down) =
      (fixedOpp k T f Z).map η.op (deformPair k T f x a.2.down)
    rw [deformPair,deformPair,endpointFamily_pull]
    exact (realize_pull k T f _ _ Z η _ (advance_pull k T f x a.2.down η)).symm

theorem pair_start (hZ : IsZero Z) :
    endpoint _ 0 ≫ pairHomotopy k T f Z = 𝟙 _ := by
  apply NatTrans.ext
  funext s x
  exact deformPair_start (n := s.unop.len) k T f x hZ

theorem pair_end (Z : CochainComplex A ℤ) :
    endpoint _ 1 ≫ pairHomotopy k T f Z = coconeComparison k T f Z ≫ coconeSection k T f Z := by
  apply NatTrans.ext
  funext s x
  exact deformPair_end (n := s.unop.len) (Z := Z) k T f x

theorem pair_over (Z : CochainComplex A ℤ) :
    pairHomotopy k T f Z ≫ coconeComparison k T f Z = hold _ ≫ coconeComparison k T f Z := by
  apply NatTrans.ext
  funext s x
  apply ULift.ext
  exact endpoint_realize (n := s.unop.len) k T f _ _ Z

private theorem adv_zero (Z : CochainComplex A ℤ) (x : Family (endpointFiber k T f) n) :
    advance k T f (realizePair k T f x (noExtra k T F n) Z) θ = noExtra k T F n := by
  letI := mappingSimplicialCategory (A := A) k
  have aux {a b : Extra k T F n} (h : ∀ i, a.val i = b.val i) : a = b := by
    obtain ⟨a,_,_⟩ := a
    obtain ⟨b,_,_⟩ := b
    have e : a = b := funext h
    subst b
    rfl
  apply aux
  intro i
  apply NatTrans.ext
  funext t p
  change (track (realizePair k T f x (noExtra k T F n) Z).right i).app t
    (p.1,later p.2 (cut p.1 ≫ θ)) = _
  rw [realize_right]
  rfl

theorem pair_relative (Z : CochainComplex A ℤ) :
    (coconeSection k T f Z ▷ I) ≫ pairHomotopy k T f Z = hold _ ≫ coconeSection k T f Z := by
  apply NatTrans.ext
  funext s x
  let y : Family (endpointFiber k T f) s.unop.len := x.1.down
  let a := realizePair k T f y (noExtra k T F _) Z
  change deformPair k T f a x.2.down = a
  unfold deformPair a
  rw [endpoint_realize,adv_zero]

end GLCFoundations.ConeTrack
