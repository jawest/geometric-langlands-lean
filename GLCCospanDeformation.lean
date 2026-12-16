import GLCCospanSection

/-! # Contract the redundant zero branch of the fixed-source cone space -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone.Cospan
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open SimplicialModule PathExtension EndpointPath
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G Z : CochainComplex A ℤ} (f : F ⟶ G)
  {n m : ℕ} {i j : V.{u} n}

open ConeTrack (Extra noExtra)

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

variable (z : (dualFiber k T f Z) _⦋n⦌) (θ : ⦋n⦌ ⟶ ⦋1⦌)

def advance : Extra k G T n := by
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
  exact zero_comp_apply (G := G) (Z := Z) k T t ((arm z.right i).app t a)

theorem advance_pull (ψ : ⦋m⦌ ⟶ ⦋n⦌) (y : V.{u} m) :
    (advance k T f ((dualFiber k T f Z).map ψ.op z) (ψ ≫ θ)).val y =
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
    (advance k T f z (SimplexCategory.const _ _ 1)).val i = (noExtra k G T n).val i := by
  letI := mappingSimplicialCategory (A := A) k
  apply NatTrans.ext
  funext t a
  have e : later a.2 (cut a.1 ≫ SimplexCategory.const _ ⦋1⦌ 1) = clock t 1 :=
    time_ext (fun _ => max_eq_right (Fin.le_last _))
  change (track z.right i).app t (a.1,later a.2 (cut a.1 ≫ SimplexCategory.const _ ⦋1⦌ 1)) = _
  rw [e,track_end]
  exact zero_comp_apply (G := G) (Z := Z) k T t ((arm z.right i).app t a.1)

theorem arm_zero (hZ : IsZero Z) :
    letI := mappingSimplicialCategory (A := A) k
    arm z.right i = zeroOn (mappingModule k T Z) _ := by
  letI := mappingSimplicialCategory (A := A) k
  apply NatTrans.ext
  funext t a
  have e : (eHomEquiv SSet (𝟙 Z)).app t PUnit.unit = (mappingUnitEquiv k Z Z 0).app t PUnit.unit :=
    congrArg (fun f => (mappingUnitEquiv k Z Z f).app t PUnit.unit) (hZ.eq_of_src (𝟙 Z) 0)
  rw [eHomEquiv_id] at e
  have h := congrFun (NatTrans.congr_app (e_comp_id SSet T Z) t) ((arm z.right i).app t a)
  change (sHomComp T Z Z).app t ((arm z.right i).app t a, (eId SSet Z).app t PUnit.unit) = _ at h
  rw [e] at h
  exact h.symm.trans (zero_comp_apply (G := Z) (Z := Z) k T t _)

def deformPair : (dualFiber k T f Z) _⦋n⦌ :=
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

end GLCFoundations.FiberCone.Cospan
