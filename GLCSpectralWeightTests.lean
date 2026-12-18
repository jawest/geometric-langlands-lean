import GLCSpectralWeightCompact
import GLCSpectralWeightSlices

/-! # Four compactness tests in the product of ordinary localizations -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}

variable (k : Type u) [Field k] (a : ℤ)

theorem free_nonzero : ¬IsZero ((qis k).Q.obj (regular k)) := by
  intro h
  apply diagonal_free_nonzero (qis k).Q
  rw [h.eq_of_src ((qis k).Q.map (regularAug k) ≫ diagonalArrow (qis k).Q) ((qis k).Q.map (dgZero k (regular k) (points k))),freeEquiv_map]
  rfl

theorem augmentation_nonzero : ¬IsZero ((qis k).Q.obj (point k 0)) := by
  intro h
  exact detected_in_localization (qis k).Q 0 (h.eq_of_src _ _)

def shifts : Cofan (fun n : ℕ => (localize k).obj (fun _ => point k n)) :=
  Cofan.mk ((localize k).obj (fun _ => points k)) (fun i _ => (qis k).Q.map (pointIn k i))

def shiftsColimit : IsColimit (shifts k) :=
  pointwise _ (fun _ => points_colimit (qis k).Q)

def witness : (localize k).obj (single a (point k 0)) ⟶ (shifts k).pt :=
  extendAt a (fun _ => off a _) (eqToHom (at_weight a (point k 0)) ≫ diagonalArrow (qis k).Q)

theorem witness_at :
    witness k a a = eqToHom (at_weight a (point k 0)) ≫ diagonalArrow (qis k).Q :=
  extendAt_self (Y := (shifts k).pt) a _ _

theorem witness_obstruction : Obstruction (shifts k) (witness k a) := by
  intro S
  let n := S.sup id + 1
  have hn : n ∉ S := fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)
  refine ⟨(localize k).obj (fun _ => point k n), fun _ => (qis k).Q.map (testOut k n),
    fun _ => (qis k).Q.map (testZero k n),?_,?_⟩
  · intro i hi
    funext d
    have hne : i ≠ n := fun e => hn (e ▸ hi)
    exact ((qis k).Q.map_comp _ _).symm.trans
      ((congrArg (qis k).Q.map (test_off k hne)).trans ((qis k).Q.map_comp _ _))
  · intro e
    have he := congrFun e a
    rw [Pi.comp_apply,Pi.comp_apply,witness_at,Category.assoc,Category.assoc] at he
    exact detected_in_localization (qis k).Q n ((cancel_epi _).mp he)

theorem single_augmentation : ¬Compact.{_,_,u} ((localize k).obj (single a (point k 0))) :=
  obstruction _ (shiftsColimit k) _ (witness_obstruction k a)

theorem all_free : ¬Compact.{_,_,u} ((localize k).obj (fun _ => regular k)) :=
  everywhere _ (free_nonzero k)

theorem all_augmentation : ¬Compact.{_,_,u} ((localize k).obj (fun _ => point k 0)) :=
  everywhere _ (augmentation_nonzero k)

theorem four :
    Compact.{_,_,u} ((localize k).obj (single a (regular k))) ∧
    ¬Compact.{_,_,u} ((localize k).obj (single a (point k 0))) ∧
    ¬Compact.{_,_,u} ((localize k).obj (fun _ => regular k)) ∧
    ¬Compact.{_,_,u} ((localize k).obj (fun _ => point k 0)) :=
  ⟨single_free k a,single_augmentation k a,all_free k,all_augmentation k⟩

end
end GLCSpectral.Weight
