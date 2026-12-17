import GLCProjectiveCartierSummandSum
import GLCProjectiveLineBase

/-! On global sections only the weight-zero projection survives. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.PowerSum
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct PowerCover
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k


theorem negative_projection (i : Fin p) (hi : i ≠ 0) (x : (directImage k p).val.obj (op ⊤)) :
    ((modes k p).π i).val.app (op ⊤) x = 0 := by
  have e : weight p i < 0 := by
    rw [weight, if_neg (show i.val ≠ 0 from fun h => hi (Fin.ext h))]
    decide
  exact Sections.global_negative k e _

theorem global_reconstruction (x : (directImage k p).val.obj (op ⊤)) :
    ((modes k p).ι 0).val.app (op ⊤) (((modes k p).π 0).val.app (op ⊤) x) = x := by
  let ev : (directImage k p ⟶ directImage k p) →+ (directImage k p).val.obj (op ⊤) :=
    ⟨⟨fun t => t.val.app (op ⊤) x, rfl⟩, fun _ _ => rfl⟩
  have e := congrArg ev (modes_total k p)
  rw [map_sum, Finset.sum_eq_single 0] at e
  · exact e
  · intro i _ hi
    change ((modes k p).ι i).val.app (op ⊤) (((modes k p).π i).val.app (op ⊤) x) = 0
    rw [negative_projection k p i hi]
    exact map_zero (((modes k p).ι i).val.app (op ⊤)).hom
  · simp

def globalSections : (directImage k p).val.obj (op ⊤) ≃+ Sections.Global k 0 where
  toFun x := ((modes k p).π 0).val.app (op ⊤) x
  invFun y := ((modes k p).ι 0).val.app (op ⊤) y
  map_add' x y := map_add (((modes k p).π 0).val.app (op ⊤)).hom x y
  left_inv := global_reconstruction k p
  right_inv y := congrArg (fun t : line k p 0 ⟶ line k p 0 => t.val.app (op ⊤) y)
    (bicone_ι_π_self (modes k p) 0)

theorem one_ne_zero_projection :
    globalSections k p (1 : Γ(model k, ⊤)) ≠ 0 := by
  intro h
  have ht : (1 : Γ(model k, ⊤)) = 0 :=
    (globalSections k p).injective (h.trans (map_zero _).symm)
  have e := congrArg (chartMap k Side.zero).appTop ht
  rw [map_one, map_zero] at e
  have g := congrArg (Scheme.ΓSpecIso (.of k[X])).hom e
  rw [map_one, map_zero] at g
  exact (one_ne_zero : (1 : k[X]) ≠ 0) g

end
end GLC1.ProjectiveLine.Cartier.PowerSum
