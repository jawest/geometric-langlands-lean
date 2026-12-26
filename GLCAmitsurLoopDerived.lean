import GLCAmitsurLoopGroup
import GLCAmitsurShiftNormalized
import GLCMappingKan

/-! Based simplicial π₁ in the path-groupoid model. The object is Kan by
the existing horn-filling theorem, and its base is the zero vertex.
The derived comparison uses the previous resolved word model. -/
open CategoryTheory Simplicial Opposite
open scoped ReflQuiver
open SimplexCategory.Truncated SimplicialObject.Truncated SSet.Truncated
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace GLCAmitsurLoop
variable {k : Type u} [CommRing k] (X : SimplicialObject (ModuleCat.{u} k))

theorem kan : SSet.KanComplex (space X) := GLCFoundations.SimplicialModule.kan X

/-- A prescribed composable pair of loops and a long side bound an actual
triangle exactly when their classes satisfy the group law. -/
theorem triangle_iff (v w z : basedEdges X) :
    (∃ t : X _⦋2⦌, D X 2 t = v.val ∧ D X 0 t = w.val ∧ D X 1 t = z.val) ↔
      turn X v * turn X w = turn X z := by
  rw [← turn_add, turn_eq]
  constructor
  · rintro ⟨t,hv,hw,hz⟩
    apply (loop_eq X _ _).mp
    rw [loop_add]
    exact (gen_triangle X (arrow X v) (arrow X w) (arrow X z) t hv hw hz).symm
  · intro h
    obtain ⟨t,h₁,h₂,h₀⟩ := (edgeClass_eq_iff X (v+w) z).mp h
    change D X 0 t = v.val + w.val - z.val at h₀
    change D X 1 t = 0 at h₁
    change D X 2 t = 0 at h₂
    refine ⟨t + S X 1 v.val + S X 0 (z.val - v.val), ?_, ?_, ?_⟩
    · rw [map_add, map_add, ds21, ds20, map_sub,
        show d X 1 z.val = 0 from z.property.2, show d X 1 v.val = 0 from v.property.2,
        sub_self, map_zero, h₂, zero_add, add_zero]
    · rw [map_add, map_add, ds01, ds00, show d X 0 v.val = 0 from v.property.1,
        map_zero, h₀, add_zero]
      abel
    · rw [map_add, map_add, ds11, ds10, h₁, zero_add, add_comm, sub_add_cancel]

open GLCAmitsurShift GLCAmitsurRoof DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  {U V : ModuleCat.{u} A} (a : U ⟶ V) [Projective U] [Projective V] [Mono a]
  (T : ZCh A) (ε : B →ₗ[A] A) (hε : ε 1 = 1) (hT : Limits.IsZero (T.X (-1)))

private def asGroup {M N : Type*} [AddGroup M] [AddGroup N] (e : M ≃+ N) :
    Multiplicative M ≃* Multiplicative N where
  toFun m := Multiplicative.ofAdd (e m.toAdd)
  invFun n := Multiplicative.ofAdd (e.symm n.toAdd)
  left_inv m := Multiplicative.toAdd.injective (e.symm_apply_apply m.toAdd)
  right_inv n := Multiplicative.toAdd.injective (e.apply_symm_apply n.toAdd)
  map_mul' m n := Multiplicative.toAdd.injective (map_add e m.toAdd n.toAdd)

def piDerived (hε : ε 1 = 1) (hT : Limits.IsZero (T.X (-1))) :
    piOne (simplicialWord a T B) ≃*
      Multiplicative (Q.obj (quotientObject a) ⟶ (Q.obj T)⟦(-1:ℤ)⟧) :=
  (piHomology _).trans (asGroup (firstDerived a T ε hε hT))

theorem piDerived_turn (v : basedEdges (simplicialWord a T B)) :
    (piDerived a T ε hε hT (turn _ v)).toAdd =
      firstDerived a T ε hε hT (edgeClass _ v) :=
  congrArg (firstDerived a T ε hε hT) (piHomology_turn _ v)

end GLCAmitsurLoop
