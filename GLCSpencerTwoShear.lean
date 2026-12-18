import GLCSpencerThick

/-! The signed square-zero extension of a two-term complex. The off-diagonal operator can mix the two copies. -/

namespace GLCSpencer.Two
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

open CategoryTheory
variable {R U : Type u} [Ring R] [AddCommGroup U] [Module R U] (d h : U →ₗ[R] U)

def thick := ShortComplex.moduleCatMk
  ((LinearMap.inr R U U).comp (-d)) (d.comp (LinearMap.fst R U U)) (by
    apply LinearMap.ext
    intro x
    exact map_zero d)

theorem signed (x : U × U) :
    (thick d).f (x.1) = -((0, (thick d).g x) : U × U) :=
  Prod.ext (neg_zero.symm) rfl

def change : thick d ⟶ thick d where
  τ₁ := 0
  τ₂ := ModuleCat.ofHom ((LinearMap.inr R U U).comp (h.comp (LinearMap.fst R U U)))
  τ₃ := 0
  comm₁₂ := by
    rw [Limits.zero_comp]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun _ => Prod.ext rfl (map_zero h).symm
  comm₂₃ := by
    rw [Limits.comp_zero]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun _ => map_zero d

theorem nilpotent : change d h ≫ change d h = 0 := by
  apply ShortComplex.hom_ext
  · exact Limits.zero_comp
  · apply ModuleCat.hom_ext
    exact LinearMap.ext fun _ => Prod.ext rfl (map_zero h)
  · exact Limits.zero_comp

def shear : thick d ≅ thick d where
  hom := 𝟙 _ + change d h
  inv := 𝟙 _ - change d h
  hom_inv_id := by
    rw [Preadditive.comp_sub,Category.comp_id,Preadditive.add_comp,Category.id_comp,
      nilpotent,add_zero,add_sub_cancel_right]
  inv_hom_id := by
    rw [Preadditive.comp_add,Category.comp_id,Preadditive.sub_comp,Category.id_comp,
      nilpotent,sub_zero,sub_add_cancel]

theorem shear_value (x : U × U) :
    (shear d h).hom.τ₂ x = (x.1,x.2 + h x.1) := Prod.ext (add_zero _) rfl

def extract (e : thick d ⟶ thick d) : U →ₗ[R] U :=
  (LinearMap.snd R U U).comp (e.τ₂.hom.comp (LinearMap.inl R U U))

theorem extract_change : extract d (shear d h).hom = h := by
  apply LinearMap.ext
  intro x
  change ((shear d h).hom.τ₂ ((x,0) : U × U)).2 = _
  rw [shear_value]
  exact zero_add _

end
end GLCSpencer.Two
