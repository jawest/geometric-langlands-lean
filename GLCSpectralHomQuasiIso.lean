import GLCSpectralHomCone
import GLCSpectralStrictQis

/-! # K-projectivity makes product Hom preserve quasi-isomorphisms -/

open CategoryTheory DualNumber
namespace GLCSpectral.Koszul
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {M N : DG k} {i : ℤ}

variable (w : M ⟶ N)

theorem cone_primitive (hw : qis k w) (y : Seq N) (x : Seq M)
    (hy : y ∈ rows N i) (hx : x ∈ rows M (i+1))
    (h : boundary N y + (post w).f x = 0) (g : boundary M x = 0) :
    ∃ a ∈ rows N (i-1), ∃ b ∈ rows M i,
      boundary N a + (post w).f b = y ∧ -boundary M b = x := by
  have hc : boundary (dgCone w) (join w y x) = 0 := by
    rw [join_d, h, g, neg_zero]
    rfl
  obtain ⟨v,hv,he⟩ := hom_acyclic (cone_acyclic w hw) ((join_degree w y x).mpr ⟨hy,hx⟩) hc
  let a := (splitCone w v).1
  let b := (splitCone w v).2
  have hd := (join_degree w a b (i := i-1)).mp hv
  rw [sub_add_cancel] at hd
  change boundary (dgCone w) (join w a b) = _ at he
  rw [join_d] at he
  exact ⟨a,hd.1,b,hd.2,congrArg (fun z => (splitCone w z).1) he,
    congrArg (fun z => (splitCone w z).2) he⟩

theorem post_qis (hw : qis k w) : QuasiIso (induced (post w)) := by
  apply strict_qis
  · intro j y hy hc
    obtain ⟨a,ha,b,hb,e,g⟩ := cone_primitive w hw y 0 (i := j) hy (Submodule.zero_mem _)
      (by rw [map_zero, add_zero]; exact hc) (map_zero _)
    exact ⟨b,hb,neg_eq_zero.mp g,a,ha,e⟩
  · rintro j x hx hc ⟨a,ha,e⟩
    obtain ⟨_,_,b,hb,_,g⟩ := cone_primitive w hw (-a) x (i := j-1) (Submodule.neg_mem _ ha)
      (by rw [sub_add_cancel]; exact hx) (by rw [map_neg, show boundary N a = _ from e,
        neg_add_cancel]) hc
    exact ⟨-b,Submodule.neg_mem _ hb,(map_neg _ _).trans g⟩

def functor (k : Type u) [Field k] : DG k ⥤ CochainComplex (ModuleCat.{u} k) ℤ where
  obj X := complex (hom X)
  map f := induced (post f)
  map_id _ := rfl
  map_comp _ _ := rfl

end
end GLCSpectral.Koszul
