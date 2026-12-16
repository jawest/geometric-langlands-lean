import GLCSquareTotalSigns

/-! # The triangle in the long mapping module which adds the common path back -/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite
open CochainComplex CochainComplex.HomComplex Simplicial SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SquareTotal
open CoherentNerve ConeRotation FiberCone
variable {k : Type u} [Field k]
local instance : SimplicialCategory (CochainComplex (ModuleCat.{u} k) ℤ) :=
  mappingSimplicialCategory k
local notation "K" => Ch k
variable {X A B Y : CochainComplex (ModuleCat.{u} k) ℤ}

local notation "M" => mappingModule k X Y

variable (l r : (mappingModule k X Y) _⦋1⦌)

/-- This actual 2-simplex has middle face l and final face r when the
two paths have the same start. The first face encodes their difference. -/
def bridge : (mappingModule k X Y) _⦋2⦌ :=
  ((M).σ 1).hom r + ((M).σ 0).hom (l - r)

theorem bridge_one : (sHom X Y).δ 1 (bridge l r) = l := by
  have e : ((M).δ 1).hom (((M).σ 1).hom r) = r :=
    congrArg (fun m => ModuleCat.Hom.hom m r) ((M).δ_comp_σ_self (i := (1 : Fin 2)))
  have f : ((M).δ 1).hom (((M).σ 0).hom (l-r)) = l-r :=
    congrArg (fun m => ModuleCat.Hom.hom m (l-r)) ((M).δ_comp_σ_succ (i := (0 : Fin 2)))
  change ((M).δ 1).hom (bridge l r) = _
  rw [bridge,map_add,e,f,add_sub_cancel]

theorem bridge_two (h : (sHom X Y).δ 1 l = (sHom X Y).δ 1 r) :
    (sHom X Y).δ 2 (bridge l r) = r := by
  have e : ((M).δ 2).hom (((M).σ 1).hom r) = r :=
    congrArg (fun m => ModuleCat.Hom.hom m r) ((M).δ_comp_σ_succ (i := (1 : Fin 2)))
  have f : ((M).δ 2).hom (((M).σ 0).hom (l-r)) = ((M).σ 0).hom (((M).δ 1).hom (l-r)) :=
    congrArg (fun m => ModuleCat.Hom.hom m (l-r))
      ((M).δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide))
  change ((M).δ 1).hom l = ((M).δ 1).hom r at h
  change ((M).δ 2).hom (bridge l r) = _
  rw [bridge,map_add,e,f,map_sub,h,sub_self,map_zero,add_zero]

theorem bridge_read :
    (simplexRead k X Y 1).hom ((sHom X Y).δ 0 (bridge l r)) =
      (simplexRead k X Y 1).hom l - (simplexRead k X Y 1).hom r := by
  have e : ((M).δ 0).hom (((M).σ 1).hom r) = ((M).σ 0).hom (((M).δ 0).hom r) :=
    congrArg (fun m => ModuleCat.Hom.hom m r)
      ((M).δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide))
  have w : ((M).δ 0).hom (((M).σ 0).hom (l-r)) = l-r :=
    congrArg (fun m => ModuleCat.Hom.hom m (l-r)) ((M).δ_comp_σ_self (i := (0 : Fin 2)))
  change (simplexRead k X Y 1).hom (((M).δ 0).hom (bridge l r)) = _
  rw [bridge,map_add,e,w,map_add,simplexRead_degenerate,zero_add,map_sub]

theorem bridge_zero (h : (sHom X Y).δ 1 l = (sHom X Y).δ 1 r)
    (w : (M) _⦋1⦌) (a : (sHom X Y).δ 1 w = (sHom X Y).δ 0 r)
    (b : (simplexRead k X Y 1).hom w =
      (simplexRead k X Y 1).hom l - (simplexRead k X Y 1).hom r) :
    (sHom X Y).δ 0 (bridge l r) = w := by
  apply ConeTrack.edge_ext k Y
  · change (sHom X Y).δ 1 ((sHom X Y).δ 0 (bridge l r)) = (sHom X Y).δ 1 w
    rw [a]
    refine Eq.trans ?_ (congrArg ((sHom X Y).δ 0) (bridge_two l r h))
    exact ((sHom X Y).δ_comp_δ_apply (i := 0) (j := 1) (by decide) (bridge l r)).symm
  exact (bridge_read l r).trans b.symm

theorem bridge_self (d : X ⟶ Y) (e : (sHom X Y).δ 0 r = homEquiv' _ _ d) :
    (sHom X Y).δ 0 (bridge r r) = constant d := by
  apply bridge_zero r r rfl (constant d) ((constant_face _ 1).trans e.symm)
  rw [sub_self,← constant_degen]
  exact simplexRead_degenerate k X Y (n := 0) 0 _

variable {f : X ⟶ A} {g : X ⟶ B} {i : A ⟶ Y} {j : B ⟶ Y}
  (c : Cell f g i j)

theorem Cell.post_bridge :
    (sHom X Y).δ 0 (bridge c.l c.r) = Three.post c.out (SignedSpan.film k f g) := by
  apply bridge_zero _ _ (c.ls.trans c.rs.symm)
  · rw [Three.post_end _ _ 1 _ (SignedSpan.film_start k f g),c.out_diag,c.rt]
  rw [ConeTrack.post_read,SignedSpan.film_read,Cell.out,out_inl]
  rfl

theorem Cell.pre_bridge :
    (sHom X Y).δ 0 (bridge c.l c.r) = Three.pre c.into (SignedCospan.film k i j) := by
  apply bridge_zero _ _ (c.ls.trans c.rs.symm)
  · rw [Three.pre_end _ _ 1 _ (SignedCospan.film_start k i j),c.into_diag,c.rt]
  rw [ConeRotation.pre_read,SignedCospan.film_read,Cell.into,in_trace]
  rfl

end GLCFoundations.SquareTotal
