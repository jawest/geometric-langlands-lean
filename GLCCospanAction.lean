import GLCCospanEquivalence
import GLCCospanSquare

/-! # The comparison acts by precomposing the two actual triangles -/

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


open scoped ZeroObject
open ConeTrack (rightMaps rightIso noExtra rightIdentity enrichedMaps intoRight)
variable [HasHomotopyCofiber f] [HasZeroObject (CochainComplex A ℤ)]
variable (t : SimplexCategoryᵒᵖ)
abbrev inFlag (z : (rightMaps k (obj f) T) _⦋n⦌) :=
  ((rightIso k (obj f) T).hom.app (op ⦋n⦌) z).down

variable (z : (rightMaps k (obj f) T) _⦋n⦌)

theorem squareMap_arm :
    letI := mappingSimplicialCategory (A := A) k
    arm ((dualMap k T f).app _ z).left i = (inFlag k T f z).maps i ≫
      underlyingMap (push k T (π f)) := by
  letI := mappingSimplicialCategory (A := A) k
  let x := (flagsMap (coneMap k T f)).app (op ⦋n⦌) (inFlag k T f z)
  refine (realize_arm (Z := 0) (i := i) k T f x (noExtra k G T n)).trans ?_
  change ((inFlag k T f z).maps i ≫ coneMap k T f) ≫ pullback.fst _ _ = _
  rw [Category.assoc,coneMap_fst]

theorem squareMap_track :
    letI := mappingSimplicialCategory (A := A) k
    Span.track ((dualMap k T f).app _ z).left i =
      ((inFlag k T f z).maps i ▷ I) ≫ FiberCone.whisker k T f := by
  letI := mappingSimplicialCategory (A := A) k
  let x := (flagsMap (coneMap k T f)).app (op ⦋n⦌) (inFlag k T f z)
  refine (realize_left (Z := 0) (i := i) k T f x (noExtra k G T n)).trans ?_
  have h : movie k T f x i = ((inFlag k T f z).maps i ▷ I) ≫ FiberCone.whisker k T f := by
    change run ((((inFlag k T f z).maps i ≫ coneMap k T f) ≫ pullback.snd _ _) ≫
      incl (mappingModule k T G)) = _
    rw [Category.assoc,Category.assoc,run_pre,← Category.assoc,coneMap_run]
  rw [← h]
  apply NatTrans.ext
  funext s a
  exact add_zero (show (mappingModule k T G).obj s from (movie k T f x i).app s a)

theorem reflect_squareMap : squareMap k T f ≫ (reflect k T f 0).hom = dualMap k T f := by
  rw [squareMap,Category.assoc,Iso.inv_hom_id,Category.comp_id]

/-- Read both arms and both paths on every mixed flag. These determine
the original joined simplices by reflection and Span.side_ext. -/
theorem squareMap_pre (a : (leg i).obj t) (b : I.{u}.obj t) :
    letI := mappingSimplicialCategory (A := A) k
    let c := reflected k f
    let p := (squareMap k T f ≫ (reflect k T f 0).hom).app (op ⦋n⦌) z
    let y := ((inFlag k T f z).maps i).app t a
    (arm p.left i).app t a =
      (sHomComp T (obj f) F).app t (y,(arm c.left (first 0)).app t (direct t)) ∧
    (Span.track p.left i).app t (a,b) =
      (sHomComp T (obj f) G).app t
        (y,(Span.track c.left (first 0)).app t (direct t,b)) ∧
    (arm p.right i).app t a =
      (sHomComp T (obj f) (0 : CochainComplex A ℤ)).app t
        (y,(arm c.right (first 0)).app t (direct t)) ∧
    (Span.track p.right i).app t (a,b) =
      (sHomComp T (obj f) G).app t
        (y,(Span.track c.right (first 0)).app t (direct t,b)) := by
  letI := mappingSimplicialCategory (A := A) k
  rw [reflect_squareMap]
  intro c p y
  dsimp only [p,c]
  rw [squareMap_arm,square_arm,← postcomposition,squareMap_track,square_track]
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [arm_zero k T f _ (isZero_zero _)]
    exact (zero_comp_apply (G := 0) (Z := obj f) k T t y).symm
  let x := (flagsMap (coneMap k T f)).app (op ⦋n⦌) (inFlag k T f z)
  have hp : Span.track p.right i = zeroOn (mappingModule k T G) _ :=
    realize_right (Z := 0) (i := i) k T f x (noExtra k G T n)
  have hc : (Span.track c.right (first 0)).app t (direct t,b) =
      (0 : (mappingModule k (obj f) G).obj t) := by
    have e := track_end c.right (i := first 0) (direct t)
    exact e.trans (zero_comp_apply (G := G) (Z := 0) k (obj f) t _)
  rw [hp,hc]
  change 0 = composeSimplex k T (obj f) G (n := t.unop.len) 0 y
  rw [composeSimplex,TensorProduct.zero_tmul,map_zero]

omit [HasZeroObject (CochainComplex A ℤ)] in
private theorem identity_flag (t : SimplexCategoryᵒᵖ) :
    letI := mappingSimplicialCategory (A := A) k
    ((inFlag k (obj f) f (rightIdentity k (obj f))).maps (first 0)).app t
      (direct t) = unit (obj f) t := by
  letI := mappingSimplicialCategory (A := A) k
  let P := obj f
  let x : (enrichedMaps k P P) _⦋0⦌ := ULift.up ((vertexHomEquiv k P P).symm (𝟙 P))
  have e : intoRight k P P ≫ (rightIso k P P).hom =
      SSet.uliftFunctor.map (embed (underlying (mappingModule k P P))) := by
    change (_ ≫ (rightIso k P P).inv) ≫ _ = _
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rfl
  have he := congrArg ULift.down (congrFun (NatTrans.congr_app e (op ⦋0⦌)) x)
  unfold inFlag
  change ((show Family (underlying (mappingModule k P P)) 0 from
    ((intoRight k P P ≫ (rightIso k P P).hom).app (op ⦋0⦌) x).down).maps (first 0)).app t
      (direct t) = _
  rw [he]
  change (underlying (mappingModule k P P)).map (cut (i := first 0) (direct t)).op
    ((vertexHomEquiv k P P).symm (𝟙 P)) = _
  rw [← mappingUnitEquiv_vertex]
  have h := congrFun ((mappingUnitEquiv k P P (𝟙 P)).naturality
    (cut (i := first 0) (direct t)).op) PUnit.unit
  refine h.symm.trans ?_
  rw [mappingUnitEquiv_id]
  rfl

private theorem unique_direct (t : SimplexCategoryᵒᵖ) (a : (leg (first.{u} 0)).obj t) :
    a = direct t := by
  apply flags_ext
  intro r
  ext x
  obtain ⟨x⟩ := x
  refine iff_of_true ?_ (Set.mem_univ _)
  fin_cases x
  · exact (a.obj r).left
  exact (a.obj r).right

/-- The identity recovers the square in the original orientation. -/
theorem squareMap_identity :
    (squareMap k (obj f) f).app (op ⦋0⦌) (rightIdentity k (obj f)) = squarePoint k f := by
  letI := mappingSimplicialCategory (A := A) k
  apply ((reflect k (obj f) f 0).app (op ⦋0⦌)).toEquiv.injective
  have h (t : SimplexCategoryᵒᵖ) (b : I.{u}.obj t) :=
    squareMap_pre (i := first 0) k (obj f) f t (rightIdentity k (obj f)) (direct t) b
  simp only [identity_flag] at h
  have done {P : CochainComplex A ℤ} {t : SimplexCategoryᵒᵖ}
      (x : (sHom (obj f) P).obj t) :
      (sHomComp (obj f) (obj f) P).app t (unit _ t,x) = x :=
    congrFun (NatTrans.congr_app (e_id_comp SSet (obj f) _) t) x
  apply Span.Pair.ext <;> apply side_ext <;> intro i <;>
    obtain rfl : i = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _) <;> apply NatTrans.ext
  · funext t a
    rw [unique_direct t a]
    exact (h t (clock t 0)).1.trans (done _)
  · funext t a
    obtain ⟨a,b⟩ := a
    rw [unique_direct t a]
    exact (h t b).2.1.trans (done _)
  · funext t a
    rw [unique_direct t a]
    exact (h t (clock t 0)).2.2.1.trans (done _)
  funext t a
  obtain ⟨a,b⟩ := a
  rw [unique_direct t a]
  exact (h t b).2.2.2.trans (done _)

end GLCFoundations.FiberCone.Cospan
