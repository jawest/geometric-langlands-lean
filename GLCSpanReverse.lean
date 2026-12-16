import GLCSpanSquare

/-! # A single cylinder for the reverse square composite

The pullback coordinate follows the checked homotopy over the restriction
to G. The remaining path follows its original value minus its contraction.
This avoids any choice of composition or reversal of simplicial homotopies.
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


variable (z : (fixedOpp k T f Z) _⦋n⦌) (θ : ⦋n⦌ ⟶ ⦋1⦌)

private theorem extra_ext {x y : Extra k T F n} (h : ∀ i, x.val i = y.val i) : x = y := by
  obtain ⟨a,_,_⟩ := x
  obtain ⟨b,_,_⟩ := y
  have e : a = b := funext h
  subst b
  rfl

def restore : Extra k T F n where
  val i := diff (mappingModule k F T)
    ((advance k T f z (SimplexCategory.const _ _ 0)).val i) ((advance k T f z θ).val i)
  compat i j t p a b :=
    congrArg₂ (fun r s : (mappingModule k F T).obj t => r-s)
      ((advance k T f z (SimplexCategory.const _ _ 0)).compat i j t p a b)
      ((advance k T f z θ).compat i j t p a b)
  finish i := by rw [pre_diff, Extra.finish,Extra.finish,diff_self]

theorem restore_pull (ψ : ⦋m⦌ ⟶ ⦋n⦌) (y : V.{u} m) :
    (restore k T f ((fixedOpp k T f Z).map ψ.op z) (ψ ≫ θ)).val y =
      (induced ψ ▷ I) ≫ (restore k T f z θ).val (act ψ y) := by
  have e : ψ ≫ SimplexCategory.const _ ⦋1⦌ 0 = SimplexCategory.const _ ⦋1⦌ 0 := rfl
  dsimp only [restore]
  rw [← e,advance_pull,advance_pull,pre_diff]

theorem restore_start :
    restore k T f z (SimplexCategory.const _ _ 0) = noExtra k T F n := by
  apply extra_ext
  intro i
  exact diff_self _ ((advance k T f z (SimplexCategory.const _ _ 0)).val i)

theorem restore_end :
    restore k T f z (SimplexCategory.const _ _ 1) =
      advance k T f z (SimplexCategory.const _ _ 0) := by
  apply extra_ext
  intro i
  dsimp only [restore]
  rw [advance_end]
  exact diff_zero _ _

open scoped ZeroObject
variable [HasHomotopyCofiber f] [HasZeroObject (CochainComplex A ℤ)]

def bridge : fixedOpp k T f 0 ⊗ I ⟶ rightFiber k T f :=
  (coconeComparison k T f 0 ▷ I) ≫ (rightReverse k T f).hom

theorem bridge_start :
    endpoint _ 0 ≫ bridge k T f = squareInverse k T f ≫ rightCocone k T f := by
  rw [bridge,← Category.assoc,show endpoint _ 0 ≫ (coconeComparison k T f 0 ▷ I) =
    coconeComparison k T f 0 ≫ endpoint _ 0 from rfl,Category.assoc,
    (rightReverse k T f).start,squareInverse,Category.assoc]

theorem bridge_end :
    endpoint _ 1 ≫ bridge k T f = coconeComparison k T f 0 := by
  rw [bridge,← Category.assoc,show endpoint _ 1 ≫ (coconeComparison k T f 0 ▷ I) =
    coconeComparison k T f 0 ≫ endpoint _ 1 from rfl,Category.assoc,
    (rightReverse k T f).finish,Category.comp_id]

def squareReverse : fixedOpp k T f 0 ⊗ I ⟶ fixedOpp k T f 0 where
  app s a := realizePair (n := s.unop.len) k T f ((bridge k T f).app s a).down
    (restore (Z := 0) k T f a.1 a.2.down) 0
  naturality r s ψ := by
    funext a
    let x : (fixedOpp k T f 0) _⦋r.unop.len⦌ := a.1
    let η := arr ψ.unop
    let y := ((bridge k T f).app r a).down
    have h : ((bridge k T f).app s ((fixedOpp k T f 0 ⊗ I).map ψ a)).down =
        Family.reindex η y := congrArg ULift.down (congrFun ((bridge k T f).naturality ψ) a)
    change realizePair k T f ((bridge k T f).app s ((fixedOpp k T f 0 ⊗ I).map ψ a)).down
        (restore k T f ((fixedOpp k T f 0).map η.op x) (η ≫ a.2.down)) 0 =
      (fixedOpp k T f 0).map η.op (realizePair k T f y (restore k T f x a.2.down) 0)
    rw [h]
    exact (realize_pull k T f y _ 0 η _ (restore_pull k T f x a.2.down η)).symm

theorem squareReverse_start :
    endpoint _ 0 ≫ squareReverse k T f = squareInverse k T f ≫ squareMap k T f := by
  rw [squareMap,← Category.assoc,← bridge_start]
  apply NatTrans.ext
  funext s x
  let y := ((bridge k T f).app s (x,clock s 0)).down
  change realizePair (n := s.unop.len) k T f y
    (restore (Z := 0) k T f x (SimplexCategory.const _ _ 0)) 0 =
    realizePair k T f y (noExtra k T F _) 0
  rw [restore_start]

theorem squareReverse_end :
    endpoint _ 1 ≫ squareReverse k T f = 𝟙 _ := by
  apply NatTrans.ext
  funext s x
  let a : (fixedOpp k T f 0) _⦋s.unop.len⦌ := x
  have e : ((bridge k T f).app s (x,clock s 1)).down = endpointFamily k T f a :=
    congrArg ULift.down (congrFun (NatTrans.congr_app (bridge_end k T f) s) x)
  change realizePair (n := s.unop.len) k T f ((bridge k T f).app s (x,clock s 1)).down
    (restore k T f a (SimplexCategory.const _ _ 1)) 0 = a
  rw [e,restore_end]
  exact deformPair_start k T f a (isZero_zero _)

theorem squareReverse_over :
    squareReverse k T f ≫ coconeComparison k T f 0 ≫ rightBase k T f =
      hold _ ≫ coconeComparison k T f 0 ≫ rightBase k T f := by
  have h : squareReverse k T f ≫ coconeComparison k T f 0 = bridge k T f := by
    apply NatTrans.ext
    funext s x
    apply ULift.ext
    exact endpoint_realize (n := s.unop.len) k T f _ _ 0
  rw [← Category.assoc,h,bridge,Category.assoc,(rightReverse k T f).over]
  rfl

/-- Homotopy equivalence to the opposite of the actual fixed-vertex
cocone fiber, over the right mapping space from G. -/
theorem square_equivalence :
    squareMap k T f ≫ squareInverse k T f = 𝟙 _ ∧
    endpoint _ 0 ≫ squareReverse k T f = squareInverse k T f ≫ squareMap k T f ∧
    endpoint _ 1 ≫ squareReverse k T f = 𝟙 _ ∧
    squareMap k T f ≫ coconeComparison k T f 0 ≫ rightBase k T f =
      rightRestrict k T (mappingCone.inr f) ∧
    squareReverse k T f ≫ coconeComparison k T f 0 ≫ rightBase k T f =
      hold _ ≫ coconeComparison k T f 0 ≫ rightBase k T f :=
  ⟨squareMap_inverse k T f,squareReverse_start k T f,squareReverse_end k T f,
    by rw [← Category.assoc,squareMap_comparison,right_base],squareReverse_over k T f⟩

def rightIdentity (P : CochainComplex A ℤ) : (rightMaps k P P) _⦋0⦌ :=
  (intoRight k P P).app (op ⦋0⦌) (ULift.up ((vertexHomEquiv k P P).symm (𝟙 P)))

omit [HasZeroObject (CochainComplex A ℤ)] in
private theorem identity_flag (t : SimplexCategoryᵒᵖ) :
    letI := mappingSimplicialCategory (A := A) k
    ((outFlag k (mappingCone f) f (rightIdentity k (mappingCone f))).maps (first 0)).app t
      (direct t) = unit (mappingCone f) t := by
  letI := mappingSimplicialCategory (A := A) k
  let P := mappingCone f
  let x : (enrichedMaps k P P) _⦋0⦌ := ULift.up ((vertexHomEquiv k P P).symm (𝟙 P))
  have e : intoRight k P P ≫ (rightIso k P P).hom =
      SSet.uliftFunctor.map (embed (underlying (mappingModule k P P))) := by
    change (_ ≫ (rightIso k P P).inv) ≫ _ = _
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rfl
  have he := congrArg ULift.down (congrFun (NatTrans.congr_app e (op ⦋0⦌)) x)
  unfold outFlag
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

/-- The identity of the cone yields precisely the original square
as a vertex, including both coherent triangles. -/
theorem squareMap_identity :
    (squareMap k (mappingCone f) f).app (op ⦋0⦌) (rightIdentity k (mappingCone f)) =
      squarePoint k f := by
  letI := mappingSimplicialCategory (A := A) k
  have e (t : SimplexCategoryᵒᵖ) (b : I.{u}.obj t) :=
    squareMap_post (i := first 0) k (mappingCone f) f t (rightIdentity k (mappingCone f))
      (direct t) b
  have h (t : SimplexCategoryᵒᵖ) (b : I.{u}.obj t) := e t b
  simp only [identity_flag] at h
  have done {P : CochainComplex A ℤ} {t : SimplexCategoryᵒᵖ}
      (x : (sHom P (mappingCone f)).obj t) :
      (sHomComp P (mappingCone f) (mappingCone f)).app t (x,unit _ t) = x :=
    congrFun (NatTrans.congr_app (e_comp_id SSet P _) t) x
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

end GLCFoundations.ConeTrack
