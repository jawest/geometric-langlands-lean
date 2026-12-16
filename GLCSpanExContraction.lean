import GLCSpanFiberContraction

/-! # Carry the contraction through the barycentric tests -/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}


open EndpointPath PathExtension

def stamp (b : ⦋n⦌ ⟶ ⦋1⦌) : Grid.{u,v} n ⟶ I.{max u v} where
  app s a := ULift.up (((sample ((embed I.{u}).app (op ⦋n⦌) (ULift.up b))).app s a).down.down)
  naturality j l θ := by
    funext a
    exact congrArg (fun z => ULift.up.{max u v} z.down.down)
      (congrFun ((sample.{u,v} ((embed I.{u}).app (op ⦋n⦌) (ULift.up b))).naturality θ) a)

theorem stamp_map (θ : ⦋m⦌ ⟶ ⦋n⦌) (b : ⦋n⦌ ⟶ ⦋1⦌) :
    stamp.{u,v} (θ ≫ b) = gridMap θ ≫ stamp b := by
  have e : (embed I.{u}).app (op ⦋m⦌) (ULift.up (θ ≫ b)) =
      Family.reindex θ ((embed I.{u}).app (op ⦋n⦌) (ULift.up b)) :=
    congrFun ((embed I.{u}).naturality θ.op) (ULift.up b)
  have h := congrArg (sample.{u,v} (n := m) (K := I.{u})) e
  rw [sample_reindex] at h
  apply NatTrans.ext
  funext t a
  exact congrArg (fun z => ULift.up.{max u v} z.down.down) (congrFun (NatTrans.congr_app h t) a)

variable {K : SSet.{max u v}}
private def zip (a : Grid.{u,v} n ⟶ K) (b : ⦋n⦌ ⟶ ⦋1⦌) : Grid.{u,v} n ⟶ K ⊗ I where
  app t x := (a.app t x,(stamp b).app t x)
  naturality j l θ := by
    funext x
    exact Prod.ext (congrFun (a.naturality θ) x) (congrFun ((stamp b).naturality θ) x)

def exHomotopy (h : K ⊗ I ⟶ K) : Ex.{u,v} K ⊗ I ⟶ Ex.{u,v} K where
  app t x := zip x.1 x.2.down ≫ h
  naturality j l θ := by
    funext x
    change zip (gridMap (arr θ.unop) ≫ x.1) (arr θ.unop ≫ x.2.down) ≫ h =
      gridMap (arr θ.unop) ≫ zip x.1 x.2.down ≫ h
    rw [← Category.assoc]
    apply congrArg (fun z => z ≫ h)
    apply NatTrans.ext
    funext t a
    exact Prod.ext rfl (congrFun (NatTrans.congr_app (stamp_map (arr θ.unop) x.2.down) t) a)

def exCenter (p : 𝟙_ SSet.{max u v} ⟶ K) : 𝟙_ SSet.{max u v} ⟶ Ex.{u,v} K where
  app _ _ := ChosenFiniteProducts.toUnit _ ≫ p
  naturality _ _ _ := rfl

theorem ex_start (p : 𝟙_ SSet.{max u v} ⟶ K) (h : K ⊗ I ⟶ K)
    (e : endpoint _ 0 ≫ h = ChosenFiniteProducts.toUnit _ ≫ p) :
    endpoint _ 0 ≫ exHomotopy.{u,v} h = ChosenFiniteProducts.toUnit _ ≫ exCenter p := by
  apply NatTrans.ext
  funext t a
  change (a ≫ endpoint _ 0) ≫ h = _
  rw [Category.assoc,e]
  rfl

theorem ex_end (h : K ⊗ I ⟶ K) (e : endpoint _ 1 ≫ h = 𝟙 _) :
    endpoint _ 1 ≫ exHomotopy.{u,v} h = 𝟙 _ := by
  apply NatTrans.ext
  funext t a
  change (a ≫ endpoint _ 1) ≫ h = _
  rw [Category.assoc,e,Category.comp_id]
  rfl

end GLCFoundations.CoherentNerve.Span.Under

open CategoryTheory.Limits HomologicalComplex CochainComplex
namespace GLCFoundations.ConeTrack
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule MappingFiber PathExtension EndpointPath
open scoped ZeroObject
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  (T : CochainComplex A ℤ) {F G : CochainComplex A ℤ} (f : F ⟶ G)
  [HasHomotopyCofiber f] [HasZeroObject (CochainComplex A ℤ)]
  (d : (fixedOpp k T f 0) _⦋0⦌) {n m : ℕ}


theorem comparisonTarget_contractible :
    let K := Ex.{u,max u v} (squareFiber k T f d)
    ∃ (p : 𝟙_ SSet.{max u v} ⟶ K) (H : K ⊗ I ⟶ K),
      endpoint _ 0 ≫ H = ChosenFiniteProducts.toUnit _ ≫ p ∧ endpoint _ 1 ≫ H = 𝟙 _ := by
  obtain ⟨p,h,e0,e1⟩ := squareFiber_contractible k T f d
  exact ⟨exCenter p,exHomotopy h,ex_start p h e0,ex_end h e1⟩

end GLCFoundations.ConeTrack
