import GLCApexGlueTransfer
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.ApexGlue
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides single)
open FilteredField.Windows (flat Batch)
open FilteredField.Wide (objAt tip leg_exists post readPost)
open Neighborhood (Window)
open ApexNet (Index)
variable {k : Type u} [Field k] {X Y A B T : Ch k} {K : SSet.{u+1}}
  {n : ℕ} {d : K ⟶ ambient k}

open MonoidalCategory PathExtension EndpointPath
open Assembly (constant point_map)
open SpaceBridge (Out)
variable {M N S : SSet.{u+1}}

/-- Lift a map from a contractible parameter through a left
fibration once a lift exists at each vertex. -/
theorem lift (p : N ⟶ S) (hp : Cylinder.Left p) (b : M ⟶ S)
    (h : Reflection.contracts M)
    (v : ∀ i : M _⦋0⦌, ∃ j, p.app _ j = b.app _ i) :
    ∃ f : M ⟶ N, f ≫ p = b := by
  obtain ⟨c,H,l,r⟩ := h
  let o : M _⦋0⦌ := c.app _ PUnit.unit
  obtain ⟨j,e⟩ := v o
  have u (t) (z : M.obj t) :
      p.app t ((constant M j).app t z) = (H ≫ b).app t (z,Span.clock t 0) := by
    have a : H.app t (z,Span.clock t 0) = c.app t PUnit.unit :=
      congrFun (NatTrans.congr_app l t) z
    have q : Cylinder.point o t = c.app t PUnit.unit :=
      (congrFun (c.naturality (SimplexCategory.const t.unop ⦋0⦌ 0).op) PUnit.unit).symm
    change p.app t (Cylinder.point j t) = b.app t (H.app t _)
    rw [point_map,e,← point_map,q,a]
  let g := ChosenFiniteProducts.toUnit ((⊥ : M.Subcomplex).toSSet ⊗ I) ≫
    constant (𝟙_ SSet) j
  obtain ⟨F,t,_,_⟩ := Cylinder.lift hp ⊥ (H ≫ b) (constant M j) g u
    (fun _ x => False.elim x.property) (fun _ x => False.elim x.property)
  exact ⟨endpoint M 1 ≫ F,by rw [assoc,t,← assoc,r,id_comp]⟩

theorem left {b y : ConeData d 0} {u v : (ambient k) _⦋0⦌}
    (s : b.tip = u) (t : y.tip = v) :
    Cylinder.Left (@Reflection.onRight (under d) (ambient k) b y u v (target d) s t) := by
  subst u v
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  intro n i a D e
  have sq : CommSq a (Λ[n+1,i.castSucc]).ι (Maps.act (target d) b y) D := ⟨e⟩
  haveI := Lifting.BeforeLast.right (Assembly.target_lifts d) b y i.castSucc
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

theorem vertex {b y : ConeData d 0} (l : ConeData d 1)
    (s : (under d).δ 1 l = b) (t : (under d).δ 0 l = y) :
    ∃ j : Out b y _⦋0⦌, j.val = l := by
  refine ⟨⟨l,?_,?_⟩,rfl⟩
  · change (under d).map (Right.initial 0).op l = (under d).map (down 0).op b
    rw [Lifting.initial_face,show down 0 = 𝟙 _ from by
      ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _,op_id,FunctorToTypes.map_id_apply]
    exact s
  change (under d).map (Right.tip 0).op l = y
  rw [show Right.tip 0 = SimplexCategory.δ 0 by ext i : 3;fin_cases i;rfl]
  exact t

end GLCFoundations.ApexGlue
