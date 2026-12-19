import GLCProbeDiagonal
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Probe
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open MonoidalCategory SpaceBridge
open CoherentNerve.Span (reverse clock)
open Cylinder (point route route_start route_end route_id advance fiber inside)
local notation "𝕀" => EndpointPath.I
variable {E B M : SSet.{u+1}} {p : E ⟶ B}

/-- With the same starting family, two choices of transport are homotopic
in the endpoint fiber. If one ends at a constant, the other extends over
every parameter enlargement with no change on the prescribed subcomplex. -/
theorem relative (hp : Cylinder.Left p) (a : B _⦋1⦌) (A : M.Subcomplex)
    (F G : (A : SSet) ⊗ 𝕀 ⟶ E)
    (hF : ∀ t x i, p.app t (F.app t (x,i)) = route a i)
    (hG : ∀ t x i, p.app t (G.app t (x,i)) = route a i)
    (e : ∀ t x, F.app t (x,Span.clock t 0) = G.app t (x,Span.clock t 0))
    (k : 𝟙_ SSet ⟶ (fiber p (B.δ 0 a) : SSet))
    (hk : ∀ t x, G.app t (x,Span.clock t 1) = (k.app t PUnit.unit).val) :
    ∃ H : M ⟶ (fiber p (B.δ 0 a) : SSet),
      ∀ t (x : A.obj t), (H.app t x.val).val = F.app t (x,Span.clock t 1) := by
  let f : (A : SSet) ⊗ 𝕀 ⟶ E := {
    app t x := G.app t (x.1,Span.clock t 0)
    naturality _ _ φ := funext fun x => congrFun (G.naturality φ) (x.1,Span.clock _ 0) }
  let g (j : Fin 2) := if j = 0 then G else F
  obtain ⟨W,h,w⟩ := Cylinder.square hp (Cylinder.along 𝕀 a) f g
    (fun t x _ => hG t x _) (by
      intro j t x i
      fin_cases j
      · exact hG t x i
      exact hF t x i) (by
      intro j t x
      fin_cases j
      · rfl
      exact e t x)
  let b : M ⊗ 𝕀 ⟶ B := Cylinder.along M (B.σ 0 (B.δ 0 a))
  have hb (t) (x : M.obj t) (i) : b.app t (x,i) = Cylinder.point (B.δ 0 a) t := route_id i
  let d := ChosenFiniteProducts.toUnit M ≫ k ≫ (fiber p (B.δ 0 a)).ι
  obtain ⟨H,r,_,s⟩ := Cylinder.lift hp A b d W
    (fun t x => (k.app t PUnit.unit).property.trans (hb t x _).symm)
    (fun t x i => (h t x i).trans ((route_end rfl).trans (hb t x.val i).symm))
    (fun t x => (w 0 t x).trans (hk t x))
  exact ⟨inside (PathExtension.endpoint _ 1 ≫ H) (fun t x =>
    (congrFun (NatTrans.congr_app r t) (x,Span.clock t 1)).trans (hb t x _)),
    fun t x => (s t x _).trans (w 1 t x)⟩

end GLCFoundations.FilteredField.Probe
