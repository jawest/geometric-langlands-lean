import GLCRepFinite
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Presentation
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule PathExtension EndpointPath
open Cocones.Assembly Transport
variable {k : Type u} [Field k] (X : Ch k) {A B : Ch k} {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
open CategoryTheory.Category
open Mapping (maps Space total leg erasedColimit erased compareMap)

variable (A : Ch k)
abbrev D := (stages X ⋙ maps A) ⋙ forgetToSSet k
abbrev unionSpace := underlying (total X A)
abbrev put (b : Finset (vectors X)) := underlyingMap (Mapping.leg X A b)
abbrev takeAt (b : Finset (vectors X)) :=
  underlyingMap (compareMap X A ≫ (maps A).map (Mapping.cut X b))

theorem put_take (b : Finset (vectors X)) : put X A b ≫ takeAt X A b = 𝟙 _ := by
  have h : Mapping.inc X b ≫ Mapping.cut X b = 𝟙 _ :=
    FieldStages.split _ (fieldBasisCofanIsColimit (basis X)) _
  have e : Mapping.leg X A b ≫ compareMap X A ≫ (maps A).map (Mapping.cut X b) = 𝟙 _ := by
    rw [← assoc,Mapping.compare_leg,← Functor.map_comp,h,CategoryTheory.Functor.map_id]
    rfl
  exact congrArg (fun m => underlyingMap m) e

theorem step {a b : Finset (vectors X)} (h : a ⟶ b) :
    (D X A).map h ≫ put X A b = put X A a :=
  (erased X A).w h

theorem supported (x : (unionSpace X A).obj t) :
    ∃ a, ∀ b, a ≤ b → (takeAt X A b ≫ put X A b).app t x = x := by
  obtain ⟨a,y,e⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj t) (erasedColimit X A)) x
  change (put X A a).app t y = x at e
  refine ⟨a,fun b h => ?_⟩
  rw [← e,← step X A (homOfLE h)]
  change (((D X A).map (homOfLE h) ≫ put X A b) ≫ takeAt X A b ≫ put X A b).app t y = _
  rw [assoc,← assoc (put X A b),put_take,id_comp]

theorem uniform {K : SSet.{u}} (fin : Finite (Σ m, K.nonDegenerate m))
    (f : K ⟶ unionSpace X A) :
    ∃ a, ∀ b, a ≤ b → f ≫ takeAt X A b ≫ put X A b = f := by
  choose c hc using fun z : Σ m, K.nonDegenerate m => supported X A (f.app _ z.2.val)
  letI := Fintype.ofFinite (Σ m, K.nonDegenerate m)
  refine ⟨Finset.univ.sup c,fun b h => ?_⟩
  apply NatTrans.ext
  funext t x
  obtain ⟨m,g,_,y,e⟩ := K.exists_nonDegenerate (n := t.unop.len) x
  let r := f ≫ takeAt X A b ≫ put X A b
  have l : r.app _ y.val = f.app _ y.val :=
    hc ⟨m,y⟩ b (le_trans (Finset.le_sup (f := c) (Finset.mem_univ _)) h)
  rw [e]
  exact (congrFun (r.naturality g.op) y.val).trans
    ((congrArg ((unionSpace X A).map g.op) l).trans (congrFun (f.naturality g.op) y.val).symm)

theorem flags_supported (z : Family (unionSpace X A) n) :
    ∃ b, (flagsMap (put X A b)).app (op ⦋n⦌)
      ((flagsMap (takeAt X A b)).app (op ⦋n⦌) z) = z := by
  choose c hc using fun i => uniform X A (finite_cube i) (z.maps i)
  refine ⟨Finset.univ.sup c,Family.ext ?_⟩
  funext i
  exact hc i _ (Finset.le_sup (f := c) (Finset.mem_univ i))

end GLCFoundations.FieldStages.Weights.Presentation
