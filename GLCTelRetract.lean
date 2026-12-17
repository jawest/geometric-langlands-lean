import GLCTelCocone

/-! The full cocone retraction induces retractions on right mapping spaces and carries contractions along them. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath
open scoped ZeroObject
variable {F : ℕ → Ch k} {f : ∀ j, F j ⟶ F (j+1)}
open CochainComplex HomologicalComplex

abbrev SpanSpace (f : ∀ j, F j ⟶ F (j+1)) := ConeTrack.spanUnder k (diff f)
abbrev CoconeSpace (f : ∀ j, F j ⟶ F (j+1)) := Cocones.under (sequence f)

def reduce (x : (SpanSpace f) _⦋n⦌) : ConeData (sequence f) n := knit (decode x).project

theorem reduce_joined (b : Pairing a (diff f)) : reduce b.joined = knit b.project := by
  rcases b with ⟨⟨v,h,e⟩,w,c⟩
  subst a
  rfl

def toSequence (f : ∀ j, F j ⟶ F (j+1)) : SpanSpace f ⟶ CoconeSpace f where
  app _ x := reduce x
  naturality s t θ := by
    funext x
    let v := decode (n := s.unop.len) x
    change reduce (v.pull (arr θ.unop)).joined = ConeData.pull (arr θ.unop) (knit v.project)
    rw [reduce_joined,Pairing.project_pull,knit_pull]

def toSpan (f : ∀ j, F j ⟶ F (j+1)) : CoconeSpace f ⟶ SpanSpace f where
  app _ x := (unpack x).embed.joined
  naturality s t θ := by
    funext x
    change (unpack (ConeData.pull (arr θ.unop) x)).embed.joined = _
    rw [unpack_pull,Train.embed_pull]
    rfl

theorem retraction (f : ∀ j, F j ⟶ F (j+1)) :
    toSpan f ≫ toSequence f = 𝟙 _ := by
  apply NatTrans.ext
  funext t x
  change reduce (unpack x).embed.joined = x
  rw [reduce_joined,Train.retract,knit_unpack]

theorem initial_of_retract {U V : SSet.{u}} (i : U ⟶ V) (r : V ⟶ U)
    (e : i ≫ r = 𝟙 _) (x : U _⦋0⦌) (hx : Under.RightInitial (i.app _ x))
    (q : SSet.Quasicategory U) : Under.RightInitial x := by
  refine ⟨q,fun y => ?_⟩
  let j := Reflection.onRight (x := x) (y := y) i rfl rfl
  let p := Reflection.onRight r (congrFun (NatTrans.congr_app e _) x)
    (congrFun (NatTrans.congr_app e _) y)
  have ep : j ≫ p = 𝟙 _ := by
    apply NatTrans.ext
    funext t z
    exact Subtype.ext (congrFun (NatTrans.congr_app e _) z.val)
  obtain ⟨c,H,h₀,h₁⟩ := hx.2 (i.app _ y)
  refine ⟨c ≫ p,(j ▷ I) ≫ H ≫ p,?_,?_⟩
  · rw [← Category.assoc,show endpoint _ 0 ≫ (j ▷ I) = j ≫ endpoint _ 0 from rfl,
      Category.assoc,← Category.assoc (endpoint _ _),h₀]
    rfl
  rw [← Category.assoc,show endpoint _ 1 ≫ (j ▷ I) = j ≫ endpoint _ 1 from rfl,
    Category.assoc,← Category.assoc (endpoint _ _),h₁,Category.id_comp,ep]

end GLCFoundations.FieldStages.Weights.Telescope
