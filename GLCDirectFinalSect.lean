import GLCDirectFinalChart
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
universe u
namespace GLCFoundations.DirectFinal
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly
open CoherentNerve.Span (reverse clock)
open EndpointPath (I hold)
open PathExtension (endpoint)
open FiniteSubcomplex.Envelope
open FilteredField
variable {K S T E : SSet.{u+1}} {A : T.Subcomplex} {B U V W : K.Subcomplex}
  {p : E ⟶ K} {t s : SimplexCategoryᵒᵖ}
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] (f : P →o Q)

variable (r : ∀ {i j}, f i ≤ f j → i ≤ j)
include r in
theorem injective (t) : Function.Injective ((index f).app t) := by
  intro x y e
  refine ULift.ext _ _ (ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _))
  have a : f (x.down.obj i) = f (y.down.obj i) :=
    congrArg (fun z : (shape Q).obj t => z.down.obj i) e
  exact le_antisymm (r a.le) (r a.ge)

def decode (r : ∀ {i j}, f i ≤ f j → i ≤ j)
    (x : (reverse (shape Q)).obj t) (h : x ∈ (old f).obj t) : (shape P).obj t :=
  ULift.up (show ComposableArrows P t.unop.len from {
    obj i := (h i).choose
    map {i j} l := homOfLE (r (by
      rw [(h i).choose_spec,(h j).choose_spec]
      exact leOfHom (x.down.map l))) })

theorem recover (x : (reverse (shape Q)).obj t) (h : x ∈ (old f).obj t) :
    (index f).app t (decode f r x h) = x :=
  ULift.ext _ _ (ComposableArrows.ext (fun i => (h i).choose_spec) (fun _ _ => Subsingleton.elim _ _))

variable [IsFiltered P] (h : ∀ q, ∃ i, q ≤ f i)
include r h in
theorem sections {p : E ⟶ shape Q} (hp : AfterFirst p) (a : shape P ⟶ E)
    (e : a ≫ p = index f) :
    ∃ b : shape Q ⟶ E, index f ≫ b = a ∧ b ≫ p = 𝟙 _ := by
  let R := reverse (shape Q)
  let F := (⊤ : R.Subcomplex)
  let A := (⊥ : (𝟙_ SSet.{u+1}).Subcomplex)
  let w : Rim (Cones.revMap p) (old f) F A := {
    val := fun {t} x _ _ i => a.app t (decode f r x (i.resolve_right (fun z => z)))
    nat := by
      intro t s φ x _ _ i
      have j : x ∈ (old f).obj t := i.resolve_right (fun z => z)
      refine Eq.trans ?_ (congrFun (a.naturality (Span.turn (Right.arr φ.unop)).op) (decode f r x j))
      apply congrArg (a.app s)
      apply injective f r
      exact (recover f r _ _).trans ((congrArg (R.map φ) (recover f r x j)).symm.trans
        (congrFun ((index f).naturality (Span.turn (Right.arr φ.unop)).op) _).symm)
    lies := fun {t} x _ _ i => (congrFun (NatTrans.congr_app e t) _).trans
      (recover f r x (i.resolve_right (fun z => z))) }
  obtain ⟨u⟩ := full f h (left_of_before (flip hp)) w
  let L : R ⟶ reverse E := {
    app t x := u.val x trivial PUnit.unit
    naturality _ _ φ := funext fun x => u.nat φ x trivial PUnit.unit }
  let b := (Reflection.unreverse (shape Q)).inv ≫ Cones.revMap L ≫ (Reflection.unreverse E).hom
  refine ⟨b,?_,NatTrans.ext (funext fun t => funext fun x => u.lies x trivial PUnit.unit)⟩
  apply NatTrans.ext
  funext t z
  have l : (index f).app t z ∈ (old f).obj t := fun i => ⟨z.down.obj i,rfl⟩
  exact (u.fixed _ trivial PUnit.unit (.inl l)).trans
    (congrArg (a.app t) (injective f r t (recover f r _ l)))

end GLCFoundations.DirectFinal
