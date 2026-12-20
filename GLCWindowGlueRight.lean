import GLCWindowGlueLimit
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.WindowGlue
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open Neighborhood (Window coneCondition)
open Overlap (view seen cut)
open SpaceBridge (Out)
variable {K S X P Y : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

open Matching (shrink)
variable {d : K ⟶ S} (b y : ConeData d 0)

/-- Both ends are restrictions of the very same global cones. -/
def localMaps : System K where
  obj i := Out (seen i.val b) (seen i.val y)
  res {i j} e := shrink b y (show i.val ≤ j.val from e)

def observe : Out b y ⟶ (localMaps b y).sections :=
  (localMaps b y).pack (fun i => cut i.val b y) (fun _ => rfl)

def forgetEnds (x : (localMaps b y).sections.obj t) : Family d (t.unop.len+1) where
  part i := (x.part i).val
  agree e := congrArg Subtype.val (x.agree e)

variable [SSet.Quasicategory K] (h : coneCondition K)

include h in
theorem reassemble (x : (localMaps b y).sections.obj t) :
    ∃ z : (Out b y).obj t, (observe b y).app t z = x := by
  let a := Family.glue h (forgetEnds b y x)
  have p (i : Window K) : (view d i.val).app (op ⦋t.unop.len+1⦌) a = (x.part i).val :=
    congrArg (fun f : Family d (t.unop.len+1) => f.part i) (read_glue h d (forgetEnds b y x))
  refine ⟨⟨a,?_,?_⟩,?_⟩
  · apply detect h d (n:=t.unop.len)
    intro i
    rw [FunctorToTypes.naturality,FunctorToTypes.naturality,p]
    exact (x.part i).property.1
  · apply detect h d (n:=0)
    intro i
    rw [FunctorToTypes.naturality,p]
    exact (x.part i).property.2
  exact System.Section.ext (funext fun i => Subtype.ext (p i))

include h in
theorem maps_bijective (t) : Function.Bijective ((observe b y).app t) := by
  refine ⟨?_,reassemble b y h⟩
  intro x z e
  apply Subtype.ext
  apply detect h d (n:=t.unop.len+1)
  intro i
  exact congrArg (fun f : (localMaps b y).sections.obj t => (f.part i).val) e

/-- The outgoing right mapping space is the strict inverse limit at
the specified pair of endpoints, including parameter reindexing. -/
def mapping : Out b y ≅ (localMaps b y).sections :=
  NatIso.ofComponents (fun t => (Equiv.ofBijective _ (maps_bijective b y h t)).toIso)
    (fun θ => (observe b y).naturality θ)

include h in
theorem map_limit (f : ∀ i : Window K, P ⟶ Out (seen i.val b) (seen i.val y))
    (e : ∀ {i j : Window K} (a : i ≤ j), f j ≫ (localMaps b y).res a = f i) :
    ∃! g : P ⟶ Out b y, ∀ i : Window K, g ≫ cut i.val b y = f i :=
  (localMaps b y).unique (observe b y) (maps_bijective b y h) f e

include h in
theorem initial_iff [SSet.Quasicategory S] :
    IsColimitVertex d b ↔ ∀ z : ConeData d 0, Reflection.contracts (localMaps b z).sections :=
  ⟨fun a z => Reflection.contracts_of_iso (mapping b z h).symm (a.2 z),
   fun e => ⟨Assembly.under_quasi d,fun z => Reflection.contracts_of_iso (mapping b z h) (e z)⟩⟩

end GLCFoundations.WindowGlue
