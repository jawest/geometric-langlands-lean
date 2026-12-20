import GLCNeighborhoodTest
import GLCViableUnion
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

/-- A system with actual restriction maps, indexed by the neighborhood
order. Its sections impose every comparable pair simultaneously. -/
structure System (K : SSet.{u+1}) where
  obj : Window K → SSet.{u+1}
  res : ∀ {i j}, i ≤ j → (obj j ⟶ obj i)

namespace System
variable (F : System K)

@[ext] structure Section (n : ℕ) where
  part : ∀ i, F.obj i _⦋n⦌
  agree : ∀ {i j} (e : i ≤ j), (F.res e).app _ (part j) = part i

def sections : SSet.{u+1} where
  obj t := Section F t.unop.len
  map {r t} θ x := ⟨fun i => (F.obj i).map θ (x.part i),
    fun {i j} e => (FunctorToTypes.naturality _ _ (F.res e) θ _).trans
      (congrArg ((F.obj i).map θ) (x.agree e))⟩
  map_id _ := by
    funext x
    exact Section.ext (funext fun i => FunctorToTypes.map_id_apply (F.obj i) _)
  map_comp θ ψ := by
    funext x
    exact Section.ext (funext fun i => FunctorToTypes.map_comp_apply (F.obj i) θ ψ _)

def proj (i : Window K) : F.sections ⟶ F.obj i where
  app _ x := x.part i
  naturality _ _ _ := rfl

def pack (f : ∀ i, X ⟶ F.obj i)
    (e : ∀ {i j} (a : i ≤ j), f j ≫ F.res a = f i) : X ⟶ F.sections where
  app t x := ⟨fun i => (f i).app t x,fun a => congrFun (NatTrans.congr_app (e a) t) x⟩
  naturality _ _ θ := by
    funext x
    exact Section.ext (funext fun i => congrFun ((f i).naturality θ) x)

theorem unique (c : P ⟶ F.sections) (hc : ∀ t, Function.Bijective (c.app t))
    (f : ∀ i, X ⟶ F.obj i)
    (e : ∀ {i j} (a : i ≤ j), f j ≫ F.res a = f i) :
    ∃! g : X ⟶ P, ∀ i, g ≫ c ≫ F.proj i = f i := by
  let b : P ≅ F.sections := NatIso.ofComponents
    (fun t => (Equiv.ofBijective _ (hc t)).toIso) (fun θ => c.naturality θ)
  have l (i) : (F.pack f e ≫ b.inv) ≫ c ≫ F.proj i = f i := by
    change (F.pack f e ≫ b.inv) ≫ b.hom ≫ F.proj i = f i
    rw [assoc,Iso.inv_hom_id_assoc]
    rfl
  refine ⟨_,l,fun g hg => ?_⟩
  apply NatTrans.ext
  funext t x
  apply (hc t).1
  exact Section.ext (funext fun i =>
    congrFun (NatTrans.congr_app ((hg i).trans (l i).symm) t) x)

end System

variable (d : K ⟶ S)

def localCones : System K where
  obj i := under (i.val.ι ≫ d)
  res {_ _} e := restrict (Neighborhood.inc e) rfl

abbrev Family (n : ℕ) := (localCones d).Section n

def read : under d ⟶ (localCones d).sections :=
  (localCones d).pack (fun i => view d i.val) (fun _ => rfl)

theorem read_proj (i : Window K) : read d ≫ (localCones d).proj i = view d i.val := rfl

end GLCFoundations.WindowGlue
