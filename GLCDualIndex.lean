import GLCAssembleTest

/-! # Simplex reversal on diagrams and the exact finite indexing hypothesis -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cones
open Right (arr)
open Span (reverse turn turn_comp turn_turn turn_id)
open Span.Under (RightInitial)
open Reflection (reverse_face reverse_quasi unreverse)
variable {m n p q : ℕ} {X Y K L S : SSet.{u}}

def revMap (f : X ⟶ Y) : reverse X ⟶ reverse Y where
  app t := f.app t
  naturality _ _ θ := f.naturality (turn (arr θ.unop)).op

def reversal : SSet.{u} ⥤ SSet.{u} where
  obj := reverse
  map := revMap

theorem double (f : X ⟶ Y) :
    revMap (revMap f) ≫ (unreverse Y).hom = (unreverse X).hom ≫ f := rfl

theorem turn_epi (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f] : Epi (turn f) := by
  apply SimplexCategory.epi_iff_surjective.mpr
  intro i
  obtain ⟨j,h⟩ := (SimplexCategory.epi_iff_surjective.mp (inferInstance : Epi f)) i.rev
  refine ⟨j.rev,?_⟩
  change (f.toOrderHom j.rev.rev).rev = i
  rw [Fin.rev_rev,h,Fin.rev_rev]

theorem degenerate_iff (x : X _⦋n⦌) :
    x ∈ (reverse X).degenerate n ↔ x ∈ X.degenerate n := by
  rw [SSet.mem_degenerate_iff,SSet.mem_degenerate_iff]
  constructor
  · rintro ⟨m,h,f,_,y,e⟩
    exact ⟨m,h,turn f,turn_epi f,y,e⟩
  rintro ⟨m,h,f,_,y,e⟩
  refine ⟨m,h,turn f,turn_epi f,y,?_⟩
  change X.map (turn (turn f)).op y = _
  rw [turn_turn]
  exact e

theorem nondegenerate_iff (x : X _⦋n⦌) :
    x ∈ (reverse X).nonDegenerate n ↔ x ∈ X.nonDegenerate n :=
  not_congr (degenerate_iff x)

def nondegenerateEquiv (K : SSet.{u}) :
    (Σ n, (reverse K).nonDegenerate n) ≃ (Σ n, K.nonDegenerate n) where
  toFun x := ⟨x.1,x.2.val,(nondegenerate_iff (X := K) x.2.val).mp x.2.property⟩
  invFun x := ⟨x.1,x.2.val,(nondegenerate_iff x.2.val).mpr x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_reverse (K : SSet.{u}) :
    Finite (Σ n, (reverse K).nonDegenerate n) ↔ Finite (Σ n, K.nonDegenerate n) :=
  Equiv.finite_iff (nondegenerateEquiv K)

theorem quasi_iso (e : X ≅ Y) [SSet.Quasicategory Y] : SSet.Quasicategory X := by
  apply SSet.quasicategory_of_filler
  intro n i a lo hi
  obtain ⟨z,h⟩ := (Span.Under.Fan.read (a ≫ e.hom)).fill lo hi
  refine ⟨e.inv.app _ z,fun j hj => ?_⟩
  exact (FunctorToTypes.naturality _ _ e.inv (SimplexCategory.δ j).op z).symm.trans
    ((congrArg (e.inv.app _) (h j hj)).trans
      (congrFun (NatTrans.congr_app e.hom_inv_id _) _))

theorem initial_of_iso (e : X ≅ Y) (x : X _⦋0⦌) (h : RightInitial (e.hom.app _ x)) :
    RightInitial x := by
  letI := h.1
  exact ⟨quasi_iso e,fun z => Reflection.contracts_of_iso
    (Reflection.mapsIso e (x := x) (y := z) rfl rfl) (h.2 _)⟩

theorem initial_iff (e : X ≅ Y) (x : X _⦋0⦌) :
    RightInitial x ↔ RightInitial (e.hom.app _ x) := by
  refine ⟨fun h => initial_of_iso e.symm _ ?_,initial_of_iso e _⟩
  exact (congrFun (NatTrans.congr_app e.hom_inv_id _) x).symm ▸ h

end GLCFoundations.CoherentNerve.Cones
