import GLCReedyComparison
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
open CoherentNerve CochainComplex HomologicalComplex SimplicialModule
open scoped Classical ZeroObject
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ i, F i ⟶ F (i+1))
variable {A B C : Ch k} {i j : ℕ}
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)
open HomComplex SimplicialCategory MonoidalCategory PathExtension
open Mapping (Space)

open Cocones.Assembly
attribute [local instance] add
variable {X Y : SimplicialObject (Mod k)}

theorem split_covers (p : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ p = 𝟙 _)
    (h : ∀ n, IsIso (effect n p)) : Covers (underlyingMap p) := by
  let e := p ≫ s
  have he : e ≫ e = e := by unfold e; rw [assoc,← assoc s,hs,id_comp]
  have hi (n) : effect n e = 𝟙 _ := by
    apply (cancel_mono (effect n p)).mp
    rw [id_comp,effect_comp,show e ≫ p = p by unfold e;rw [assoc,hs,comp_id]]
  let j := kernel.ι e
  let r := kernel.lift e (𝟙 X - e) (by rw [Preadditive.sub_comp,id_comp,he,sub_self])
  have z : j ≫ p = 0 := by
    rw [← comp_id (j ≫ p),← hs,← assoc,assoc j p s]
    change (kernel.ι e ≫ e) ≫ p = _
    rw [kernel.condition,zero_comp]
  have proj (t) (y : Y.obj t) : (p.app t).hom ((s.app t).hom y) = y :=
    congrArg (fun g => ModuleCat.Hom.hom (NatTrans.app g t) y) hs
  refine ⟨fun y => ⟨(s.app _).hom y,proj _ y⟩,?_⟩
  intro n w y m
  obtain ⟨v,hv⟩ := shells (exact_kernel e he hi) (w.map (underlyingMap r))
  refine ⟨(j.app _).hom v + (s.app _).hom y,?_,?_⟩
  · intro i
    have a (B : SimplicialObject (Mod k)) (b : B ⟶ X) (x : B _⦋n+1⦌) :
        (X.δ i).hom ((b.app _).hom x) = (b.app _).hom ((B.δ i).hom x) :=
      congrArg (fun g => ModuleCat.Hom.hom g x) (b.naturality (SimplexCategory.δ i).op).symm
    have l : ((kernel e).δ i).hom v = (r.app _).hom (w.face i) := hv i
    have u : (Y.δ i).hom y = (p.app _).hom (w.face i) := m i
    change (X.δ i).hom ((j.app _).hom v + (s.app _).hom y) = _
    rw [map_add,a,a,l,u]
    change ((r ≫ j).app _).hom (w.face i) + (e.app _).hom (w.face i) = _
    rw [show r ≫ j = 𝟙 X - e from kernel.lift_ι _ _ _,NatTrans.app_sub,ModuleCat.hom_sub,
      LinearMap.sub_apply,sub_add_cancel]
    rfl
  change (p.app _).hom ((j.app _).hom v + (s.app _).hom y) = y
  rw [map_add,proj]
  exact (congrArg (fun g : kernel e ⟶ Y => (g.app (op ⦋n+1⦌)).hom v + (show Y _⦋n+1⦌ from y)) z).trans (zero_add _)

theorem lifts (A : Ch k) (i) : Covers ((augmented f A).app i) :=
  split_covers ((maps A).map (proj F i)) ((maps A).map (node F i))
    (by rw [← Functor.map_comp,show node F i ≫ proj F i = 𝟙 _ from biprod.inr_snd,
      (maps A).map_id]) (fun n => iso_proj n A i)

theorem lifting_property (A : Ch k) (i) {K L : SSet.{u}} (b : K ⟶ L) [Mono b] :
    HasLiftingProperty b ((augmented f A).app i) :=
  Ordinal.right_lifting (lifts f A i) b

end GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
