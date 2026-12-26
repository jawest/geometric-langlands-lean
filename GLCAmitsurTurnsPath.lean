import GLCDoldKanLoopNatural
import GLCAmitsurRefineIso

/-! The actual map on zero-based paths detects precisely the comparison on degree −1 cohomology. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
open GLCAmitsurWindow GLCAmitsurLong GLCAmitsurLoop GLCDoldKanLoop Simplicial
open CategoryTheory.Abelian.DoldKan (N)
namespace GLCAmitsurTurns
variable {A : Type u} [CommRing A]
variable {X Y U V : ZCh A}

variable {P Q : SimplicialObject (ModuleCat.{u} A)}

theorem loop_iff (g : P ⟶ Q) :
    Function.Bijective (piMap g) ↔ IsIso (homologyMap (N.map g) 1) := by
  let m := homologyMap (N.map g) 1
  let e (Z : SimplicialObject (ModuleCat.{u} A)) :
      piOne Z ≃ (N.obj Z).homology 1 :=
    (piHomology Z).toEquiv.trans Multiplicative.toAdd
  have n (p : piOne P) : e Q (piMap g p) = m (e P p) := naturality g p
  constructor
  · intro h
    have h' : Function.Bijective m := by
      have t : (fun x => m x) = e Q ∘ piMap g ∘ (e P).symm := by
        funext x
        rw [Function.comp_apply,Function.comp_apply,n,Equiv.apply_symm_apply]
      rw [show (⇑m) = _ from t]
      exact (e Q).bijective.comp (h.comp (e P).symm.bijective)
    haveI : Mono m := (ModuleCat.mono_iff_injective _).mpr h'.1
    haveI : Epi m := (ModuleCat.epi_iff_surjective _).mpr h'.2
    exact isIso_of_mono_of_epi m
  · intro h
    have t : (⇑(piMap g)) = (e Q).symm ∘ m ∘ e P := by
      funext x
      rw [Function.comp_apply,Function.comp_apply,← n,Equiv.symm_apply_apply]
    rw [t]
    have hm : Function.Bijective m := ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
      (ModuleCat.epi_iff_surjective _).mp inferInstance⟩
    exact (e Q).symm.bijective.comp (hm.comp (e P).bijective)

theorem norm_iff (f : X ⟶ Y) :
    IsIso (homologyMap (N.map ((DK A).map f)) 1) ↔ QuasiIsoAt f (-1) := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := normal_map f 1
  change homologyMap (N.map ((DK A).map f)) 1 ≫ (normal Y 1).hom =
    (normal X 1).hom ≫ homologyMap f (-1) at h
  constructor
  · intro t
    haveI : IsIso ((normal X 1).hom ≫ homologyMap f (-1)) := by rw [← h]; infer_instance
    exact IsIso.of_isIso_comp_left (normal X 1).hom _
  · intro t
    haveI : IsIso (homologyMap (N.map ((DK A).map f)) 1 ≫ (normal Y 1).hom) := by
      rw [h]; infer_instance
    exact IsIso.of_isIso_comp_right _ (normal Y 1).hom

theorem path_iff (f : X ⟶ Y) :
    Function.Bijective (piMap ((DK A).map f)) ↔ QuasiIsoAt f (-1) :=
  (loop_iff _).trans (norm_iff f)

/-- The comparison is induced by the functor on edge paths, based using
the equality of the two zero vertices. -/
def pathsIso (f : X ⟶ Y) (hf : QuasiIsoAt f (-1)) :
    piOne ((DK A).obj X) ≃* piOne ((DK A).obj Y) :=
  MulEquiv.ofBijective _ ((path_iff f).mpr hf)

theorem on_edge (f : X ⟶ Y) (hf : QuasiIsoAt f (-1)) (x : basedEdges ((DK A).obj X)) :
    pathsIso f hf (turn _ x) = turn _ (mapBasedEdge _ ((DK A).map f) x) :=
  piMap_turn _ x

/-- The actual triangle boundary condition, including the long edge. -/
def fills (P : SimplicialObject (ModuleCat.{u} A)) (x y z : basedEdges P) : Prop :=
  ∃ t : P _⦋2⦌, D P 2 t = x.val ∧ D P 0 t = y.val ∧ D P 1 t = z.val

theorem reflect (g : P ⟶ Q) (h : Function.Injective (piMap g)) (x y z : basedEdges P) :
    fills Q (mapBasedEdge P g x) (mapBasedEdge P g y) (mapBasedEdge P g z) ↔ fills P x y z := by
  unfold fills
  rw [triangle_iff,triangle_iff,← piMap_turn,← piMap_turn,← piMap_turn,← map_mul,h.eq_iff]

theorem represent (g : P ⟶ Q) (h : Function.Surjective (piMap g)) (y : basedEdges Q) :
    ∃ x : basedEdges P, ∃ t : Q _⦋2⦌,
      D Q 0 t = (mapBasedEdge P g x).val ∧ D Q 1 t = y.val ∧ D Q 2 t = 0 := by
  obtain ⟨p,hp⟩ := h (turn Q y)
  obtain ⟨x,rfl⟩ := turn_surjective P p
  rw [piMap_turn,turn_eq] at hp
  exact ⟨x,(edgeClass_eq_iff_triangle Q _ _).mp hp⟩

end GLCAmitsurTurns
