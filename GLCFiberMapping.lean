import GLCFiberCone
import GLCConeTrack

/-! # The simplicial mapping module of a fixed source into the shifted cone -/
open CategoryTheory CategoryTheory.Limits Preadditive HomologicalComplex Opposite Simplicial
open CochainComplex CochainComplex.HomComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FiberCone
open ConnectiveFiber
variable {A : Type v} [Category.{u} A] [Preadditive A]
  {F G : CochainComplex A ℤ} (f : F ⟶ G) [HasHomotopyCofiber f]

open TruncatedHom PathExtension SimplicialModule ConeTrack
variable (k : Type u) [Field k] [Linear k A] (K : CochainComplex A ℤ)
local notation "P" => postcompose (R := k) (F := K) f
local notation "B" => linearHomComplex k K G
local notation "Γ" => Abelian.DoldKan.Γ
local notation "N" => Abelian.DoldKan.N

abbrev push (a : F ⟶ G) : mappingModule k K F ⟶ mappingModule k K G :=
  (simplicialMapping k).map ((𝟙 K).op,a)

theorem push_eq (a : F ⟶ G) : push k K a =
    (Γ).map (tr.map (postcompose (R := k) (F := K) a)) := by
  change (Γ).map (tr.map (precompose (𝟙 K) ≫ postcompose (R := k) a)) = _
  rw [precompose_id,Category.id_comp]

def simplicialIso : mappingModule k K (obj f) ≅ (Γ).obj (fiber P) :=
  (Γ).mapIso (tr.mapIso (rawIso f k K))

theorem simplicial_projection : (simplicialIso f k K).hom ≫ (Γ).map (projection P) =
    push k K (π f) := by
  rw [push_eq]
  change (Γ).map (tr.map (rawIso f k K).hom) ≫ (Γ).map (tr.map (proj P)) = _
  rw [← (Γ).map_comp,← tr.map_comp,raw_projection]

def witness : mappingModule k K (obj f) ⟶ paths B :=
  (simplicialIso f k K).hom ≫ (Γ).map (toPath P)

theorem simplicial_pullback : IsPullback (push k K (π f)) (witness f k K) (push k K f)
    (EndpointPath.projection B) := by
  refine (gamma_pullback P).of_iso (simplicialIso f k K).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom,Category.comp_id,Iso.symm_hom,← simplicial_projection,Iso.inv_hom_id_assoc]
  · rw [Iso.refl_hom,Category.comp_id,Iso.symm_hom,witness,Iso.inv_hom_id_assoc]
  · rw [Iso.refl_hom,Category.comp_id,Iso.refl_hom,Category.id_comp,push_eq]
  · simp; rfl

theorem sset_pullback : IsPullback (underlyingMap (push k K (π f))) (underlyingMap (witness f k K))
    (underlyingMap (push k K f)) (underlyingMap (EndpointPath.projection B)) := by
  haveI : PreservesLimitsOfSize.{0,0} (forget (ModuleCat.{u} k)) :=
    ModuleCat.forget_preservesLimitsOfSize.{0,0,u,u}
  haveI : PreservesLimitsOfShape WalkingCospan (forget (ModuleCat.{u} k)) := inferInstance
  haveI := whiskeringRight_preservesLimitsOfShape (C := SimplexCategoryᵒᵖ)
    (J := WalkingCospan) (forget (ModuleCat.{u} k))
  exact IsPullback.map ((whiskeringRight _ _ _).obj (forget (ModuleCat.{u} k))) (simplicial_pullback f k K)

theorem witness_read {n : ℕ} (x : (mappingModule k K (obj f)) _⦋n⦌) :
    (read B (n+1)).hom ((slot B n).hom (((witness f k K).app (op ⦋n⦌)).hom x)) =
      ((simplexRead k K (obj f) n).hom x).comp (trace f) (by omega) := by
  let D := linearHomComplex k K (obj f)
  let a := tr.map (rawIso f k K).hom
  have e : (witness f k K).app (op ⦋n⦌) ≫ slot B n ≫ read B (n+1) =
      simplexRead k K (obj f) n ≫ (rawIso f k K).hom.f (-(n : ℤ)) ≫
        hcoord P (-(n : ℤ)) (-((n+1 : ℕ) : ℤ)) (by omega) := by
    change (((Γ).map a ≫ (Γ).map (toPath P)).app (op ⦋n⦌)) ≫
      (top (fiber (𝟙 B)) n ≫ path (𝟙 B) n) ≫ _ =
      (top (tr.obj D) n ≫ read D n) ≫ _ ≫ _
    rw [← (Γ).map_comp,Category.assoc,← Category.assoc,top_map,comp_f,
      Category.assoc,Category.assoc,← Category.assoc ((toPath P).f n),toPath_path,
      path_read]
    dsimp only [a,D]
    rw [← Category.assoc ((tr.map _).f n),read_map]
    simp only [Category.assoc]
  change ((witness f k K).app (op ⦋n⦌) ≫ slot B n ≫ read B (n+1)).hom x = _
  rw [e]
  exact raw_trace f k K _ _ _ _

end GLCFoundations.FiberCone
