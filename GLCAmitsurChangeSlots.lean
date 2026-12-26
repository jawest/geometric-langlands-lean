import GLCAmitsurShiftNormalized
import GLCMappingHOne

/-! Source change before localization. A resolved map acts on the entire
simplicial word object, including the good truncation boundary. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open GLCAmitsurRoof GLCAmitsurShift GLCAmitsurWord
open DerivedCategory ComplexShape
attribute [local instance] HasDerivedCategory.standard
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurChange
variable {A : Type u} [CommRing A] {U V U' V' : ModuleCat.{u} A}
  {a : U ⟶ V} {b : U' ⟶ V'} (r : P a ⟶ P b) (T : ZCh A)

abbrev preStrict : strict b T ⟶ strict a T :=
  strictChange (restrict r) (𝟙 (portion T))

variable (B : Type u) [CommRing B] [Algebra A B]

abbrev preWords : wordProduct b T B ⟶ wordProduct a T B :=
  productChange (restrict r) (𝟙 (portion T)) B

def pre : simplicialWord b T B ⟶ simplicialWord a T B :=
  Abelian.DoldKan.Γ.map (truncLE'Map (preWords r T B) embeddingDownNat)

theorem pre_normalization (n : ℕ) :
    homologyMap (Abelian.DoldKan.N.map (pre r T B)) n ≫ (normalization a T B n).hom =
      (normalization b T B n).hom ≫ homologyMap (preWords r T B) (-(n:ℤ)) := by
  let p := truncLE'Map (preWords r T B) embeddingDownNat
  let e := (Abelian.DoldKan.equivalence (A := ModuleCat.{u} A)).counitIso
  have h : Abelian.DoldKan.N.map (pre r T B) ≫ (e.app _).hom = (e.app _).hom ≫ p :=
    e.hom.naturality p
  dsimp only [normalization, Iso.trans_hom, Functor.mapIso_hom]
  change homologyMap _ n ≫ homologyMap (e.app _).hom n ≫ _ =
    (homologyMap (e.app _).hom n ≫ _) ≫ _
  rw [← Category.assoc, ← homologyMap_comp, h, homologyMap_comp, Category.assoc,
    Category.assoc, GLCFoundations.goodTruncationHomologyIso_naturality]
  rfl

variable {B} (ε : B →ₗ[A] A)

abbrev toStrict (a : U ⟶ V) (T : ZCh A) (ε : B →ₗ[A] A) :
    (normalized a T B).homology 1 ⟶ (strict a T).homology (-1) :=
  (normalization a T B 1).hom ≫ homologyMap (projection (portion (P a)) (portion T) ε) (-1)

theorem pre_toStrict :
    homologyMap (Abelian.DoldKan.N.map (pre r T B)) 1 ≫ toStrict a T ε =
      toStrict b T ε ≫ homologyMap (preStrict r T) (-1) := by
  rw [toStrict, toStrict, ← Category.assoc, pre_normalization, Category.assoc, Category.assoc]
  congr 1
  change homologyMap _ (-1) ≫ _ = _
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (fun f => homologyMap f (-1))
    (projection_natural (restrict r) (𝟙 (portion T)) ε)

private theorem cast_subtype {M N : ModuleCat.{u} A} (g h : M ⟶ N) (e : g = h)
    (p : ModuleCat.of A (LinearMap.ker g.hom) = ModuleCat.of A (LinearMap.ker h.hom)) :
    eqToHom p ≫ ModuleCat.ofHom (LinearMap.ker h.hom).subtype =
      ModuleCat.ofHom (LinearMap.ker g.hom).subtype := by
  subst h
  exact Category.id_comp _

abbrev forgetCycle (a : U ⟶ V) (T : ZCh A) :
    (strict a T).homology (-1) ⟶ (strict a T).X (-1) :=
  (cycleIso a T).hom ≫ ModuleCat.ofHom (closed a T).subtype

theorem forgetCycle_π (a : U ⟶ V) :
    (strict a T).homologyπ (-1) ≫ forgetCycle a T = (strict a T).iCycles (-1) := by
  dsimp only [forgetCycle, cycleIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
  simp only [Category.assoc, isoHomologyπ_hom_inv_id_assoc]
  have e : ((strict a T).sc' (-2) (-1) 0).g =
      ModuleCat.ofHom (strictStep (portion (P a)) (portion T) (-1)) :=
    strict_d _ _ (-1)
  erw [cast_subtype _ _ e, ShortComplex.moduleCatCyclesIso_hom_subtype]
  exact cyclesIsoSc'_hom_iCycles _ _ _ _ _ _

theorem forgetCycle_natural :
    homologyMap (preStrict r T) (-1) ≫ forgetCycle a T =
      forgetCycle b T ≫ (preStrict r T).f (-1) := by
  rw [← cancel_epi ((strict b T).homologyπ (-1)), ← Category.assoc,
    homologyπ_naturality, Category.assoc, forgetCycle_π, ← Category.assoc, forgetCycle_π,
    cyclesMap_i]

abbrev readStrict (a : U ⟶ V) (T : ZCh A) (ε : B →ₗ[A] A) :=
  toStrict a T ε ≫ forgetCycle a T

theorem pre_read :
    homologyMap (Abelian.DoldKan.N.map (pre r T B)) 1 ≫ readStrict a T ε =
      readStrict b T ε ≫ (preStrict r T).f (-1) := by
  rw [readStrict, readStrict, ← Category.assoc, pre_toStrict,
    Category.assoc, forgetCycle_natural]
  simp only [toStrict, Category.assoc]

variable (hε : ε 1 = 1) (hT : IsZero (T.X (-1)))

theorem coordinate (a : U ⟶ V) (x : (normalized a T B).homology 1) :
    (liftSlot a T (firstSlots a T ε hε x)).f 1 =
      (show part a T (-1) from (readStrict a T ε).hom x).val 1 0 := by
  rw [lift_f]
  exact read_eq a T (show part a T (-1) from (readStrict a T ε).hom x)

include hT in
theorem lift_natural (x : (normalized b T B).homology 1) :
    liftSlot a T (firstSlots a T ε hε ((homologyMap (Abelian.DoldKan.N.map
      (pre r T B)) 1).hom x)) = r ≫ liftSlot b T (firstSlots b T ε hε x) := by
  apply from_double_hom_ext
  · exact (show IsZero ((shifted T).X 0) from hT).eq_of_tgt _ _
  · rw [HomologicalComplex.comp_f, coordinate, coordinate]
    have e := congrArg (fun m => ModuleCat.Hom.hom m x) (pre_read r T ε)
    change (readStrict a T ε).hom ((homologyMap (Abelian.DoldKan.N.map (pre r T B)) 1).hom x) = ((preStrict r T).f (-1)).hom ((readStrict b T ε).hom x) at e
    rw [e]
    let z : part b T (-1) := (readStrict b T ε).hom x
    change r.f 1 ≫ (z.val 1 0 ≫ 𝟙 _) = r.f 1 ≫ z.val 1 0
    rw [Category.comp_id]

end GLCAmitsurChange
