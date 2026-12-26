import GLCAmitsurEnrichedFunctor
import GLCAmitsurIntrinsicTest

/-! On the nonsplit Gaussian cover, compose two embedded 2-simplices
made from opposite degeneracies of odd cochains. Read the signed boundary. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
universe u v
namespace GLCAmitsurEnriched
open GLCAmitsurIntrinsic
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom


section
variable {k : Type u} [CommRing k] {X : Type v} (C : DgModel.{u,u,v} k X) (E F G H : X)


theorem two_cut (f : (C.hom E F).X (-1)) (g : (C.hom F G).X (-1)) :
    (topRead C E G 2).hom (multiply C E F G
      (((space C F G).σ 1).hom (edge C F G g))
      (((space C E F).σ 0).hom (edge C E F f))) =
      C.comp (show (-1:ℤ)+(-1) = -2 by decide) f g := by
  have e : (space C E F).σ (0 : Fin 2) ≫
      (space C E F).map (back (show 1+1 = 2 from rfl)).op = 𝟙 _ := by
    change (space C E F).map (SimplexCategory.σ (0 : Fin 2)).op ≫ _ = _
    rw [← CategoryTheory.Functor.map_comp,← op_comp,
      show back (show 1+1=2 from rfl) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by
        ext i; fin_cases i <;> rfl,
      op_id, CategoryTheory.Functor.map_id]
  have e' : (space C F G).σ (1 : Fin 2) ≫
      (space C F G).map (front (show 1+1 = 2 from rfl)).op = 𝟙 _ := by
    change (space C F G).map (SimplexCategory.σ (1 : Fin 2)).op ≫ _ = _
    rw [← CategoryTheory.Functor.map_comp,← op_comp,
      show front (show 1+1=2 from rfl) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by
        ext i; fin_cases i <;> rfl,
      op_id, CategoryTheory.Functor.map_id]
  have s : ((space C E F).map (back (show 1+1=2 from rfl)).op).hom
      (((space C E F).σ 0).hom (edge C E F f)) = edge C E F f :=
    congrArg (fun z => ModuleCat.Hom.hom z (edge C E F f)) e
  have t : ((space C F G).map (front (show 1+1=2 from rfl)).op).hom
      (((space C F G).σ 1).hom (edge C F G g)) = edge C F G g :=
    congrArg (fun z => ModuleCat.Hom.hom z (edge C F G g)) e'
  rw [multiply_read,sumCuts_left,sumCuts_left,sumCuts_zero,back_full,front_full,op_id,
      CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,ModuleCat.hom_id,
      ModuleCat.hom_id,LinearMap.id_apply,LinearMap.id_apply,topRead_degenerate,
      topRead_degenerate,map_zero,LinearMap.zero_apply,zero_add,map_zero,add_zero,
      s,t,read_edge,read_edge]
  rfl

end

open GLCAmitsurProdTest (E F G f g disk middle last e₀ t e₁ hg hf adjacent V)
open GLCAmitsurGaussian (B coeff coeff_one)
open GLCAmitsurDG (dg forward matrix entry)
open GLCAmitsurCupTest (readOne readOne_unit)
open GLCAmitsurWord GLCAmitsurCup GLCAmitsurRoof
open CochainComplex.HomComplex HomologicalComplex
attribute [local instance] disk middle last

abbrev X : Objects ℚ := ⟨E,disk⟩
abbrev Y : Objects ℚ := ⟨F,middle⟩
abbrev Z : Objects ℚ := ⟨G,last⟩

abbrev a : (dg E F) _⦋2⦌ :=
  ((dg E F).σ 0).hom (edge (source ℚ) X Y f)
abbrev b : (dg F G) _⦋2⦌ :=
  ((dg F G).σ 1).hom (edge (source ℚ) Y Z g)

def triangle : (GLCAmitsurLong.simplicialWord E G B) _⦋2⦌ :=
  ((wordComp B E F G).app (op ⦋2⦌)).hom
    ((((image B Y Z).app (op ⦋2⦌)).hom b) ⊗ₜ[ℚ] (((image B X Y).app (op ⦋2⦌)).hom a))

abbrev pair : Cochain E G (-2) := f.comp g (by decide)

theorem embedded_pair : (topRead (model ℚ B) E G 2).hom triangle =
    ((forward E G B).f (-2)).hom pair := by
  refine (send_cut (strictDG ℚ B) X Y Z a b).symm.trans ?_
  refine (send_read (strictDG ℚ B) X Z (multiply (source ℚ) X Y Z b a)).trans ?_
  exact congrArg ((forward E G B).f (-2)).hom (two_cut (source ℚ) X Y Z f g)

def measure (w : productPart B (portion E) (portion G) (-1)) : ℚ :=
  let v := readOne coeff (readRows w.val ⦋1⦌ ⦋1⦌ (.nil _))
  (e₀.inv ≫ v 1 0 ≫ t.hom).hom (1 : ℚ)

theorem measure_image (z : Cochain E G (-1)) :
    measure (((forward E G B).f (-1)).hom z) =
      (e₀.inv ≫ z.v 1 0 (by decide) ≫ t.hom).hom (1 : ℚ) := by
  change (e₀.inv ≫ readOne coeff (GLCAmitsurBarTwo.pre (GLCAmitsurBarVertical.unitAt B (portion E) ⦋1⦌)
    (liftV B (matrix z).val ⦋1⦌ ⦋1⦌ (.nil _))) 1 0 ≫ t.hom).hom (1 : ℚ) = _
  rw [liftV_nil,readOne_unit coeff coeff_one,entry z 1 0 (by decide)]
  rfl

def signed : ℚ :=
  measure (((GLCAmitsurLong.wordProduct E G B).d (-2) (-1)).hom
    ((topRead (model ℚ B) E G 2).hom triangle))

theorem signed_boundary : signed = -1 := by
  unfold signed
  rw [embedded_pair,← LinearMap.comp_apply,← ModuleCat.hom_comp,
    (forward E G B).comm,ModuleCat.hom_comp,LinearMap.comp_apply,measure_image]
  change (e₀.inv ≫ (δ (-2) (-1) pair).v 1 0 (by decide) ≫ t.hom).hom (1 : ℚ) = -1
  unfold pair
  rw [δ_v _ _ (by decide) _ 1 0 _ (-1) 2 (by decide) (by decide),
    Cochain.comp_v f g _ 2 1 0 (by decide) (by decide)]
  have hd : E.d 1 2 = e₀.hom ≫ 𝟙 V ≫ e₁.inv := double_d (𝟙 V) adjacent (by decide)
  have hz : G.d (-1) 0 = 0 := single_obj_d _ _ _ _ _
  rw [hg,hf,hd,hz,Limits.comp_zero,zero_add,Int.negOnePow_neg,Int.negOnePow_one,
    Units.neg_smul,one_smul]
  simp only [Preadditive.neg_comp,Preadditive.comp_neg,Category.assoc,
    Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.id_comp,Category.comp_id]
  rfl

theorem wrong_sign : signed ≠ 1 := by rw [signed_boundary]; norm_num

end GLCAmitsurEnriched
