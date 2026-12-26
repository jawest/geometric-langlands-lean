import GLCAmitsurUnitMotion
import GLCAmitsurProdTest

/-! A visible signed difference between two faces, on an actual pair
of word simplices. The earlier arrow is minus the induced identity. -/
open CategoryTheory MonoidalCategory Simplicial Opposite HomologicalComplex ComplexShape
open CategoryTheory.Limits
open CategoryTheory.Abelian.DoldKan (N)
open GLCAmitsurUnit GLCAmitsurProdTest GLCFoundations GLCAmitsurProd GLCAmitsurDG
open GLCAmitsurLong GLCAmitsurRoof GLCAmitsurWord CochainComplex.HomComplex
open GLCFoundations.AlexanderWhitney (totalTensor summand includeN project_naturality includeN_project)
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000
namespace GLCAmitsurUnitTest
attribute [local instance] disk middle last

theorem detects {X : ZCh ℚ} (f : X ⟶ X)
    (h : ((DK ℚ).map f).app (op ⦋1⦌) = 𝟙 _) : f.f (-1) = 𝟙 _ := by
  let W := (DK ℚ).obj X
  let r : W ⟶ W := (DK ℚ).map f
  have u : (N.map r).f 1 = 𝟙 _ := by
    have t : r.app (op ⦋1⦌) ≫ AlexanderWhitney.project W 1 =
        AlexanderWhitney.project W 1 ≫ (N.map r).f 1 := project_naturality W r 1
    rw [show r.app (op ⦋1⦌) = 𝟙 _ from h,Category.id_comp] at t
    have b := congrArg (fun v => includeN W 1 ≫ v) t
    dsimp only at b
    rw [← Category.assoc,includeN_project,Category.id_comp] at b
    exact b.symm
  let c := (Abelian.DoldKan.equivalence (A := ModuleCat.{0} ℚ)).counitIso
  let K := X.truncLE' embeddingDownNat
  let v := truncLE'Map f embeddingDownNat
  have e : N.map r ≫ (c.app K).hom = (c.app K).hom ≫ v := c.hom.naturality v
  have w := HomologicalComplex.congr_hom e 1
  rw [comp_f,comp_f,u,Category.id_comp] at w
  have z : (truncLE'Map f embeddingDownNat).f 1 = 𝟙 _ := by
    erw [← cancel_epi ((c.app K).hom.f 1),Category.comp_id]
    exact w.symm
  have interior : ¬ embeddingDownNat.BoundaryLE 1 :=
    embeddingDownNat.not_boundaryLE_prev (show (down ℕ).Rel 1 0 from rfl)
  rw [truncLE'Map_f_eq _ _ interior (show embeddingDownNat.f 1 = -1 from rfl)] at z
  let i := X.truncLE'XIso embeddingDownNat (show embeddingDownNat.f 1 = -1 from rfl) interior
  rw [← cancel_epi i.hom,← cancel_mono i.inv,Category.assoc,Category.comp_id,Iso.hom_inv_id]
  exact z


theorem visible_sign : matrix signedValue ≠ 0 := by
  intro z
  have h : signedValue.v 1 0 (by decide) = 0 := (entry signedValue 1 0 (by decide)).symm.trans
    (congrArg (fun x : Mat E G (-1) => x.val 1 0) z)
  have ht := minus_one
  rw [h,zero_comp,comp_zero] at ht
  change (0 : ℚ) = -1 at ht
  norm_num at ht

theorem moves_edge : ∃ x : (simplicialWord E G ℚ) _⦋1⦌, (residual E G ε).app _ x ≠ x := by
  by_contra! bad
  have h : (GLCAmitsurDG.project E G ε ≫ embed E G ℚ).app (op ⦋1⦌) = 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.ext bad)
  let x := matrix signedValue
  rw [GLCAmitsurDG.project,embed,← CategoryTheory.Functor.map_comp] at h
  have t := detects _ h
  apply survives ε rfl x visible_sign
  have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom t) (hidden ℚ x)
  rw [GLCAmitsurDG.back,comp_f,comp_f] at e
  letI := read_iso E G
  change ((forward E G ℚ).f (-1)).hom (((inv (GLCAmitsurDG.read E G)).f (-1)).hom
    (((projection (portion E) (portion G) ε).f (-1)).hom (hidden ℚ x))) = hidden ℚ x at e
  rw [lost,map_zero,map_zero] at e
  exact e.symm


abbrev K := mappingChainObj ℚ F G
abbrev L := mappingChainObj ℚ E F
abbrev payload := mappingOne ℚ F G g ⊗ₜ[ℚ] mappingOne ℚ E F f
abbrev s₁ := summand K L (show 1+1=2 from rfl)

def z : (N.obj (dg E G)).X 2 :=
  (s₁ ≫ (mappingChainsComp ℚ E F G).f 2 ≫ (mappingChainIso ℚ E G).inv.f 2).hom payload

theorem read_z :
    ((mappingChainIso ℚ E G).hom.f 1 ≫ TruncatedHom.read (linearHomComplex ℚ E G) 1).hom
      (((N.obj (dg E G)).d 2 1).hom z) = signedValue := by
  unfold signedValue
  dsimp only
  rw [product_strict E F G ε rfl]
  have u := (mappingChainIso ℚ E G).inv.comm 2 1
  have e : s₁ ≫ (mappingChainsComp ℚ E F G).f 2 ≫ (mappingChainIso ℚ E G).inv.f 2 ≫
        ((N.obj (dg E G)).d 2 1) ≫ (mappingChainIso ℚ E G).hom.f 1 ≫
          TruncatedHom.read (linearHomComplex ℚ E G) 1 =
      s₁ ≫ (totalTensor K L).d 2 1 ≫ (mappingChainsComp ℚ E F G).f 1 ≫
        TruncatedHom.read (linearHomComplex ℚ E G) 1 := by
    have a : (mappingChainIso ℚ E G).inv.f 1 ≫ (mappingChainIso ℚ E G).hom.f 1 = 𝟙 _ :=
      HomologicalComplex.congr_hom (mappingChainIso ℚ E G).inv_hom_id 1
    erw [← Category.assoc ((mappingChainIso ℚ E G).inv.f 2),u,
      Category.assoc _ ((mappingChainIso ℚ E G).inv.f 1),
      ← Category.assoc ((mappingChainIso ℚ E G).inv.f 1),a,Category.id_comp,
      ← Category.assoc ((mappingChainsComp ℚ E F G).f 2),(mappingChainsComp ℚ E F G).comm,Category.assoc]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) payload

abbrev d := op ⦋1⦌
abbrev earlier := -((unit E ℚ).app d).hom (1:ℚ)
theorem action (y : (simplicialWord E G ℚ) _⦋1⦌) :
    extract E G ε ((times ε E E G).app d (y,earlier)) = -extract E G ε y := by
  change extract E G ε (((GLCAmitsurProd.compose E E G ε).app d).hom (y ⊗ₜ[ℚ] earlier)) = _
  unfold earlier extract
  rw [TensorProduct.tmul_neg,map_neg,map_neg]
  change -extract E G ε (((rightAction E G ε).app d).hom y) = _
  rw [right E G ε rfl]
  exact congrArg Neg.neg (extract_inject E G ε rfl _)

/-- The prescribed 01 and 12 paths actually differ. Read the 12 minus 01
difference since the earlier arrow has scalar -1. -/
theorem signed_triangle : ∃ (H : PathOn (simplicialWord E G ℚ))
    (K : PathOn (simplicialWord E E ℚ)) (y : (simplicialWord E G ℚ) _⦋1⦌),
    Law ε H ∧ Law ε K ∧
    let D := tile ε H K
    let a := GLCAmitsurUnit.eval D d (y,earlier) ((side 2).app d GLCAmitsurUnit.one)
    let b := GLCAmitsurUnit.eval D d (y,earlier) ((side 0).app d GLCAmitsurUnit.one)
    let v : Cochain E G (-1) := (simplexRead ℚ E G 1).hom (extract E G ε b - extract E G ε a)
    a ≠ b ∧ (e₀.inv ≫ v.v 1 0 (by decide) ≫ t.hom).hom (1:ℚ) = -1 := by
  obtain ⟨H,h⟩ := prescribed ε rfl E G
  obtain ⟨P,l⟩ := prescribed ε rfl E E
  obtain ⟨y,hy⟩ := moves_edge
  let J := perturb ε z H
  have j : Law ε J := perturb_law ε rfl z H h
  refine ⟨J,P,y,j,l,?_⟩
  intro D a b v
  have r := faces ε rfl J P j l d y earlier GLCAmitsurUnit.one
  have e : extract E G ε b - extract E G ε a = atI (move ε z) d y GLCAmitsurUnit.one := by
    unfold a b D
    rw [r.1,r.2.2,action,action,neg_sub_neg]
    exact perturb_extract ε rfl z H y
  have c : v = signedValue := by
    unfold v
    rw [e]
    change ((mappingChainIso ℚ E G).hom.f 1 ≫ TruncatedHom.read (linearHomComplex ℚ E G) 1).hom
      ((AlexanderWhitney.project (dg E G) 1).hom (atI (move ε z) d y GLCAmitsurUnit.one)) = _
    rw [move_one ε z y hy]
    exact read_z
  refine ⟨?_,by rw [c]; exact minus_one⟩
  intro bad
  unfold v at c
  rw [bad,sub_self,map_zero] at c
  have ht := minus_one
  rw [← c,Cochain.zero_v,zero_comp,comp_zero] at ht
  change (0 : ℚ) = -1 at ht
  norm_num at ht

end GLCAmitsurUnitTest
