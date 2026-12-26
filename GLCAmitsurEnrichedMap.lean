import GLCAmitsurEnrichedBundle

/-! Good truncation and inverse Dold–Kan preserve strict dg functors.
Read naturality through the boundary cycles and through every cut. -/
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

open ComplexShape HomologicalComplex
variable {k : Type u} [CommRing k] {X Y : Type v}
variable {C : DgModel.{u,u,v} k X} {D : DgModel.{u,u,v} k Y}
variable (P : DgModel.StrictFunctor C D) (E F G : X)

theorem read_natural {K L : CochainComplex (ModuleCat.{u} k) ℤ} (f : K ⟶ L) (n : ℕ) :
    (truncLE'Map f embeddingDownNat).f n ≫ read L n = read K n ≫ f.f (-(n:ℤ)) := by
  cases n with
  | zero =>
    rw [truncLE'Map_f_eq_cyclesMap f embeddingDownNat bd (i' := 0) rfl]
    change (_ ≫ _ ≫ _) ≫ (L.truncLE'XIsoCycles embeddingDownNat (i := 0) (i' := 0) rfl bd).hom ≫
      L.iCycles 0 = ((K.truncLE'XIsoCycles embeddingDownNat (i := 0) (i' := 0) rfl bd).hom ≫
        K.iCycles 0) ≫ f.f 0
    simp only [Category.assoc,Iso.inv_hom_id_assoc,cyclesMap_i]
  | succ n =>
    have h := embeddingDownNat.not_boundaryLE_prev (show (down ℕ).Rel (n+1) n from rfl)
    rw [truncLE'Map_f_eq f embeddingDownNat h (i' := -((n+1:ℕ):ℤ)) rfl]
    simp only [TruncatedHom.read,atSucc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

def send : space C E F ⟶ space D (P.obj E) (P.obj F) :=
  Abelian.DoldKan.Γ.map (truncLE'Map (P.map E F) embeddingDownNat)

theorem top_natural (n : ℕ) :
    (send P E F).app (op ⦋n⦌) ≫ topRead D (P.obj E) (P.obj F) n =
      topRead C E F n ≫ (P.map E F).f (-(n:ℤ)) := by
  have h : (normalizedMooreComplex _).map (send P E F) ≫ (iso D (P.obj E) (P.obj F)).hom =
      (iso C E F).hom ≫ truncLE'Map (P.map E F) embeddingDownNat :=
    (Abelian.DoldKan.equivalence (A := ModuleCat.{u} k)).counitIso.hom.naturality
      (truncLE'Map (P.map E F) embeddingDownNat)
  have e := congr_hom h n
  simp only [comp_f] at e
  rw [topRead,topRead,← Category.assoc,project_naturality,Category.assoc,
    ← Category.assoc _ _ (read _ n),e,Category.assoc,read_natural]
  simp only [Category.assoc]

theorem send_read {n : ℕ} (f : (space C E F) _⦋n⦌) :
    (topRead D (P.obj E) (P.obj F) n).hom (((send P E F).app (op ⦋n⦌)).hom f) =
      ((P.map E F).f (-(n:ℤ))).hom ((topRead C E F n).hom f) :=
  congrArg (fun z => ModuleCat.Hom.hom z f) (top_natural P E F n)

theorem send_simplex {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (f : (space C E F) _⦋n⦌) :
    ((space D (P.obj E) (P.obj F)).map θ.op).hom (((send P E F).app (op ⦋n⦌)).hom f) =
      ((send P E F).app (op ⦋m⦌)).hom (((space C E F).map θ.op).hom f) :=
  congrArg (fun z => ModuleCat.Hom.hom z f) ((send P E F).naturality θ.op).symm

theorem send_cut {n : ℕ} (f : (space C E F) _⦋n⦌) (g : (space C F G) _⦋n⦌) :
    (topRead D (P.obj E) (P.obj G) n).hom
        (((send P E G).app (op ⦋n⦌)).hom (multiply C E F G g f)) =
    (topRead D (P.obj E) (P.obj G) n).hom
        (multiply D (P.obj E) (P.obj F) (P.obj G)
          (((send P F G).app (op ⦋n⦌)).hom g) (((send P E F).app (op ⦋n⦌)).hom f)) := by
  rw [send_read,multiply_read,multiply_read,sumCuts,sumCuts,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [send_simplex,send_simplex,send_read,send_read,P.map_comp]

theorem send_id : simpId C E ≫ send P E E = simpId D (P.obj E) := by
  apply topRead_ext
  intro n r
  change (topRead D (P.obj E) (P.obj E) n).hom
      (((send P E E).app (op ⦋n⦌)).hom ((r : k) • identitySimplex C E n)) =
    (topRead D (P.obj E) (P.obj E) n).hom ((r : k) • identitySimplex D (P.obj E) n)
  rw [send_read,map_smul,map_smul,map_smul]
  cases n with
  | zero =>
    rw [read_identityZero,read_identityZero]
    exact congrArg (fun t => (r:k) • t) (P.map_id E)
  | succ n => rw [read_identitySucc,read_identitySucc,map_zero]

theorem send_comp :
    (enriched C).comp E F G ≫ send P E G =
      pointwiseMap _ _ (send P E F) (send P F G) ≫
        (enriched D).comp (P.obj E) (P.obj F) (P.obj G) := by
  apply topRead_ext
  intro n x
  rw [← LinearMap.comp_apply,← LinearMap.comp_apply]
  refine DFunLike.congr_fun ?_ x
  apply TensorProduct.ext'
  intro f g
  exact send_cut P E F G f g

def transport : @EnrichedFunctor (SimplicialObject (ModuleCat.{u} k)) _ _
    X (enriched C) Y (enriched D) :=
  @EnrichedFunctor.mk (SimplicialObject (ModuleCat.{u} k)) _ _ X (enriched C) Y (enriched D)
    P.obj (send P) (send_id P) (send_comp P)

end GLCAmitsurEnriched
