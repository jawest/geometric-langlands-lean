import GLCFieldDgLocalization

/-!
# Chain homotopy invariance of linear mapping complexes

The full Hom complex preserves homotopy equivalences in each variable.
Over a field this applies to every quasi-isomorphism. The result concerns
actual complexes and their signed differentials, not just degree zero.
-/

open CategoryTheory CochainComplex.HomComplex
set_option warningAsError true

universe r v u

namespace GLCFoundations

section Linear
variable {A : Type u} [Category.{v} A] [Preadditive A]
variable {R : Type r} [Ring R] [Linear R A]
variable {E F G H : CochainComplex A ℤ}

private def postHomotopyComp (t : Cochain G H (-1)) (i j : ℤ) (h : j + 1 = i) :
    (linearHomComplex R F G).X i ⟶ (linearHomComplex R F H).X j :=
  ModuleCat.ofHom
    { toFun := fun z => z.comp t (by omega)
      map_add' := fun x y => Cochain.add_comp x y _ _
      map_smul' := fun r z => Cochain.smul_comp r z _ _ }

private def preHomotopyComp (t : Cochain E F (-1)) (i j : ℤ) (h : j + 1 = i) :
    (linearHomComplex R F G).X i ⟶ (linearHomComplex R E G).X j :=
  ModuleCat.ofHom
    { toFun := fun z => i.negOnePow • t.comp z (by omega)
      map_add' := fun x y => by rw [Cochain.comp_add, smul_add]
      map_smul' := fun r z => by rw [Cochain.comp_smul, smul_comm, RingHom.id_apply] }

/-- A chain homotopy in the target induces a chain homotopy by postcomposition. -/
def postcomposeHomotopy {f g : G ⟶ H} (h : Homotopy f g) :
    Homotopy (postcompose (R := R) (F := F) f) (postcompose g) where
  hom i j := if hij : j + 1 = i then postHomotopyComp (Cochain.ofHomotopy h) i j hij else 0
  zero i j hij := dif_neg hij
  comm i := by
    have hi : (ComplexShape.up ℤ).Rel i (i+1) := by simp
    have hj : (ComplexShape.up ℤ).Rel (i-1) i := by simp
    rw [dNext_eq _ hi, prevD_eq _ hj, dif_pos rfl, dif_pos (show i-1+1=i by omega)]
    ext z
    let t := Cochain.ofHomotopy h
    change z.comp (Cochain.ofHom f) (add_zero i) =
      (δ i (i+1) z).comp t (by omega) + δ (i-1) i (z.comp t (by omega)) +
        z.comp (Cochain.ofHom g) (add_zero i)
    have hl := δ_comp z t (show i + (-1) = i-1 by omega) (i+1) 0 i
      (by omega) rfl (by decide)
    rw [hl]
    dsimp only [t]
    rw [δ_ofHomotopy, Cochain.comp_sub]
    simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul]
    abel

/-- A chain homotopy in the source induces a signed chain homotopy by precomposition. -/
def precomposeHomotopy {f g : E ⟶ F} (h : Homotopy f g) :
    Homotopy (precompose (R := R) (G := G) f) (precompose g) where
  hom i j := if hij : j + 1 = i then preHomotopyComp (Cochain.ofHomotopy h) i j hij else 0
  zero i j hij := dif_neg hij
  comm i := by
    have hi : (ComplexShape.up ℤ).Rel i (i+1) := by simp
    have hj : (ComplexShape.up ℤ).Rel (i-1) i := by simp
    rw [dNext_eq _ hi, prevD_eq _ hj, dif_pos rfl, dif_pos (show i-1+1=i by omega)]
    ext z
    let t := Cochain.ofHomotopy h
    change (Cochain.ofHom f).comp z (zero_add i) =
      (i+1).negOnePow • t.comp (δ i (i+1) z) (by omega) +
        δ (i-1) i (i.negOnePow • t.comp z (by omega)) +
          (Cochain.ofHom g).comp z (zero_add i)
    have hl := δ_comp t z (show (-1) + i = i-1 by omega) 0 (i+1) i
      (by omega) (by decide) rfl
    rw [δ_units_smul, hl]
    dsimp only [t]
    rw [δ_ofHomotopy, Cochain.sub_comp]
    simp only [Int.negOnePow_succ, Units.neg_smul, smul_add, smul_smul,
      Int.units_mul_self, one_smul]
    abel

/-- The forward map on Hom complexes is the actual postcomposition map. -/
def postcomposeHomotopyEquiv (e : HomotopyEquiv G H) :
    HomotopyEquiv (linearHomComplex R F G) (linearHomComplex R F H) where
  hom := postcompose e.hom
  inv := postcompose e.inv
  homotopyHomInvId := by
    simpa only [postcompose_comp, postcompose_id] using
      postcomposeHomotopy (R := R) (F := F) e.homotopyHomInvId
  homotopyInvHomId := by
    simpa only [postcompose_comp, postcompose_id] using
      postcomposeHomotopy (R := R) (F := F) e.homotopyInvHomId

/-- The forward map is precomposition by the original equivalence, in reverse direction. -/
def precomposeHomotopyEquiv (e : HomotopyEquiv E F) :
    HomotopyEquiv (linearHomComplex R F G) (linearHomComplex R E G) where
  hom := precompose e.hom
  inv := precompose e.inv
  homotopyHomInvId := by
    simpa only [precompose_comp, precompose_id] using
      precomposeHomotopy (R := R) (G := G) e.homotopyInvHomId
  homotopyInvHomId := by
    simpa only [precompose_comp, precompose_id] using
      precomposeHomotopy (R := R) (G := G) e.homotopyHomInvId

end Linear

section Field
variable {k : Type u} [Field k]
private abbrev mappingFieldCochain (k : Type u) [Field k] := CochainComplex (ModuleCat.{u} k) ℤ
local notation "Ch" => mappingFieldCochain k

private theorem mappingHomotopyEquiv_quasiIso {C D : Ch} (e : HomotopyEquiv C D) :
    QuasiIso e.hom := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (e.toHomologyIso i).isIso_hom

/-- Postcomposition by any field quasi-isomorphism is a quasi-isomorphism of full Hom complexes. -/
theorem postcompose_field_quasiIso (E : Ch) {F G : Ch} (f : F ⟶ G) [QuasiIso f] :
    QuasiIso (postcompose (R := k) (F := E) f) :=
  mappingHomotopyEquiv_quasiIso (postcomposeHomotopyEquiv (fieldQuasiIsoHomotopyEquiv f))

/-- Precomposition by any field quasi-isomorphism is a quasi-isomorphism of full Hom complexes. -/
theorem precompose_field_quasiIso (G : Ch) {E F : Ch} (f : E ⟶ F) [QuasiIso f] :
    QuasiIso (precompose (R := k) (G := G) f) :=
  mappingHomotopyEquiv_quasiIso (precomposeHomotopyEquiv (fieldQuasiIsoHomotopyEquiv f))

/-- Simultaneous change of source and target by quasi-isomorphisms over a field. -/
theorem mapping_field_quasiIso {E F G H : Ch} (f : E ⟶ F) (g : G ⟶ H)
    [QuasiIso f] [QuasiIso g] :
    QuasiIso (precompose (R := k) (G := G) f ≫ postcompose g) := by
  letI := precompose_field_quasiIso G f
  letI := postcompose_field_quasiIso E g
  infer_instance

end Field
end GLCFoundations
