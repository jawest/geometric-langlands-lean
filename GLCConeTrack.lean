import GLCConeEndpoint

/-!
# The signed edge in the endpoint comparison

In the connective path object the track of a vertex has vanishing
degree-two homotopy coordinate. Its projected edge therefore reads as
minus the degree-one coordinate of the vertex. Subtraction in the
endpoint comparison cancels that sign.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology
open HomologicalComplex CochainComplex CochainComplex.HomComplex
set_option warningAsError true
noncomputable section
universe u v

namespace GLCFoundations.ConeTrack
open AlexanderWhitney PathExtension SimplicialModule ConnectiveFiber TruncatedHom
variable {k : Type u} [Field k]
local notation "Γ" => Abelian.DoldKan.Γ
local notation "N" => normalizedMooreComplex _

section

variable (D : ChainComplex (ModuleCat.{u} k) ℕ)

/-- Project a simplex to its chain coordinate. -/
def top (n : ℕ) : ((Γ).obj D) _⦋n⦌ ⟶ D.X n :=
  project ((Γ).obj D) n ≫ ((normalizationAdjunction k).counit.app D).f n

theorem top_map {E : ChainComplex (ModuleCat.{u} k) ℕ} (f : D ⟶ E) (n : ℕ) :
    ((Γ).map f).app (op ⦋n⦌) ≫ top E n = top D n ≫ f.f n := by
  have h : (N).map ((Γ).map f) ≫ (normalizationAdjunction k).counit.app E =
      (normalizationAdjunction k).counit.app D ≫ f :=
    (normalizationAdjunction k).counit.naturality f
  rw [top, ← Category.assoc, project_naturality, Category.assoc, ← comp_f, h, comp_f,
    top, Category.assoc]

theorem top_d :
    top D 1 ≫ D.d 1 0 =
      (((Γ).obj D).δ 0 - ((Γ).obj D).δ 1) ≫ top D 0 := by
  have h : AlternatingFaceMapComplex.objD ((Γ).obj D) 0 =
      ((Γ).obj D).δ 0 - ((Γ).obj D).δ 1 := by
    simp [AlternatingFaceMapComplex.objD, Fin.sum_univ_succ, sub_eq_add_neg]
  have e : ((normalizationAdjunction k).counit.app D).f 1 ≫ D.d 1 0 =
      (chains ((Γ).obj D)).d 1 0 ≫ ((normalizationAdjunction k).counit.app D).f 0 :=
    ((normalizationAdjunction k).counit.app D).comm 1 0
  rw [top, Category.assoc, e, ← Category.assoc, ← project_d, h, top, Category.assoc]

end

variable (B : CochainComplex (ModuleCat.{u} k) ℤ)

/-- Evaluate the signed path coordinate on the actual edge of the contraction. -/
theorem track_read (x : (paths B) _⦋0⦌) :
    (top (tr.obj B) 1).hom (((EndpointPath.projection B).app (op ⦋1⦌)).hom (track B x)) =
      -(slot B 0).hom x := by
  let D := fiber (𝟙 B)
  have h := path_succ (𝟙 B) 0
  rw [tr.map_id, Category.comp_id] at h
  have e : top D 1 ≫ (projection (𝟙 B)).f 1 =
      ((paths B).δ 0 - (paths B).δ 1) ≫ slot B 0 +
        slot B 1 ≫ (tr.obj B).d 2 1 := by
    rw [h, Preadditive.comp_add, ← Category.assoc, top_d, Category.assoc,
      ← Category.assoc (top D 1)]
    rfl
  change ((((Γ).map (projection (𝟙 B))).app (op ⦋1⦌) ≫ top (tr.obj B) 1)).hom (track B x) = _
  rw [top_map, e, ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_sub, LinearMap.sub_apply, (track_faces B x).1, (track_faces B x).2,
    ModuleCat.hom_comp, LinearMap.comp_apply, track_slot, map_zero, add_zero, zero_sub, map_neg]

end GLCFoundations.ConeTrack

namespace GLCFoundations.ConeTrack
open AlexanderWhitney PathExtension SimplicialModule ConnectiveFiber TruncatedHom MappingFiber
variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] (T : CochainComplex A ℤ)
  {F G : CochainComplex A ℤ} (f : F ⟶ G) [HasHomotopyCofiber f]

local notation "P" => precompose (R := k) (G := T) f

private theorem shift_sign (n : ℕ) (z : Cochain (mappingCone f) T (-(n : ℤ)))
    (m : ℤ) (hm : -(n : ℤ) + -1 = m) :
    (hcoord P (-(n : ℤ)) m hm).hom
      (((linearHomSourceConeIso k T f).hom.f (-(n : ℤ))).hom z) =
    (-1 : ℤ)^n • (mappingCone.inl f).comp z (show -1 + -(n : ℤ) = m by omega) := by
  subst m
  let i := -(n : ℤ)
  let a := linearHomSourceConeIso k T f
  have hs := congrArg Prod.snd (linearHomSourceConeIso_apply k T f i z)
  change ((mappingCone.snd P).v (i + -1) (i + -1) (add_zero _)).hom ((a.hom.f i).hom z) =
    (i + -1).negOnePow • (mappingCone.inl f).comp z (add_comm _ _) at hs
  change -(((mappingCone.snd P).v (i + -1) (i + -1) (add_zero _)).hom ((a.hom.f i).hom z)) = _
  rw [hs, Int.negOnePow_add, Int.negOnePow_neg 1, Int.negOnePow_one, mul_neg_one,
    Units.neg_smul, neg_neg, Units.smul_def]
  dsimp only [i]
  rw [Int.negOnePow_neg, Int.coe_negOnePow_natCast]

/-- The normalized path coordinate of any simplex, including the shift sign. -/
theorem witness_slot_signed {n : ℕ} (x : (mappingModule k (mappingCone f) T) _⦋n⦌) :
    (read (linearHomComplex k F T) (n+1)).hom
      ((slot (linearHomComplex k F T) n).hom (((MappingFiber.witness k T f).app (op ⦋n⦌)).hom x)) =
    (-1 : ℤ)^n • (mappingCone.inl f).comp ((simplexRead k (mappingCone f) T n).hom x)
      (show -1 + -(n : ℤ) = -((n+1 : ℕ) : ℤ) by omega) := by
  let X := mappingModule k (mappingCone f) T
  let B := linearHomComplex k F T
  let K := linearHomComplex k (mappingCone f) T
  let a := linearHomSourceConeIso k T f
  have e : (MappingFiber.witness k T f).app (op ⦋n⦌) ≫ slot B n ≫ read B (n+1) =
      simplexRead k (mappingCone f) T n ≫ a.hom.f (-(n : ℤ)) ≫
        hcoord P (-(n : ℤ)) (-((n+1 : ℕ) : ℤ)) (by omega) := by
    change (MappingFiber.witness k T f).app _ ≫
      (project (paths B) n ≫ ((normalizationAdjunction k).counit.app (fiber (𝟙 B))).f n ≫
        path (𝟙 B) n) ≫ _ = _
    rw [Category.assoc, ← Category.assoc, project_naturality, Category.assoc]
    have w : ((normalizedMooreComplex _).map (MappingFiber.witness k T f) ≫
        (normalizationAdjunction k).counit.app (fiber (𝟙 B))).f n ≫ path (𝟙 B) n =
        (comparison k T f).hom.f n ≫ path P n := witness_path k T f n
    rw [comp_f, Category.assoc] at w
    rw [← Category.assoc (((normalizedMooreComplex _).map (MappingFiber.witness k T f)).f n),
      w, Category.assoc, path_read]
    change project X n ≫ ((normal k T (mappingCone f)).hom.f n ≫ (tr.map a.hom).f n) ≫
      read (raw P) n ≫ _ = (project X n ≫ (normal k T (mappingCone f)).hom.f n ≫ read K n) ≫ _
    rw [Category.assoc, ← Category.assoc ((tr.map a.hom).f n), read_map]
    simp only [Category.assoc]
    rfl
  change ((MappingFiber.witness k T f).app _ ≫ slot B n ≫ read B (n+1)).hom x = _
  rw [e, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact shift_sign k T f n _ _ (by omega)

/-- The normalized witness at a vertex is postcomposition of the
degree −1 cone inclusion. The shifted cone contributes two minus signs. -/
theorem witness_slot (x : (mappingModule k (mappingCone f) T) _⦋0⦌) :
    (read (linearHomComplex k F T) 1).hom
      ((slot (linearHomComplex k F T) 0).hom (((MappingFiber.witness k T f).app (op ⦋0⦌)).hom x)) =
      (mappingCone.inl f).comp (Cochain.ofHom (vertexHomEquiv k _ _ x)) (add_zero _) := by
  have h := witness_slot_signed k T f x
  rw [simplexRead_vertex, pow_zero, one_smul] at h
  exact h

end GLCFoundations.ConeTrack

namespace GLCFoundations.ConeTrack
open AlexanderWhitney PathExtension SimplicialModule TruncatedHom MappingFiber EndpointPath
variable {A : Type v} [Category.{u} A] [Preadditive A]
  (k : Type u) [Field k] [Linear k A] (T : CochainComplex A ℤ)
  {F G : CochainComplex A ℤ} (f : F ⟶ G) [HasHomotopyCofiber f]

/-- The actual path coordinate of the endpoint comparison, evaluated
at a chain map out of the cone and the nondegenerate interval edge. -/
def assigned (u : mappingCone f ⟶ T) : (mappingModule k F T) _⦋1⦌ :=
  (run ((endpointComparison k T f ≫ pullback.snd _ _) ≫ incl (mappingModule k F T))).app
    (op ⦋1⦌) (((mappingModule k (mappingCone f) T).σ 0).hom ((vertexHomEquiv k _ _).symm u),
      SSet.stdSimplex.edge 1 0 1 (by decide))

private abbrev point (u : mappingCone f ⟶ T) :=
  ((MappingFiber.witness k T f).app (op ⦋0⦌)).hom ((vertexHomEquiv k _ _).symm u)

private theorem assigned_eq (u : mappingCone f ⟶ T) :
    assigned k T f u =
      ((pathProjection k T F).app (op ⦋1⦌)).hom
        (((paths (linearHomComplex k F T)).σ 0).hom (point k T f u)) -
      ((pathProjection k T F).app (op ⦋1⦌)).hom
        (track (linearHomComplex k F T) (point k T f u)) := by
  rw [assigned, endpointComparison_snd, Category.assoc, run_pre, compare_run]
  let x := (vertexHomEquiv k (mappingCone f) T).symm u
  have he : ((MappingFiber.witness k T f).app (op ⦋1⦌)).hom (((mappingModule k (mappingCone f) T).σ 0).hom x) =
      ((paths (linearHomComplex k F T)).σ 0).hom (point k T f u) :=
    congrArg (fun m => ModuleCat.Hom.hom m x)
      ((MappingFiber.witness k T f).naturality (SimplexCategory.σ (0 : Fin 1)).op)
  let y := ((MappingFiber.witness k T f).app (op ⦋1⦌)).hom (((mappingModule k (mappingCone f) T).σ 0).hom x)
  change ((pathProjection k T F).app (op ⦋1⦌)).hom y -
    ((pathProjection k T F).app (op ⦋1⦌)).hom ((contraction (linearHomComplex k F T)).app
      (op ⦋1⦌) (y, SSet.stdSimplex.edge 1 0 1 (by decide))) = _
  unfold y
  rw [he]
  rfl

theorem assigned_read (u : mappingCone f ⟶ T) :
    (simplexRead k F T 1).hom (assigned k T f u) =
      (mappingCone.inl f).comp (Cochain.ofHom u) (add_zero _) := by
  let B := linearHomComplex k F T
  let x := point k T f u
  have hs : ((pathProjection k T F).app (op ⦋1⦌)).hom (((paths B).σ 0).hom x) =
      ((mappingModule k F T).σ 0).hom (((pathProjection k T F).app (op ⦋0⦌)).hom x) :=
    congrArg (fun m => ModuleCat.Hom.hom m x)
      ((pathProjection k T F).naturality (SimplexCategory.σ (0 : Fin 1)).op)
  rw [assigned_eq, map_sub, hs, simplexRead_degenerate, zero_sub]
  change -((read B 1).hom ((top (ConnectiveFiber.tr.obj B) 1).hom
    (((EndpointPath.projection B).app (op ⦋1⦌)).hom (track B x)))) = _
  rw [track_read, map_neg, neg_neg]
  have w := witness_slot k T f ((vertexHomEquiv k _ _).symm u)
  rw [LinearEquiv.apply_symm_apply] at w
  exact w

theorem restrict_vertex (a : F ⟶ G) (u : G ⟶ T) :
    ((restrict k T a).app (op ⦋0⦌)).hom ((vertexHomEquiv k _ _).symm u) =
      (vertexHomEquiv k _ _).symm (a ≫ u) := by
  apply (vertexHomEquiv k F T).injective
  rw [restrict, vertexHomEquiv_naturality, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, Category.comp_id]

theorem assigned_faces (u : mappingCone f ⟶ T) :
    ((mappingModule k F T).δ 1).hom (assigned k T f u) = 0 ∧
    ((mappingModule k F T).δ 0).hom (assigned k T f u) =
      (vertexHomEquiv k _ _).symm (f ≫ mappingCone.inr f ≫ u) := by
  let B := linearHomComplex k F T
  let p := pathProjection k T F
  let x := point k T f u
  have e (i : Fin 2) (y : (paths B) _⦋1⦌) :
      ((mappingModule k F T).δ i).hom ((p.app (op ⦋1⦌)).hom y) =
        (p.app (op ⦋0⦌)).hom (((paths B).δ i).hom y) :=
    congrArg (fun m => ModuleCat.Hom.hom m y) (p.naturality (SimplexCategory.δ i).op).symm
  have h₁ : ((paths B).δ 1).hom (((paths B).σ 0).hom x) = x :=
    congrArg (fun m => ModuleCat.Hom.hom m x) ((paths B).δ_comp_σ_succ (i := (0 : Fin 1)))
  have h₀ : ((paths B).δ 0).hom (((paths B).σ 0).hom x) = x :=
    congrArg (fun m => ModuleCat.Hom.hom m x) ((paths B).δ_comp_σ_self (i := (0 : Fin 1)))
  rw [assigned_eq, map_sub, map_sub, e, e, e, e, h₁, h₀, (track_faces B x).1,
    (track_faces B x).2, map_zero, sub_self, sub_zero]
  refine ⟨rfl, ?_⟩
  have sq := congrArg (fun m => (m.app (op ⦋0⦌)).hom ((vertexHomEquiv k _ _).symm u))
    (simplicial_pullback k T f).w.symm
  refine sq.trans ?_
  change ((restrict k T f).app _).hom
    (((restrict k T (mappingCone.inr f)).app _).hom ((vertexHomEquiv k _ _).symm u)) = _
  rw [restrict_vertex, restrict_vertex]

theorem edge_ext {a b : (mappingModule k F T) _⦋1⦌}
    (hs : ((mappingModule k F T).δ 1).hom a = ((mappingModule k F T).δ 1).hom b)
    (hr : (simplexRead k F T 1).hom a = (simplexRead k F T 1).hom b) : a = b := by
  let X := mappingModule k F T
  have hi : Function.Injective
      (((mappingChainIso k F T).hom.f 1 ≫ read (linearHomComplex k F T) 1)).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have e : (project X 1).hom a = (project X 1).hom b := hi hr
  have h := congrArg (includeN X 1).hom e
  simp only [← LinearMap.comp_apply, ← ModuleCat.hom_comp, edge_projection,
    ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_id, LinearMap.id_apply] at h
  change a - (X.σ 0).hom ((X.δ 1).hom a) = b - (X.σ 0).hom ((X.δ 1).hom b) at h
  rw [hs] at h
  exact sub_left_inj.mp h
end GLCFoundations.ConeTrack
