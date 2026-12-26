import GLCAmitsurOrdinaryDerived

/-! Change either complex through the actual simplicial word map.
Compare choices of resolutions after composing with their denominators
in the derived category. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom
open GLCAmitsurIntrinsic GLCAmitsurEnriched GLCAmitsurRoof
noncomputable section
universe u v
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurOrdinary
variable {A : Type u} [CommRing A]
open DerivedCategory CochainComplex.HomComplex
attribute [local instance] HasDerivedCategory.standard
variable (B : Type u) [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
variable (E F G : Objects A) (b : ℤ) [E.val.IsStrictlyLE b] (p : ∀ i, Projective (E.val.X i))
  (c : ℤ) [F.val.IsStrictlyLE c] (q : ∀ i, Projective (F.val.X i))

open HomologicalComplex ComplexShape
variable (J K : Objects A)
variable (a : ℤ) [J.val.IsStrictlyLE a] (r : ∀ i, Projective (J.val.X i))

def point (f : E.val ⟶ F.val) : V (source A) E F :=
  vertex (source A) E F (Cochain.ofHom f) (cochainCycleOfHom A f).property

theorem point_class (f : E.val ⟶ F.val) :
    component (source A) E F (point E F f) = baseClass E F f :=
  congrArg (fun z : (source A).CyclesZero E F => (source A).hZeroClass z)
    (show cycle (source A) E F (point E F f) = cochainCycleOfHom A f from
      Subtype.ext (read_vertex _ _ _ _ _))

def represented (f : E.val ⟶ F.val) : V (model A B) E.val F.val :=
  (image B E F).app (op ⦋0⦌) (point E F f)

omit [Module.FaithfullyFlat A B] in
theorem represented_class (f : E.val ⟶ F.val) :
    component (model A B) E.val F.val (represented B E F f) = encode B E F f := by
  rw [encode,lift,← point_class]
  exact (send_component _ _ _ _ (strictDG A B) _).symm

theorem map_point (u : J.val ⟶ E.val) (v : F.val ⟶ K.val) (f : E.val ⟶ F.val) :
    ((GLCAmitsurDG.DK A).map (precompose (R := A) u ≫ postcompose v)).app (op ⦋0⦌)
      (point E F f) = point J K (u ≫ f ≫ v) := by
  let g := precompose (R := A) u ≫ postcompose v
  let z : space (source A) E F ⟶ space (source A) J K := (GLCAmitsurDG.DK A).map g
  have h : (normalizedMooreComplex _).map z ≫ (iso (source A) J K).hom =
      (iso (source A) E F).hom ≫ truncLE'Map g embeddingDownNat :=
    (Abelian.DoldKan.equivalence (A := ModuleCat.{u} A)).counitIso.hom.naturality
      (truncLE'Map g embeddingDownNat)
  have e := congr_hom h 0
  simp only [comp_f] at e
  have m : z.app (op ⦋0⦌) ≫ topRead (source A) J K 0 =
      topRead (source A) E F 0 ≫ g.f 0 := by
    rw [topRead,topRead,← Category.assoc,project_naturality,Category.assoc,
      ← Category.assoc _ _ (read _ 0)]
    erw [e,Category.assoc,GLCAmitsurEnriched.read_natural]
    simp only [Category.assoc]
    rfl
  apply cycle_inj (source A) J K
  apply Subtype.ext
  change (z.app (op ⦋0⦌) ≫ topRead (source A) J K 0).hom (point E F f) =
    (topRead (source A) J K 0).hom (point J K (u ≫ f ≫ v))
  erw [m,ModuleCat.hom_comp,LinearMap.comp_apply,point,point,read_vertex,read_vertex]
  change _ = Cochain.ofHom (u ≫ f ≫ v)
  rw [← Category.assoc,Cochain.ofHom_comp,Cochain.ofHom_comp]
  rfl

abbrev changeMap (u : J.val ⟶ E.val) (v : F.val ⟶ K.val) :=
  (GLCAmitsurDG.DK A).map (GLCAmitsurWord.productChange (restrict u) (restrict v) B)

omit [Module.FaithfullyFlat A B] in
theorem change_point (u : J.val ⟶ E.val) (v : F.val ⟶ K.val) (f : E.val ⟶ F.val) :
    (changeMap B E F J K u v).app (op ⦋0⦌) (represented B E F f) =
      represented B J K (u ≫ f ≫ v) := by
  letI := F.property
  letI := K.property
  change (GLCAmitsurDG.embed _ _ B ≫ changeMap B E F J K u v).app (op ⦋0⦌) (point E F f) = _
  rw [changeMap,← GLCAmitsurDG.embed_natural]
  exact congrArg ((image B J K).app (op ⦋0⦌)) (map_point E F J K u v f)

include b p a r in
theorem natural (u : J.val ⟶ E.val) (v : F.val ⟶ K.val)
    (x : V (model A B) E.val F.val) :
    derived B J K a r (component (model A B) J.val K.val
      ((changeMap B E F J K u v).app (op ⦋0⦌) x)) =
      Q.map u ≫ derived B E F b p (component (model A B) E.val F.val x) ≫ Q.map v := by
  obtain ⟨f,h⟩ := encode_onto B E F b p (component (model A B) E.val F.val x)
  obtain ⟨t,h₀,h₁⟩ := (component_iff _ _ _ _ _).mp ((represented_class B E F f).trans h)
  let g := changeMap B E F J K u v
  have z : component (model A B) J.val K.val (represented B J K (u ≫ f ≫ v)) =
      component (model A B) J.val K.val (g.app (op ⦋0⦌) x) := by
    rw [← change_point B E F J K u v f,component_iff]
    refine ⟨g.app (op ⦋1⦌) t,?_,?_⟩
    · exact (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ 0).op) t).symm.trans
        (congrArg (g.app _) h₀)
    · exact (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ 1).op) t).symm.trans
        (congrArg (g.app _) h₁)
  rw [← z,represented_class,← h,derived_encode,derived_encode,Q.map_comp,Q.map_comp]

include b p a r in
theorem pre_natural (u : J.val ⟶ E.val) (x : V (model A B) E.val F.val) :
    derived B J F a r (component (model A B) J.val F.val
      ((GLCAmitsurLong.pre u F.val B).app (op ⦋0⦌) x)) =
    Q.map u ≫ derived B E F b p (component (model A B) E.val F.val x) := by
  have t := natural B E F b p J F a r u (𝟙 F.val) x
  have e : restrict (𝟙 F.val) = 𝟙 (portion F.val) := by
    apply HomologicalComplex.hom_ext
    intro n
    rfl
  rw [changeMap,e,Q.map_id,Category.comp_id] at t
  exact t

variable {S T : ZCh A}
def resolved (s : E.val ⟶ S) (t : F.val ⟶ T) [QuasiIso s] [QuasiIso t]
    (b : ℤ) [E.val.IsStrictlyLE b] (p : ∀ i, Projective (E.val.X i)) :
    W B E F ≃ (Q.obj S ⟶ Q.obj T) :=
  (derived B E F b p).trans (Iso.homCongr (asIso (Q.map s)) (asIso (Q.map t)))

include b p a r in
theorem resolution_change (s : E.val ⟶ S) (t : F.val ⟶ T)
    (s' : J.val ⟶ S) (t' : K.val ⟶ T)
    [QuasiIso s] [QuasiIso t] [QuasiIso s'] [QuasiIso t']
    (u : J.val ⟶ E.val) (v : F.val ⟶ K.val)
    (hu : Q.map u ≫ Q.map s = Q.map s') (hv : Q.map v ≫ Q.map t' = Q.map t)
    (x : V (model A B) E.val F.val) :
    resolved B J K s' t' a r (component (model A B) J.val K.val
      ((changeMap B E F J K u v).app (op ⦋0⦌) x)) =
      resolved B E F s t b p (component (model A B) E.val F.val x) := by
  change inv (Q.map s') ≫ derived B J K a r _ ≫ Q.map t' =
    inv (Q.map s) ≫ derived B E F b p _ ≫ Q.map t
  rw [natural B E F b p J K a r, ← cancel_epi (Q.map s'), IsIso.hom_inv_id_assoc,
    ← hu]
  simp only [Category.assoc,IsIso.hom_inv_id_assoc,hv]

include b p c q in
theorem resolved_comp {U : ZCh A} (s : E.val ⟶ S) (t : F.val ⟶ T) (w : G.val ⟶ U)
    [QuasiIso s] [QuasiIso t] [QuasiIso w] (x : W B E F) (y : W B F G) :
    resolved B E G s w b p (x ≫ y) =
      resolved B E F s t b p x ≫ resolved B F G t w c q y := by
  change inv (Q.map s) ≫ derived B E G b p (x ≫ y) ≫ Q.map w =
    (inv (Q.map s) ≫ derived B E F b p x ≫ Q.map t) ≫
      inv (Q.map t) ≫ derived B F G c q y ≫ Q.map w
  rw [derived_comp B E F G b p c q]
  simp only [Category.assoc,IsIso.hom_inv_id_assoc]

end GLCAmitsurOrdinary
