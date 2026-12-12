import GLC1TorusDescent

/-!
# The coadjoint module on a split torus torsor

Arinkin–Gaitsgory (arXiv:1201.6343v4), §§11.1.1–11.1.2, use sections of
the associated coadjoint bundle in local frames. For GLC I §1.5.4 we
compute the change of frame for a given right torsor. We work on a small
ringed site. A common refinement of two charts plays the role of an
overlap, so the site need not have pullbacks.
-/

set_option warningAsError true

open CategoryTheory Opposite

namespace GLC1.Torus

noncomputable section

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{u}) (ι : Type u)

local notation "Γ" Y => O.val.obj (op Y)

/-- Right action of the split torus on a sheaf, simply transitive wherever
sections exist. The sections exhibiting local nonemptiness over the object
of interest are supplied on a cover below. -/
structure TorusAction where
  P : Sheaf J (Type u)
  act : ∀ {Y : C}, P.val.obj (op Y) → (ι → (Γ Y)ˣ) → P.val.obj (op Y)
  one : ∀ {Y : C} (p : P.val.obj (op Y)), act p 1 = p
  mul : ∀ {Y : C} (p : P.val.obj (op Y)) g h, act (act p g) h = act p (g * h)
  res : ∀ {Z Y : C} (a : Z ⟶ Y) (p : P.val.obj (op Y)) g,
    P.val.map a.op (act p g) =
      act (P.val.map a.op p) (fun i => Units.map (O.val.map a.op).hom.toMonoidHom (g i))
  unique : ∀ {Y : C} (p q : P.val.obj (op Y)), ∃! g, act p g = q

variable {O ι} (T : TorusAction O ι) {Y Z : C}

/-- The transition from p to q, with the convention q = p · g. -/
def TorusAction.transition (p q : T.P.val.obj (op Y)) : ι → (Γ Y)ˣ :=
  (T.unique p q).choose

theorem TorusAction.act_transition (p q : T.P.val.obj (op Y)) :
    T.act p (T.transition p q) = q :=
  (T.unique p q).choose_spec.1

theorem TorusAction.transition_mul (p q r : T.P.val.obj (op Y)) :
    T.transition p q * T.transition q r = T.transition p r := by
  apply (T.unique p r).choose_spec.2
  rw [← T.mul, T.act_transition, T.act_transition]

theorem TorusAction.transition_res (a : Z ⟶ Y) (p q : T.P.val.obj (op Y)) :
    (fun i => Units.map (O.val.map a.op).hom.toMonoidHom (T.transition p q i)) =
      T.transition (T.P.val.map a.op p) (T.P.val.map a.op q) := by
  apply (T.unique _ _).choose_spec.2
  rw [← T.res, T.act_transition]

variable {R : Type u} [CommRing R]

/-- Evaluate the transformed covector on a tangent vector using Ad(g⁻¹). -/
def coadjoint (g : ι → Rˣ) (A : (ι → R) →ₗ[R] R) : (ι → R) →ₗ[R] R where
  toFun v := A (adjoint g⁻¹ v)
  map_add' _ _ := by simp only [adjoint_eq, map_add]
  map_smul' _ _ := by simp only [adjoint_eq, map_smul, RingHom.id_apply]

theorem coadjoint_eq (g : ι → Rˣ) (A : (ι → R) →ₗ[R] R) :
    coadjoint g A = A := by
  ext1 v
  exact congrArg A (adjoint_eq _ v)

/-- A pair of local torsor frames gives the identity change of coadjoint frame. -/
theorem TorusAction.coadjoint_transition (p q : T.P.val.obj (op Y))
    (A : (ι → Γ Y) →ₗ[Γ Y] Γ Y) : coadjoint (T.transition p q) A = A :=
  coadjoint_eq _ _

variable (O ι)

/-- The split coordinate presheaf, with pointwise scalar restriction. -/
def coordinatePresheaf : PresheafOfModules.{u} (O.val ⋙ forget₂ CommRingCat RingCat) where
  obj V := ModuleCat.of (O.val.obj V) (ι → O.val.obj V)
  map {V W} a := ModuleCat.ofHom
    (X := ModuleCat.of (O.val.obj V) (ι → O.val.obj V))
    (Y := (ModuleCat.restrictScalars (O.val.map a).hom).obj
      (ModuleCat.of (O.val.obj W) (ι → O.val.obj W)))
    { toFun := fun x i => O.val.map a (x i)
      map_add' := fun x y => by funext i; exact map_add _ _ _
      map_smul' := fun r x => by funext i; exact map_mul _ _ _ }
  map_id V := by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    change O.val.map (𝟙 V) (x i) = x i
    rw [O.val.map_id]
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    change O.val.map (f ≫ g) (x i) = O.val.map g (O.val.map f (x i))
    rw [O.val.map_comp]
    rfl

/-- The product of copies of O, free for finite ι. Check the sheaf condition coordinatewise. -/
def coordinateSheaf : SheafOfModules.{u} ((sheafCompose J (forget₂ CommRingCat RingCat)).obj O) where
  val := coordinatePresheaf O ι
  isSheaf := by
    apply (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrp)).mpr
    apply (isSheaf_iff_isSheaf_of_type J _).mpr
    intro X S hS x hx
    have hO := (isSheaf_iff_isSheaf_of_type J _).mp
      (Presheaf.isSheaf_comp_of_isSheaf J _ (forget CommRingCat) O.cond)
    let xi (i : ι) : Presieve.FamilyOfElements (O.val ⋙ forget CommRingCat) S.arrows :=
      fun _ f hf => x f hf i
    have hi (i : ι) : (xi i).Compatible := by
      intro _ _ _ a b _ _ ha hb h
      exact congrFun (hx a b ha hb h) i
    have gl (i : ι) := hO S hS (xi i) (hi i)
    refine ⟨fun i => (gl i).choose, ?_, ?_⟩
    · intro Y f hf
      funext i
      exact (gl i).choose_spec.1 f hf
    · intro y hy
      funext i
      exact (gl i).choose_spec.2 (y i) (fun _ f hf => congrFun (hy f hf) i)

variable [Fintype ι] [DecidableEq ι]

/-- A coefficient tuple gives a covector by pairing with the tangent coordinates. -/
def coadjointFrame (Y : C) :
    (coordinateSheaf O ι).val.obj (op Y) ≃ₗ[Γ Y] ((ι → Γ Y) →ₗ[Γ Y] Γ Y) :=
  (LinearEquiv.piRing (Γ Y) (Γ Y) ι (Γ Y)).symm

variable {ι O} {X : C} {I : Type*} {U : I → C}

variable (O) in
/-- A restricted covector has coefficients obtained by restricting the original ones. -/
def restrictCovector (a : Z ⟶ Y)
    (A : (ι → Γ Y) →ₗ[Γ Y] Γ Y) : (ι → Γ Z) →ₗ[Γ Z] Γ Z :=
  coadjointFrame O ι Z (fun i => O.val.map a.op (A (Pi.single i 1)))

/-- The linear coordinate identifications commute with restriction. -/
theorem coadjointFrame_restrict (a : Z ⟶ Y) (v : (coordinateSheaf O ι).val.obj (op Y)) :
    restrictCovector O a (coadjointFrame O ι Y v) =
      coadjointFrame O ι Z ((coordinateSheaf O ι).val.map a.op v) := by
  unfold restrictCovector
  apply congrArg (coadjointFrame O ι Z)
  funext i
  exact congrArg (O.val.map a.op) (congrFun ((coadjointFrame O ι Y).symm_apply_apply v) i)

/-- In the associated bundle for right frames, when q = p · g, the covector
in frame p equals the coadjoint transform by g of the covector in frame q. -/
def TorusAction.Matches (f : ∀ i, U i ⟶ X) (p : ∀ i, T.P.val.obj (op (U i)))
    (A : ∀ i, (ι → Γ (U i)) →ₗ[Γ (U i)] Γ (U i)) : Prop :=
  ∀ i j (W : C) (a : W ⟶ U i) (b : W ⟶ U j), a ≫ f i = b ≫ f j →
    restrictCovector O a (A i) =
      coadjoint (T.transition (T.P.val.map a.op (p i)) (T.P.val.map b.op (p j)))
        (restrictCovector O b (A j))

/-- The twisted overlap condition is precisely ordinary compatibility of
the coefficients, including on overlaps with nonidentity transitions. -/
theorem TorusAction.matches_iff (f : ∀ i, U i ⟶ X) (p : ∀ i, T.P.val.obj (op (U i)))
    (A : ∀ i, (ι → Γ (U i)) →ₗ[Γ (U i)] Γ (U i)) :
    T.Matches f p A ↔
      Presieve.Arrows.Compatible ((coordinateSheaf O ι).val.presheaf ⋙ forget AddCommGrp)
        f (fun i => (coadjointFrame O ι (U i)).symm (A i)) := by
  unfold TorusAction.Matches Presieve.Arrows.Compatible
  simp only [T.coadjoint_transition, restrictCovector, EmbeddingLike.apply_eq_iff_eq]
  rfl

/-- The free coordinate sheaf realizes the associated module on the specified cover.
Every twisted matching family comes from a unique section, and conversely. -/
theorem TorusAction.matches_iff_existsUnique (f : ∀ i, U i ⟶ X)
    (hf : Sieve.ofArrows U f ∈ J X) (p : ∀ i, T.P.val.obj (op (U i)))
    (A : ∀ i, (ι → Γ (U i)) →ₗ[Γ (U i)] Γ (U i)) :
    T.Matches f p A ↔ ∃! v : (coordinateSheaf O ι).val.obj (op X),
      ∀ i, coadjointFrame O ι (U i) ((coordinateSheaf O ι).val.map (f i).op v) = A i := by
  rw [T.matches_iff]
  let M := coordinateSheaf O ι
  let F := M.val.presheaf ⋙ forget AddCommGrp
  have hF : Presieve.IsSheaf J F := (isSheaf_iff_isSheaf_of_type J F).mp
    (Presheaf.isSheaf_comp_of_isSheaf J _ (forget AddCommGrp) M.isSheaf)
  have glue := (Presieve.isSheafFor_arrows_iff F f).mp
    (hF.isSheafFor _ _ hf)
  simp only [← LinearEquiv.eq_symm_apply]
  constructor
  · exact glue _
  · rintro ⟨v, hv, _⟩ i j W a b h
    change F.map a.op ((coadjointFrame O ι (U i)).symm (A i)) =
      F.map b.op ((coadjointFrame O ι (U j)).symm (A j))
    have hv' : ∀ i, F.map (f i).op v = (coadjointFrame O ι (U i)).symm (A i) := hv
    rw [← hv' i, ← hv' j, ← FunctorToTypes.map_comp_apply, ← FunctorToTypes.map_comp_apply,
      ← op_comp, ← op_comp, h]

end

end GLC1.Torus
