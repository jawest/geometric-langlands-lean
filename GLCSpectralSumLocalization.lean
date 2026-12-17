import GLCSpectralSumCohomology

/-!
# Localized coproducts from K-projective representatives

Use the lifting and reflection characterization of K-projectivity:
postcomposition by a quasi-isomorphism must be bijective on homotopy
classes. A quasi-isomorphism from such a representative is enough for
each summand. No choice of replacements for all dg modules is assumed.
-/

open CategoryTheory DualNumber
open scoped DirectSum
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
variable {k : Type u} [Field k] {X Y Z : DG k}

open CategoryTheory.Limits

def KSource (A : DG k) : Prop := lifts A ∧
  ∀ {B C : DG k} (u : B ⟶ C), qis k u → ∀ f g : A ⟶ B,
    DGht (f ≫ u) (g ≫ u) → DGht f g

theorem resolved_source (K : Type u) [Field K] : KSource (resolved K) := by
  constructor
  · intro A B w hw f
    obtain ⟨g,hg⟩ := lift_qis w hw f
    exact ⟨g,(ht_iff _ _).mp hg⟩
  · intro A B w hw f g h
    exact (ht_iff f g).mp (reflect_qis w hw f g ((ht_iff _ _).mpr h))

def dgRelation (B A : DG k) : Setoid (B ⟶ A) where
  r := DGht
  iseqv := by
    constructor
    · intro f
      exact ⟨0, by simp, by simp, by simp⟩
    · rintro f g ⟨t,ht,ha,hd⟩
      refine ⟨-t, fun _ _ hx => Submodule.neg_mem _ (ht _ _ hx),
        fun x => by simp [ha], fun x => ?_⟩
      simp only [LinearMap.neg_apply, map_neg]
      rw [← neg_add, hd, neg_sub]
    · rintro f g l ⟨t,ht,ha,hd⟩ ⟨s,hs,hb,he⟩
      refine ⟨t+s, fun _ _ hx => Submodule.add_mem _ (ht _ _ hx) (hs _ _ hx),
        fun x => by simp [ha, hb]; abel, fun x => ?_⟩
      simp only [LinearMap.add_apply, map_add]
      rw [add_add_add_comm, hd, he, sub_add_sub_cancel]

theorem dgPost (w : X ⟶ Y) (f g : Z ⟶ X) (e : DGht f g) :
    DGht (f ≫ w) (g ≫ w) := by
  obtain ⟨t,ht,ha,hd⟩ := e
  refine ⟨w.val.comp t, fun _ _ hx => w.property.1 _ _ (ht _ _ hx),
    fun x => by simp [ha, w.property.2.1], fun x => ?_⟩
  change Y.M.diff (w.val (t x)) + w.val (t (Z.M.diff x)) = w.val (f.val x) - w.val (g.val x)
  rw [← w.property.2.2, ← map_add, hd, map_sub]

def dgClasses (B : DG k) : DG k ⥤ Type u where
  obj A := Quotient (dgRelation B A)
  map w := Quotient.map (fun f => f ≫ w) (fun f g h => dgPost w f g h)
  map_id _ := by funext x; induction x using Quotient.inductionOn; rfl
  map_comp _ _ := by funext x; induction x using Quotient.inductionOn; rfl

theorem dg_inverts (h : KSource Z) : (qis k).IsInvertedBy (dgClasses Z) := by
  intro A B w hw
  apply (isIso_iff_bijective _).mpr
  constructor
  · rintro ⟨f⟩ ⟨g⟩ he
    exact Quotient.sound (h.2 w hw f g (Quotient.exact he))
  · rintro ⟨f⟩
    obtain ⟨g,hg⟩ := h.1 w hw f
    exact ⟨Quotient.mk (dgRelation Z A) g, (Quotient.sound (s := dgRelation Z B) hg).symm⟩

universe v w
variable {D : Type v} [Category.{w} D] (L : DG k ⥤ D) [L.IsLocalization (qis k)]

theorem source_detect (h : KSource Z) (f g : Z ⟶ X) (hf : L.map f = L.map g) :
    DGht f g := by
  let e := Localization.fac (dgClasses Z) (dg_inverts h) L
  have he : (dgClasses Z).map f = (dgClasses Z).map g := by
    apply (cancel_epi (e.hom.app Z)).mp
    rw [← e.hom.naturality, ← e.hom.naturality, Functor.comp_map, Functor.comp_map, hf]
  exact Quotient.exact (s := dgRelation Z X) (a := f) (b := g)
    (congrFun he (Quotient.mk (dgRelation Z Z) (𝟙 _)))

variable {I : Type u} [DecidableEq I] {R F : I → DG k}

omit [L.IsLocalization (qis k)] in
theorem dgSum_lifts (hr : ∀ i, lifts (R i)) : lifts (dgSum R) := by
  intro A B w hw f
  choose g hg using fun i => hr i w hw (dgIn R i ≫ f)
  refine ⟨dgDesc R g, dgSum_ht _ _ _ (fun i => ?_)⟩
  rw [← Category.assoc, dg_fac]
  exact hg i

theorem dgSum_local_ext (hr : ∀ i, KSource (R i)) (f g : L.obj (dgSum R) ⟶ L.obj X)
    (h : ∀ i, L.map (dgIn R i) ≫ f = L.map (dgIn R i) ≫ g) : f = g := by
  have hl : lifts (dgSum R) := dgSum_lifts (R := R) (fun i => (hr i).1)
  obtain ⟨a,rfl⟩ := strict_rep L hl f
  obtain ⟨b,rfl⟩ := strict_rep L hl g
  apply map_ht L _ _ (dgSum_ht R _ _ ?_)
  intro i
  apply source_detect L (hr i)
  rw [L.map_comp, L.map_comp, h]

variable (hr : ∀ i, KSource (R i)) (w : ∀ i, R i ⟶ F i) (hw : ∀ i, qis k (w i))

omit [L.IsLocalization (qis k)] in
theorem dgSum_local_square (i : I) :
    L.map (dgIn R i) ≫ L.map (dgSumMap R w) = L.map (w i) ≫ L.map (dgIn F i) := by
  rw [← L.map_comp, ← L.map_comp, dgSumMap_square]

include hr hw in
theorem dgSum_ext {B : D} (f g : L.obj (dgSum F) ⟶ B)
    (h : ∀ i, L.map (dgIn F i) ≫ f = L.map (dgIn F i) ≫ g) : f = g := by
  haveI := Localization.essSurj L (qis k)
  let e := L.objObjPreimageIso B
  haveI := Localization.inverts L (qis k) _ (dgSum_qis R w hw)
  apply (cancel_mono e.inv).mp
  apply (cancel_epi (L.map (dgSumMap R w))).mp
  apply dgSum_local_ext L hr
  intro i
  rw [← Category.assoc, ← Category.assoc (L.map (dgIn R i)), dgSum_local_square,
    Category.assoc, Category.assoc, ← Category.assoc (L.map (dgIn F i)), h, Category.assoc]

include hr hw in
theorem dgSum_desc {B : D} (f : ∀ i, L.obj (F i) ⟶ B) :
    ∃ u : L.obj (dgSum F) ⟶ B, ∀ i, L.map (dgIn F i) ≫ u = f i := by
  haveI := Localization.essSurj L (qis k)
  let e := L.objObjPreimageIso B
  choose g hg using fun i => strict_rep L (hr i).1 (L.map (w i) ≫ f i ≫ e.inv)
  haveI := Localization.inverts L (qis k) _ (dgSum_qis R w hw)
  refine ⟨inv (L.map (dgSumMap R w)) ≫ L.map (dgDesc R g) ≫ e.hom, fun i => ?_⟩
  haveI := Localization.inverts L (qis k) _ (hw i)
  apply (cancel_epi (L.map (w i))).mp
  rw [← Category.assoc, ← dgSum_local_square, Category.assoc, IsIso.hom_inv_id_assoc,
    ← L.map_comp_assoc, dg_fac, hg, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

include hr hw in
def dgSumLocalized :
    IsColimit (Cofan.mk (L.obj (dgSum F)) (fun i => L.map (dgIn F i))) := by
  let h (t : Cofan (fun i => L.obj (F i))) := dgSum_desc L hr w hw t.inj
  exact mkCofanColimit _ (fun t => (h t).choose)
    (fun t i => (h t).choose_spec i) (fun t m hm => dgSum_ext L hr w hw m _
      (fun i => (hm i).trans ((h t).choose_spec i).symm))

end
end GLCSpectral
