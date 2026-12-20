import GLCProjectiveEffectiveCharts
import GLCAffineCartierPatchIso
import GLCAffineCechIntrinsic
import GLCAffineCartierBilinear
import GLCProjectiveLineConnection
import GLCAffineCartierUniversal
import GLCProjectiveZeroFraction
import GLCProjectiveCohomologyResolution

/-! Reverse two-chart descent for independently supplied module sheaves.
No quasi-coherence or rank assertion is needed for the descent argument. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open GLCSchemeModulePullback GLCSchemeModuleComposition
namespace GLC1.ProjectiveLine.Effective.ReverseDescent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open TwoChart Cartier.Direct

variable {A W Z : Scheme.{u}} (i : Side.{u} → (A ⟶ Z)) (p : Side.{u} → (W ⟶ A))
  (l : W ⟶ Z) (w : ∀ a, p a ≫ i a = l)
  [∀ a, IsOpenImmersion (i a)] [∀ a, IsOpenImmersion (p a)]
  (c : IsPullback (p Side.zero) (p Side.infinity) (i Side.zero) (i Side.infinity))
  (covers : ∀ z : Z, ∃ a y, (i a).base y = z)
  {S : Z.Modules} {M : A.Modules} {N : W.Modules}
  (t : ∀ a, (pull (p a)).obj M ≅ N) (e : ∀ a, (pull (i a)).obj S ≅ M)

def patches : GLCAffineCartier.Forms.Patches Z where
  small U := ∃ a : Side.{u}, U ≤ (i a).opensRange
  down h hu := hu.imp fun _ g => h.trans g
  cover z := by
    obtain ⟨a,y,hy⟩ := covers z
    exact ⟨(i a).opensRange, ⟨y,hy⟩, a, le_rfl⟩

def leg (a : Side.{u}) : S ⟶ (push (i a)).obj M :=
  (schemeAdj (i a)).homEquiv S M (e a).hom

theorem leg_bij (a : Side.{u}) (U : Z.Opens) (hU : U ≤ (i a).opensRange) :
    Function.Bijective ((leg i e a).val.app (op U)) := by
  have hb := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} A.ringCatSheaf (op (i a ⁻¹ᵁ U))).mapIso (e a)).hom
  exact hb.comp (GLCAffineCartier.Geometry.unit_bijective (i a) S U hU)

def commonFrame (a : Side.{u}) : (pull l).obj S ≅ N :=
  Charts.onOverlap (i a) (p a) l (w a) (e a) ≪≫ t a

private theorem boundary_bring {X Y V : Scheme.{u}} {F : Y.Modules} {G : X.Modules}
    (v : Y ⟶ V) (q : X ⟶ Y) (m : X ⟶ V) (h : q ≫ v = m)
    (a : (pull q).obj F ⟶ G) :
    Equalizer.boundary v q m h F G a = bring v q m h ((schemeAdj q).homEquiv F G a) := by
  subst m
  simp only [Equalizer.boundary, pushCompIso, Iso.refl_inv, NatTrans.id_app,
    eqToHom_refl, Category.comp_id]
  rfl

omit [∀ a, IsOpenImmersion (i a)] [∀ a, IsOpenImmersion (p a)] in
theorem common_transpose (a : Side.{u}) :
    (schemeAdj l).homEquiv S N (commonFrame i p l w t e a).hom =
      leg i e a ≫ along i p l w t a := by
  rw [commonFrame, Iso.trans_hom, Charts.onOverlap_adjoint, boundary_bring]
  rfl

local notation "r" => along i p l w t
variable (h : commonFrame i p l w t e Side.zero = commonFrame i p l w t e Side.infinity)

include h in
omit [∀ a, IsOpenImmersion (i a)] [∀ a, IsOpenImmersion (p a)] in
private theorem leg_agrees :
    leg i e Side.zero ≫ r Side.zero = leg i e Side.infinity ≫ r Side.infinity := by
  rw [← common_transpose, ← common_transpose, h]

def comparison : S ⟶ pairs r :=
  pullback.lift (leg i e Side.zero) (leg i e Side.infinity) (leg_agrees i p l w t e h)

omit [∀ a, IsOpenImmersion (i a)] [∀ a, IsOpenImmersion (p a)] in
theorem comparison_proj (a : Side.{u}) :
    comparison i p l w t e h ≫ pr r a = leg i e a := by
  cases a
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

def comparisonIso : S ≅ pairs r :=
  haveI : IsIso (comparison i p l w t e h) := by
    apply GLCAffineCartier.Signed.patch_iso (patches i covers)
    rintro U ⟨a,ha⟩
    apply GLCAffineCartier.Signed.bijective_of_projection _ (pr r a) U
      (bij i p l w c t a U ha)
    rw [comparison_proj]
    exact leg_bij i e a U ha
  asIso (comparison i p l w t e h)

theorem comparison_restrict (a : Side.{u}) :
    (pull (i a)).map (comparisonIso i p l w c covers t e h).hom ≫
      (recover i p l w c t a).hom = (e a).hom := by
  apply ((schemeAdj (i a)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  have eq : (schemeAdj (i a)).homEquiv _ _ (recover i p l w c t a).hom = pr r a :=
    ((schemeAdj (i a)).homEquiv _ _).apply_symm_apply _
  rw [eq]
  exact comparison_proj i p l w t e h a

end
end GLC1.ProjectiveLine.Effective.ReverseDescent

/-!
# Line sheaves on the glued projective line

Use actual chart pullbacks and common-open comparison maps. Over a
field the local rank hypotheses recover the frames, and the compatible
isomorphisms reconstruct a global isomorphism through matching pairs.
Tensor products are characterized by restriction-compatible bilinear
maps to arbitrary module sheaves.
-/

namespace GLCProjectiveGlobal
open CategoryTheory Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCProjectiveDegree
open GLC1.ProjectiveLine TwoChart Twist Equalizer Effective.ReverseDescent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option maxRecDepth 800
set_option synthInstance.maxHeartbeats 90000
variable {k : Type u} [Field k]
local notation "Z₀" => model k
local notation "A₀" => Spec (CommRingCat.of k[X])
local notation "W₀" => Scheme.Opens.toScheme (Overlap.punctured k)
local notation "ι₀" => Side.zero
local notation "ι∞" => Side.infinity
local notation "j" => chartMap k
local notation "πₐ" => projection k
local notation "𝒪₁" Y => SheafOfModules.unit (Scheme.ringCatSheaf Y)

set_option quotPrecheck false
variable {M N : (model k).Modules}

private theorem route (a : Side.{u}) : πₐ a ≫ j a = inclusion k := by
  cases a
  · rfl
  · exact (intersection k).w.symm

private def changeOpen {A W Z : Scheme.{u}} (i : A ⟶ Z) (p : W ⟶ A)
    (l : W ⟶ Z) (w : p ≫ i = l) (L : Z.Modules) :
    (pull l).obj L ≅ (pull p).obj ((pull i).obj L) :=
  eqToIso (congrArg (fun r => (pull r).obj L) w.symm) ≪≫
    ((pullCompIso p i).app L).symm

/-- Both restrictions of a global module sheaf are compared with
its pullback to the actual intersection. -/
def via (M : (Z₀).Modules) (a : Side.{u}) :
    (pull (inclusion k)).obj M ≅ (pull (πₐ a)).obj ((pull (j a)).obj M) :=
  changeOpen (j a) (πₐ a) (inclusion k) (route a) M

def restrict (M : (Z₀).Modules) : Datum k where
  obj a := (pull (j a)).obj M
  change a b := (via M a).symm ≪≫ via M b
  identity a := (via M a).inv_hom_id
  cocycle a b c := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

private theorem open_natural {A W Z : Scheme.{u}} (i : A ⟶ Z) (p : W ⟶ A)
    (l : W ⟶ Z) (w : p ≫ i = l) {S T : Z.Modules} (f : S ⟶ T) :
    (changeOpen i p l w S).hom ≫ (pull p).map ((pull i).map f) =
      (pull l).map f ≫ (changeOpen i p l w T).hom := by
  subst l
  simp only [changeOpen, Iso.trans_hom, Iso.symm_hom, eqToIso_refl,
    Iso.refl_hom, Iso.app_inv, Category.id_comp]
  exact ((pullCompIso p i).inv.naturality f).symm

private theorem via_natural (f : M ⟶ N) (a : Side.{u}) :
    (via M a).hom ≫ (pull (πₐ a)).map ((pull (j a)).map f) =
      (pull (inclusion k)).map f ≫ (via N a).hom :=
  open_natural _ _ _ (route a) f

theorem restrict_iso (f : M ≅ N) : Equivalent (restrict M) (restrict N) := by
  refine ⟨fun a => (pull (j a)).mapIso f, ?_⟩
  intro a b
  change ((via M a).inv ≫ (via M b).hom) ≫ (pull (πₐ b)).map ((pull (j b)).map f.hom) =
    (pull (πₐ a)).map ((pull (j a)).map f.hom) ≫ (via N a).inv ≫ (via N b).hom
  apply (cancel_epi (via M a).hom).mp
  rw [Category.assoc (via M a).inv, Iso.hom_inv_id_assoc, via_natural, ← Category.assoc, via_natural,
    Category.assoc, Iso.hom_inv_id_assoc]

private theorem onOverlap_eq {X Y Z : Scheme.{u}} (i : Y ⟶ Z) (p : X ⟶ Y)
    (l : X ⟶ Z) (w : p ≫ i = l) {S : Z.Modules} {B : Y.Modules}
    (e : (pull i).obj S ≅ B) :
    (Charts.onOverlap i p l w e).hom = (changeOpen i p l w S).hom ≫ (pull p).map e.hom := by
  subst l
  simp only [changeOpen, Charts.onOverlap, Iso.trans_hom, Functor.mapIso_hom,
    eqToIso_refl, Iso.refl_hom, Category.id_comp]

private theorem common_iff {D : Datum k} (f : Changes (restrict M) D) (a b : Side.{u}) :
    ((restrict M).change a b).hom ≫ (pull (πₐ b)).map (f b).hom =
      (pull (πₐ a)).map (f a).hom ≫ (D.change a b).hom ↔
    (via M b).hom ≫ (pull (πₐ b)).map (f b).hom =
      ((via M a).hom ≫ (pull (πₐ a)).map (f a).hom) ≫ (D.change a b).hom := by
  change ((via M a).inv ≫ (via M b).hom) ≫ _ = _ ↔ _
  rw [Category.assoc (via M a).inv, Iso.inv_comp_eq, Category.assoc (via M a).hom]

private theorem compatible_of_mixed {D E : Datum k} (f : Changes D E)
    (h : (D.change ι∞ ι₀).hom ≫ (pull (πₐ ι₀)).map (f ι₀).hom =
      (pull (πₐ ι∞)).map (f ι∞).hom ≫ (E.change ι∞ ι₀).hom) : Compatible f := by
  intro a b
  cases a <;> cases b
  · rw [D.identity, E.identity, Category.id_comp, Category.comp_id]
  · apply (cancel_epi (D.change ι∞ ι₀).hom).mp
    rw [← Category.assoc, D.cocycle, D.identity, Category.id_comp,
      ← Category.assoc, h, Category.assoc, E.cocycle, E.identity, Category.comp_id]
  · exact h
  · rw [D.identity, E.identity, Category.id_comp, Category.comp_id]

private def join (z : ℤ) (x : (pull (j ι₀)).obj M ≅ chartLine k)
    (y : (pull (j ι∞)).obj M ≅ chartLine k) : Changes (restrict M) (twist k z) :=
  Side.rec (motive := fun a => (pull (j a)).obj M ≅ chartLine k) x y

private theorem join_ok (z : ℤ) (x : (pull (j ι₀)).obj M ≅ chartLine k)
    (y : (pull (j ι∞)).obj M ≅ chartLine k)
    (hx : (via M ι₀).hom ≫ (pull (πₐ ι₀)).map x.hom =
      ((via M ι∞).hom ≫ (pull (πₐ ι∞)).map y.hom) ≫ ((twist k z).change ι∞ ι₀).hom) :
    Compatible (join z x y) :=
  compatible_of_mixed _ ((common_iff (join z x y) ι∞ ι₀).mpr hx)

private theorem overlap_change {a : Side.{u}} (x : (pull (j a)).obj M ≅ chartLine k)
    (w : πₐ a ≫ j a = inclusion k) :
    (Charts.onOverlap (j a) (πₐ a) (inclusion k) w x).hom =
      (via M a).hom ≫ (pull (πₐ a)).map x.hom := by
  rw [Subsingleton.elim w (route a)]
  exact onOverlap_eq _ _ _ _ _

def chartIso (k : Type u) [Field k] (z : ℤ) :
    Changes (restrict (sheaf k z)) (twist k z) :=
  join (M := sheaf k z) z (Charts.zeroIso k z) (Charts.infinityIso k z)

theorem chart_compatible (k : Type u) [Field k] (z : ℤ) :
    Compatible (chartIso k z) := by
  apply join_ok
  have h := Charts.transition k z
  rw [Iso.inv_comp_eq] at h
  unfold Charts.zeroOverlap Charts.infinityOverlap at h
  rw [overlap_change (a := ι₀) (M := sheaf k z), overlap_change (a := ι∞) (M := sheaf k z)] at h
  exact h

open GLCSchemeModuleScalar

private def weight (z : ℤ) : Side.{u} → ℤ
  | .zero => 0
  | .infinity => z

private def edge (z : ℤ) (a : Side.{u}) :
    (pull (πₐ a)).obj (𝒪₁ A₀) ≅ (𝒪₁ W₀) :=
  pullUnitIso (πₐ a) ≪≫ scale k (weight z a)

private theorem along_mul_aux {A W Z : Scheme.{u}} (i : A ⟶ Z)
    (p : W ⟶ A) (l : W ⟶ Z) (w : p ≫ i = l)
    (r s t : (pull p).obj (𝒪₁ A) ≅ (𝒪₁ W))
    (u v : Γ(W, ⊤))
    (hr : r.hom = (pullUnitIso p).hom ≫ scalar u)
    (hs : s.hom = (pullUnitIso p).hom ≫ scalar v)
    (ht : t.hom = (pullUnitIso p).hom ≫ scalar (u * v))
    (U : Z.Opens) (x y : Γ(A, i ⁻¹ᵁ U)) :
    let b : ((pull p).obj (𝒪₁ A) ≅ (𝒪₁ W)) → Γ(A, i ⁻¹ᵁ U) → Γ(W, l ⁻¹ᵁ U) := fun e =>
      fun a : Γ(A, i ⁻¹ᵁ U) =>
        ((Cartier.Direct.bring i p l w ((schemeAdj p).homEquiv _ _ e.hom)).val.app (op U) a :
          Γ(W, l ⁻¹ᵁ U))
    b t (x * y) = b r x * b s y := by
  subst l
  dsimp only
  rw [ht, hs, hr, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
  have aux : (schemeAdj p).homEquiv _ _ (pullUnitIso p).hom = toPushUnit p :=
    pullUnitIso_transpose p
  rw [aux]
  let V := i ⁻¹ᵁ U
  let T := p ⁻¹ᵁ V
  change (scalar (u * v)).val.app (op T) ((toPushUnit p).val.app (op V) (x * y)) =
    (show Γ(W, T) from (scalar u).val.app (op T) ((toPushUnit p).val.app (op V) x)) *
      (show Γ(W, T) from (scalar v).val.app (op T) ((toPushUnit p).val.app (op V) y))
  rw [toPushUnit_app, toPushUnit_app, toPushUnit_app, scalar_app, scalar_app, scalar_app,
    map_mul, map_mul, mul_mul_mul_comm]

open GLCAffineCartier.Regular GLCAffineCartier.Forms

local notation "R[" z "]" => Effective.along j πₐ (inclusion k) route (edge (k := k) z)

private theorem along_mul (m n : ℤ) (a : Side.{u}) (U : (Z₀).Opens)
    (x y : Γ(A₀, j a ⁻¹ᵁ U)) :
    let b : ℤ → Γ(A₀, j a ⁻¹ᵁ U) → Γ(W₀, inclusion k ⁻¹ᵁ U) :=
      fun z v => (R[z] a).val.app (op U) v
    b (m+n) (x*y) = b m x * b n y := by
  have e : power k (weight (m+n) a) = power k (weight m a) * power k (weight n a) := by
    have add : weight (m+n) a = weight m a + weight n a := by cases a <;> simp [weight]
    rw [add, power, power, power, LaurentPolynomial.T_add, map_mul]
  exact along_mul_aux (j a) (πₐ a) (inclusion k) (route a) (edge m a) (edge n a)
    (edge (m+n) a) (power k (weight m a)) (power k (weight n a)) rfl rfl
    (by rw [← e]; rfl) U x y

/-- Chart coordinates whose two restrictions agree after multiplication
by X^z on the infinity branch. -/
structure Normal (M : (Z₀).Modules) (z : ℤ) where
  coord : ∀ a, (pull (j a)).obj M ≅ (𝒪₁ A₀)
  match_eq : commonFrame (M := 𝒪₁ A₀) (N := 𝒪₁ W₀) (S := M) j πₐ (inclusion k) route (edge z) coord ι₀ =
    commonFrame (M := 𝒪₁ A₀) (N := 𝒪₁ W₀) (S := M) j πₐ (inclusion k) route (edge z) coord ι∞

variable {m n : ℤ} {P : (model k).Modules}

def readAt (d : Normal M m) (a : Side.{u}) (U : (Z₀).Opens) :
    Sec M U → Γ(A₀, j a ⁻¹ᵁ U) :=
  fun x => ((leg j d.coord a).val.app (op U)).hom x

private theorem at_bij (d : Normal M m) (a : Side.{u}) (U : (Z₀).Opens)
    (h : U ≤ (j a).opensRange) : Function.Bijective (readAt d a U) :=
  leg_bij j d.coord a U h

private theorem at_match (d : Normal M m) (U : (Z₀).Opens) (x : Sec M U) :
    (R[m] ι₀).val.app (op U) (readAt d ι₀ U x) =
      (R[m] ι∞).val.app (op U) (readAt d ι∞ U x) := by
  have h : leg j d.coord ι₀ ≫ R[m] ι₀ = leg j d.coord ι∞ ≫ R[m] ι∞ := by
    rw [← common_transpose, ← common_transpose, d.match_eq]
  exact congrArg (fun f : M ⟶ (push (inclusion k)).obj (𝒪₁ W₀) => f.val.app (op U) x) h

private theorem edge_eq (f : Changes (restrict M) (twist k m)) (a : Side.{u}) :
    (commonFrame j πₐ (inclusion k) route (edge m)
      (S := M) (fun i => f i ≪≫ standard k m i) a).hom =
    ((via M a).hom ≫ (pull (πₐ a)).map (f a).hom) ≫
      (trivial (πₐ a)).hom ≫ scalar (power k (weight m a)) := by
  rw [commonFrame, Iso.trans_hom, onOverlap_eq, Iso.trans_hom, Functor.map_comp]
  simp only [via, edge, trivial, pullFrame, standard, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc]
  rfl

/-- Normalization of the sheaf coordinates uses the already recovered
chart maps, with infinity-to-zero transition X^m. -/
def normalize (f : Changes (restrict M) (twist k m)) (h : Compatible f) : Normal M m where
  coord i := f i ≪≫ standard k m i
  match_eq := by
    apply Iso.ext
    rw [edge_eq, edge_eq, (common_iff f ι∞ ι₀).mp (h _ _)]
    have h₀ : scalar (power k (weight m Side.zero.{u})) = 𝟙 (𝒪₁ W₀) := by
      rw [weight, power, LaurentPolynomial.T_zero, map_one]
      apply ((𝒪₁ W₀).unitHomEquiv.trans (sectionsTop _)).injective
      exact scalar_atOne _
    rw [h₀, Category.comp_id, Category.assoc, change_frame]
    rfl

def paired (d : Normal M m) : M ≅ Effective.pairs R[m] :=
  comparisonIso j πₐ (inclusion k) route (intersection k) (chartMap_cover k)
    (edge m) d.coord d.match_eq

theorem paired_chart (d : Normal M m) (a : Side.{u}) :
    (pull (j a)).map (paired d).hom ≫
      (Effective.recover j πₐ (inclusion k) route (intersection k) (edge m) a).hom =
    (d.coord a).hom :=
  comparison_restrict j πₐ (inclusion k) route (intersection k) (chartMap_cover k)
    (edge m) d.coord d.match_eq a

def realize (f : Changes (restrict M) (twist k m)) (h : Compatible f) : M ≅ sheaf k m :=
  paired (normalize f h) ≪≫ (paired (normalize _ (chart_compatible k m))).symm

private theorem compose {D E F : Datum k}
    (h : Equivalent D E) (g : Equivalent E F) : Equivalent D F := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := g
  refine ⟨fun i => a i ≪≫ b i, ?_⟩
  intro i l
  rw [Iso.trans_hom, Iso.trans_hom, Functor.map_comp, Functor.map_comp,
    ← Category.assoc, ha, Category.assoc, hb, Category.assoc]

/-- Essential image of each actual twist under restriction. -/
theorem twist_iff (M : (Z₀).Modules) (z : ℤ) :
    Nonempty (M ≅ sheaf k z) ↔ Equivalent (restrict M) (twist k z) := by
  constructor
  · rintro ⟨e⟩
    exact compose (restrict_iso e) ⟨_, chart_compatible k z⟩
  · rintro ⟨f, h⟩
    exact ⟨realize f h⟩

/-- Intrinsic conditions on both pullbacks, without chosen frames. -/
def Line (M : (Z₀).Modules) : Prop := IsLine (restrict M)

theorem twist_line (k : Type u) [Field k] (z : ℤ) : Line (sheaf k z) :=
  isLine_of_frames (D := restrict (sheaf k z))
    (fun i => chartIso k z i ≪≫ standard k z i)

theorem classify_line (h : Line M) : ∃! z : ℤ, Nonempty (M ≅ sheaf k z) := by
  simp only [twist_iff]
  exact classify h

def degree (h : Line M) : ℤ := (classify_line h).exists.choose

theorem iso_degree (h : Line M) : Nonempty (M ≅ sheaf k (degree h)) :=
  (classify_line h).exists.choose_spec

theorem degree_eq (h : Line M) (z : ℤ) :
    degree h = z ↔ Nonempty (M ≅ sheaf k z) :=
  ⟨fun e => e ▸ iso_degree h, fun he => (classify_line h).unique (iso_degree h) he⟩

theorem same_degree (h : Line M) (g : Line N) :
    Nonempty (M ≅ N) ↔ degree h = degree g := by
  obtain ⟨a⟩ := iso_degree h
  obtain ⟨b⟩ := iso_degree g
  exact ⟨fun ⟨f⟩ => (degree_eq h _).mpr ⟨f ≪≫ b⟩,
    fun e => ⟨a ≪≫ eqToIso (congrArg (sheaf k) e) ≪≫ b.symm⟩⟩

/-- Recovery also runs in the other direction, up to compatible
isomorphisms of the original chart data. -/
theorem effective {D : Datum k} (h : IsLine D) :
    ∃ S : (Z₀).Modules, Line S ∧ Equivalent D (restrict S) := by
  obtain ⟨z, hz, _⟩ := classify h
  refine ⟨sheaf k z, twist_line k z, compose hz ?_⟩
  let d := framesOfLine (twist_line k z)
  exact (equivalent_iff (standard k z) d).mpr
    ((equivalent_iff d (standard k z)).mp ⟨_, chart_compatible k z⟩).symm

private theorem multiply_exists (d : Normal M m) (e : Normal N n)
    (t : Normal P (m+n)) (U : (Z₀).Opens) (x : Sec M U) (y : Sec N U) :
    ∃ v : Sec P U, ∀ a, readAt t a U v = readAt d a U x * readAt e a U y := by
  have h : (R[m+n] ι₀).val.app (op U) (readAt d ι₀ U x * readAt e ι₀ U y) =
      (R[m+n] ι∞).val.app (op U) (readAt d ι∞ U x * readAt e ι∞ U y) := by
    refine (along_mul m n ι₀ U _ _).trans (Eq.trans ?_ (along_mul m n ι∞ U _ _).symm)
    exact congrArg₂ (fun u v : Γ(W₀, inclusion k ⁻¹ᵁ U) => u * v)
      (at_match d U x) (at_match e U y)
  obtain ⟨v, ⟨h₀,h₁⟩,_⟩ :=
    (lift_on_open _ _ (Effective.pb R[m+n]) U _ _).mpr h
  let b := comparisonIso j πₐ (inclusion k) route (intersection k) (chartMap_cover k)
    (edge (m+n)) t.coord t.match_eq
  refine ⟨b.inv.val.app (op U) v, fun a => ?_⟩
  have eq : b.inv ≫ leg j t.coord a = Effective.pr R[m+n] a := by
    rw [Iso.inv_comp_eq]
    exact (comparison_proj j πₐ (inclusion k) route (edge (m+n)) t.coord t.match_eq a).symm
  change (b.inv ≫ leg j t.coord a).val.app (op U) v = _
  rw [eq]
  cases a
  · exact h₀
  · exact h₁

private theorem read_res (d : Normal M m) (a : Side.{u}) {U V : (Z₀).Opens}
    (i : V ⟶ U) (x : Sec M U) :
    readAt d a V (M.val.map i.op x) =
      (A₀).presheaf.map ((TopologicalSpace.Opens.map (j a).base).map i).op (readAt d a U x) :=
  (PresheafOfModules.naturality_apply (leg j d.coord a).val i.op x)

private theorem read_joint (d : Normal M m) (U : (Z₀).Opens) {x y : Sec M U}
    (h : ∀ a, readAt d a U x = readAt d a U y) : x = y := by
  apply (patches j (chartMap_cover k)).detect (N := M) (U := U)
  rintro V i ⟨a,ha⟩
  apply (at_bij d a V ha).1
  rw [read_res, read_res, h a]

private theorem read_add (d : Normal M m) (a : Side.{u}) (U : (Z₀).Opens) (x y : Sec M U) :
    readAt d a U (x+y) = readAt d a U x + readAt d a U y :=
  ((leg j d.coord a).val.app (op U)).hom.map_add x y

private theorem read_smul (d : Normal M m) (a : Side.{u}) (U : (Z₀).Opens)
    (r : Γ(Z₀,U)) (x : Sec M U) :
    readAt d a U (r • x) = (j a).app U r * readAt d a U x :=
  ((leg j d.coord a).val.app (op U)).hom.map_smul r x

private theorem cancel_bij {S T L : Type u} (f : S → T) (g : T → L)
    (hg : Function.Bijective g) (h : Function.Bijective (g ∘ f)) : Function.Bijective f :=
  ⟨fun _ _ e => h.1 (congrArg g e), fun y => by
    obtain ⟨x,hx⟩ := h.2 (g y)
    exact ⟨x,hg.1 hx⟩⟩

/-- Multiplication in chart frames glues over arbitrary opens. The
local frame test proves universality against every module sheaf. -/
theorem tensor_normal (d : Normal M m) (e : Normal N n) (t : Normal P (m+n)) :
    ∃ b : Bilinear M N P, IsTensor b ∧ ∀ U x y a,
      readAt t a U (b.app U x y) = readAt d a U x * readAt e a U y := by
  choose v hv using multiply_exists d e t
  have lin (U : (Z₀).Opens) (x : Sec M U) :
      ∃ l : Sec N U →ₗ[Γ(Z₀,U)] Sec P U, ∀ y, l y = v U x y := by
    refine ⟨⟨⟨v U x, ?_⟩, ?_⟩, fun y => rfl⟩
    · intro y z
      apply read_joint t
      intro a
      rw [hv, read_add, read_add, hv, hv, mul_add]
    · intro r y
      change v U x (r • y) = r • v U x y
      apply read_joint t
      intro a
      rw [hv, read_smul, read_smul, hv, mul_left_comm]
  choose l hl using lin
  have bil (U : (Z₀).Opens) : ∃ b : PairAt M N P U, ∀ x y, b x y = v U x y := by
    refine ⟨⟨⟨l U, ?_⟩, ?_⟩, hl U⟩
    · intro x z
      apply LinearMap.ext
      intro y
      change l U (x+z) y = l U x y + l U z y
      apply read_joint t
      intro a
      rw [hl, hl, hl, hv, read_add, read_add, hv, hv, add_mul]
    · intro r x
      apply LinearMap.ext
      intro y
      change l U (r • x) y = r • l U x y
      apply read_joint t
      intro a
      rw [hl, hl, hv, read_smul, read_smul, hv, mul_assoc]
  choose b hb using bil
  have res {U V : (Z₀).Opens} (i : V ⟶ U) (x : Sec M U) (y : Sec N U) :
      P.val.map i.op (b U x y) = b V (M.val.map i.op x) (N.val.map i.op y) := by
    apply read_joint t V
    intro a
    rw [hb, hb, read_res, hv, hv, read_res, read_res, map_mul]
  let B : Bilinear M N P := ⟨b, res⟩
  have eq (U : (Z₀).Opens) (x : Sec M U) (y : Sec N U) (a : Side.{u}) :
      readAt t a U (B.app U x y) = readAt d a U x * readAt e a U y :=
    (congrArg (readAt t a U) (hb U x y)).trans (hv U x y a)
  refine ⟨B, tensor_of_frames (patches j (chartMap_cover k)) B ?_, eq⟩
  rintro U ⟨a,ha⟩
  obtain ⟨x,hx⟩ := (at_bij d a U ha).2 1
  refine ⟨x, cancel_bij _ _ (at_bij d a U ha) ?_, cancel_bij _ _ (at_bij t a U ha) ?_⟩
  · have f : readAt d a U ∘ (fun r : Γ(Z₀,U) => r • x) = (j a).app U := by
      funext r
      rw [Function.comp_apply, read_smul, hx, mul_one]
    rw [f]
    haveI := (j a).isIso_app U ha
    exact ConcreteCategory.bijective_of_isIso ((j a).app U)
  · have f : readAt t a U ∘ B.app U x = readAt e a U := by
      funext y
      rw [Function.comp_apply, eq, hx, one_mul]
    rw [f]
    exact at_bij e a U ha

theorem tensor_twist (h : Line M) (g : Line N) :
    ∃ b : Bilinear M N (sheaf k (degree h + degree g)), IsTensor b := by
  obtain ⟨a,ha⟩ := (twist_iff _ _).mp (iso_degree h)
  obtain ⟨b,hb⟩ := (twist_iff _ _).mp (iso_degree g)
  obtain ⟨c,hc,_⟩ := tensor_normal (normalize a ha) (normalize b hb)
    (normalize _ (chart_compatible k (degree h + degree g)))
  exact ⟨c,hc⟩

private def tensor_unique {B : Bilinear M N P} {Q : (model k).Modules} {C : Bilinear M N Q}
    (b : IsTensor B) (c : IsTensor C) : P ≅ Q := by
  let f := (b Q C).exists.choose
  let g := (c P B).exists.choose
  have hf : ∀ U x y, f.val.app (op U) (B.app U x y) = C.app U x y :=
    (b Q C).exists.choose_spec
  have hg : ∀ U x y, g.val.app (op U) (C.app U x y) = B.app U x y :=
    (c P B).exists.choose_spec
  refine ⟨f, g, (b P B).unique ?_ (fun _ _ _ => rfl), (c Q C).unique ?_ (fun _ _ _ => rfl)⟩
  · intro U x y
    change g.val.app (op U) (f.val.app (op U) (B.app U x y)) = _
    rw [hf, hg]
  · intro U x y
    change f.val.app (op U) (g.val.app (op U) (C.app U x y)) = _
    rw [hg, hf]

/-- Every sheaf representing the tensor product is the sum twist. -/
theorem tensor_iso (h : Line M) (g : Line N) {b : Bilinear M N P} (hb : IsTensor b) :
    Nonempty (P ≅ sheaf k (degree h + degree g)) := by
  obtain ⟨c,hc⟩ := tensor_twist h g
  exact ⟨tensor_unique hb hc⟩

theorem tensor_degree (h : Line M) (g : Line N) {b : Bilinear M N P} (hb : IsTensor b) :
    ∃ t : Line P, degree t = degree h + degree g := by
  obtain ⟨e⟩ := tensor_iso h g hb
  obtain ⟨f, _⟩ := (twist_iff _ _).mp ⟨e⟩
  let t : Line P := isLine_of_frames (D := restrict P)
    (fun i => f i ≪≫ standard k (degree h + degree g) i)
  exact ⟨t, (degree_eq t _).mpr ⟨e⟩⟩

end
end GLCProjectiveGlobal

/-!
# Ordinary line connections on the glued projective line

We use the signed Kähler frames dX and −dY from ProjectiveLine.Forms.
The zero frame reads the Laurent differential on the actual common open.
The free-coordinate proof of GLCAffineCartier.Forms.universal applies here
with the characteristic-free germ rule in RegularDR. The chart potentials
below come from an arbitrary sheaf connection with a universal tensor
target. The obstruction then follows from ProjectiveLine.Connection.
-/

namespace GLCProjectiveGlobal
open CategoryTheory Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCSchemeModuleScalar
open GLC1.ProjectiveLine TwoChart Twist Equalizer Effective.ReverseDescent
open GLCAffineCartier.Regular
open GLCAffineCartier.Forms (Relative Bilinear IsTensor parameter parameter_chart ringChart
  chart_fraction Rule fraction_ext poly)
open LaurentPolynomial (T)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 1200
set_option synthInstance.maxHeartbeats 100000
set_option quotPrecheck false
variable {k : Type u} [Field k]
local notation "Z₀" => model k
local notation "A₀" => Spec (CommRingCat.of k[X])
local notation "W₀" => Scheme.Opens.toScheme (Overlap.punctured k)
local notation "ι₀" => Side.zero
local notation "ι∞" => Side.infinity
local notation "j" => chartMap k
local notation "πₐ" => projection k
local notation "𝒪₁" Y => SheafOfModules.unit (Scheme.ringCatSheaf Y)
local notation "L₀" => LaurentPolynomial k
local instance openIntersection : IsOpenImmersion (inclusion k) := by unfold inclusion; infer_instance
local notation "O₀" => (inclusion k).opensRange
local notation "U[" a "]" => (j a).opensRange
variable {M N P : (model k).Modules} {m n : ℤ}

def localCoord (d : Normal M m) (a : Side.{u}) (U : (Z₀).Opens)
    (h : U ≤ U[a]) : Sec M U ≃ₗ[Γ(Z₀,U)] Γ(Z₀,U) :=
  let e := ringChart a U h
  LinearEquiv.ofBijective
    (show Sec M U →ₗ[Γ(Z₀,U)] Γ(Z₀,U) from
    { toFun := e.symm ∘ readAt d a U
      map_add' := by intro x y; simp only [Function.comp_apply, read_add, map_add]
      map_smul' := by
        intro r x
        change e.symm (readAt d a U (r • x)) = r * e.symm (readAt d a U x)
        rw [read_smul, map_mul, show (j a).app U r = e r from rfl, e.symm_apply_apply] })
    (e.symm.bijective.comp (at_bij d a U h))

private theorem local_apply (d : Normal M m) (a : Side.{u}) (U : (Z₀).Opens)
    (h : U ≤ U[a]) (x : Sec M U) :
    (j a).app U (localCoord d a U h x) = readAt d a U x :=
  (ringChart a U h).apply_symm_apply _

private theorem coord_res (d : Normal M m) (a : Side.{u}) {U V : (Z₀).Opens}
    (i : V ⟶ U) (hu : U ≤ U[a]) (hv : V ≤ U[a]) (x : Sec M U) :
    localCoord d a V hv (M.val.map i.op x) =
      (Z₀).presheaf.map i.op (localCoord d a U hu x) := by
  apply (ringChart a V hv).injective
  change (j a).app V _ = (j a).app V _
  rw [local_apply, read_res]
  exact Eq.trans (congrArg _ (local_apply d a U hu x).symm)
    (ConcreteCategory.congr_hom ((j a).naturality i.op) _).symm

private theorem param_res (a : Side.{u}) {U V : (Z₀).Opens}
    (i : V ⟶ U) (hu : U ≤ U[a]) (hv : V ≤ U[a]) (p : k[X]) :
    (Z₀).presheaf.map i.op (parameter a U hu p) = parameter a V hv p := by
  apply (ringChart a V hv).injective
  change (j a).app V _ = (j a).app V _
  rw [parameter_chart]
  refine (ConcreteCategory.congr_hom ((j a).naturality i.op) _).trans ?_
  change (A₀).presheaf.map _ ((j a).app U _) = _
  rw [parameter_chart]
  rfl

private theorem chart_poly (a : Side.{u}) (x : Γ(Z₀,U[a])) :
    ∃ p : k[X], x = parameter a U[a] le_rfl p := by
  have h (V : (A₀).Opens) (hV : V = ⊤) (r : Γ(A₀,V)) : ∃ p, r = poly V p := by
    subst V
    exact ⟨(Scheme.ΓSpecIso (.of k[X])).hom r, (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso (.of k[X])).hom_inv_id r).symm⟩
  obtain ⟨p,hp⟩ := h _ (Scheme.Hom.preimage_opensRange _) ((j a).app U[a] x)
  refine ⟨p, (ringChart a _ le_rfl).injective ?_⟩
  exact hp.trans (parameter_chart a U[a] le_rfl p).symm

theorem inside (a : Side.{u}) : O₀ ≤ U[a] := by
  rintro _ ⟨x,rfl⟩
  exact ⟨(πₐ a).base x, congrArg (fun l : W₀ ⟶ Z₀ => l.base x) (route a)⟩

private def cutEquiv {Y : Scheme.{u}} (V : Y.Opens) (hv : V = ⊤) :
    Γ(Y,⊤) ≃+* Γ(Y,V) :=
  RingEquiv.ofBijective (Y.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom (by
    subst V
    change Function.Bijective (Y.presheaf.map (𝟙 (op ⊤)))
    rw [Y.presheaf.map_id]
    exact Function.bijective_id)

def toEdge : Γ(Z₀,O₀) ≃+* L₀ :=
  let f := inclusion k
  letI := f.isIso_app f.opensRange le_rfl
  (RingEquiv.ofBijective (f.app f.opensRange).hom (ConcreteCategory.bijective_of_isIso _)).trans
    ((cutEquiv (Y := W₀) _ f.preimage_opensRange).symm.trans (Twist.coeff k))

private theorem edge_param (a : Side.{u}) (p : k[X]) :
    toEdge (k := k) (parameter a O₀ (inside a) p) = Forms.chartRing k a p := by
  let f := inclusion k
  let c := cutEquiv (Y := W₀) _ f.preimage_opensRange
  have aux {A W Z : Scheme.{u}} (i : A ⟶ Z) (q : W ⟶ A) (l : W ⟶ Z)
      (w : q ≫ i = l) (U : Z.Opens) (r : Γ(Z,U)) (v : Γ(A,⊤))
      (h : i.app U r = A.presheaf.map (homOfLE (show i ⁻¹ᵁ U ≤ ⊤ from le_top)).op v) :
      l.app U r = W.presheaf.map (homOfLE (show l ⁻¹ᵁ U ≤ ⊤ from le_top)).op (q.appTop v) := by
    subst l
    change q.app _ (i.app U r) = _
    rw [h]
    exact ConcreteCategory.congr_hom (q.naturality _) _
  have h : f.app O₀ (parameter a O₀ (inside a) p) =
      c ((πₐ a).appTop ((Scheme.ΓSpecIso (.of k[X])).inv p)) :=
    aux (j a) (πₐ a) f (route a) _ _ _ (parameter_chart a O₀ (inside a) p)
  change Twist.coeff k (c.symm (f.app O₀ _)) = _
  rw [h,c.symm_apply_apply,Forms.projection_coordinate]

private theorem along_scalar {A W Z : Scheme.{u}} (i : A ⟶ Z)
    (p : W ⟶ A) (l : W ⟶ Z) (w : p ≫ i = l)
    (u : (pull p).obj (𝒪₁ A) ≅ (𝒪₁ W)) (v : Γ(W, ⊤))
    (hu : u.hom = (pullUnitIso p).hom ≫ scalar v)
    (U : Z.Opens) (r : Γ(Z,U)) :
    (Cartier.Direct.bring i p l w ((schemeAdj p).homEquiv _ _ u.hom)).val.app (op U)
      (i.app U r) = l.app U r * W.presheaf.map (homOfLE (le_top : l ⁻¹ᵁ U ≤ ⊤)).op v := by
  subst l
  rw [hu, Adjunction.homEquiv_naturality_right, show
    (schemeAdj p).homEquiv _ _ (pullUnitIso p).hom = toPushUnit p from pullUnitIso_transpose p]
  change (scalar v).val.app (op (p ⁻¹ᵁ i ⁻¹ᵁ U))
    ((toPushUnit p).val.app (op (i ⁻¹ᵁ U)) (i.app U r)) = _
  rw [toPushUnit_app,scalar_app]
  rfl

/-- The section on the intersection really transforms by the Laurent monomial. -/
theorem overlap_coord (d : Normal M m) (x : Sec M O₀) :
    toEdge (k := k) (localCoord d ι₀ O₀ (inside _) x) =
      toEdge (k := k) (localCoord d ι∞ O₀ (inside _) x) * T m := by
  let c := cutEquiv (Y := W₀) _ (inclusion k).preimage_opensRange
  let e := c.symm.trans (Twist.coeff k)
  let b := Effective.along j πₐ (inclusion k) route (edge m)
  have aux (a : Side.{u}) : e ((b a).val.app (op O₀) (readAt d a O₀ x)) =
      toEdge (k := k) (localCoord d a O₀ (inside _) x) * T (weight m a) := by
    rw [← local_apply d a O₀ (inside a)]
    have h := along_scalar (j a) (πₐ a) (inclusion k) (route a) (edge m a)
      (power k (weight m a)) rfl O₀ (localCoord d a O₀ (inside a) x)
    refine (congrArg e h).trans ?_
    rw [map_mul]
    exact congrArg (fun y => toEdge (k := k) (localCoord d a O₀ (inside _) x) * y)
      (show Twist.coeff k (c.symm (c (power k (weight m a)))) = T (weight m a) by
        rw [c.symm_apply_apply,power,RingEquiv.apply_symm_apply])
  have h := (aux ι₀).symm.trans ((congrArg e (at_match d O₀ x)).trans (aux ι∞))
  simpa only [weight, LaurentPolynomial.T_zero, mul_one] using h

open KaehlerDifferential
local notation "Ω₀" => sheaf k (-2)
local notation "E₀" => normalize _ (chart_compatible k (-2))

private def regularD (d : Derivation k k[X] k[X]) (V : (A₀).Opens)
    (x : Γ(A₀,V)) : Γ(A₀,V) :=
  ⟨fun q => RegularDR.germ d q.1 (x.1 q), fun q => by
    obtain ⟨B, hb, i, b, s, e⟩ := x.2 q
    refine ⟨B, hb, i, s * d b - b * d s, s ^ 2, fun t =>
      ⟨show s ^ 2 ∈ t.1.asIdeal.primeCompl from pow_mem (e t).1 _, ?_⟩⟩
    exact RegularDR.quotient_rule d t.1 b s _ (e t).2⟩

private def planeD (a : Side.{u}) : Derivation k k[X] k[X] :=
  (Forms.frame k a).compDer (D k k[X])

private def localD (a : Side.{u}) (U : (Z₀).Opens) (h : U ≤ U[a]) (x : Γ(Z₀,U)) :
    Sec Ω₀ U := (localCoord E₀ a U h).symm
      ((ringChart a U h).symm (regularD (planeD a) _ ((j a).app U x)))

private theorem local_read (a : Side.{u}) (U : (Z₀).Opens) (h : U ≤ U[a]) (x : Γ(Z₀,U)) :
    readAt E₀ a U (localD a U h x) = regularD (planeD a) _ ((j a).app U x) := by
  rw [← local_apply E₀ a U h, localD, LinearEquiv.apply_symm_apply]
  exact (ringChart a U h).apply_symm_apply _

private theorem local_rule (a : Side.{u}) (U : (Z₀).Opens) (h : U ≤ U[a]) :
    Rule (RingHom.id Γ(Z₀,U)) (localD a U h) := by
  constructor
  · intro x y
    apply (at_bij E₀ a U h).1
    rw [read_add, local_read, local_read, local_read, map_add]
    exact Subtype.ext (funext fun q => map_add (RegularDR.germ (planeD a) q.1) _ _)
  · intro x y
    apply (at_bij E₀ a U h).1
    rw [read_add,read_smul,read_smul,local_read,local_read,local_read,map_mul]
    apply Subtype.ext
    funext q
    exact (RegularDR.germ (planeD a) q.1).leibniz (((j a).app U x).1 q)
      (((j a).app U y).1 q) |>.trans (add_comm _ _)

private theorem local_res (a : Side.{u}) {U V : (Z₀).Opens}
    (i : V ⟶ U) (hu : U ≤ U[a]) (hv : V ≤ U[a]) (x : Γ(Z₀,U)) :
    (Ω₀).val.map i.op (localD a U hu x) = localD a V hv ((Z₀).presheaf.map i.op x) := by
  apply (at_bij E₀ a V hv).1
  rw [read_res,local_read,local_read]
  have e := ConcreteCategory.congr_hom ((j a).naturality i.op) x
  change (j a).app V ((Z₀).presheaf.map i.op x) = (A₀).presheaf.map ((TopologicalSpace.Opens.map (j a).base).map i).op ((j a).app U x) at e
  rw [e]
  rfl

private theorem local_param (a : Side.{u}) (U : (Z₀).Opens) (h : U ≤ U[a]) (p : k[X]) :
    localCoord E₀ a U h (localD a U h (parameter a U h p)) =
      parameter a U h (Forms.frame k a (D k k[X] p)) := by
  apply (ringChart a U h).injective
  change (j a).app U _ = (j a).app U _
  rw [local_apply,local_read,parameter_chart,parameter_chart]
  exact Subtype.ext (funext fun q => RegularDR.germ_base (planeD a) q.1 p)

local notation "ρ" => toEdge (k := k)
local notation "c[" a "]" => localCoord E₀ a O₀ (inside a)

private theorem local_edge (a : Side.{u}) (x : Γ(Z₀,O₀)) :
    ρ (c[a] (localD a O₀ (inside a) x)) * Forms.jacobian k a =
      Forms.laurentFrame k (D k L₀ (ρ x)) := by
  let f := fun x => ρ (c[a] (localD a O₀ (inside a) x)) * Forms.jacobian k a
  let g := fun x => Forms.laurentFrame k (D k L₀ (ρ x))
  have hf : Rule (ρ).toRingHom f := by
    constructor
    · intro x y
      unfold f
      rw [(local_rule a _ _).1,map_add,map_add,add_mul]
    · intro x y
      unfold f
      rw [(local_rule a _ _).2,map_add,map_smul,map_smul]
      change ρ (y * _ + x * _) * _ = ρ y * _ + ρ x * _
      rw [map_add,map_mul,map_mul, add_mul,mul_assoc,mul_assoc]
  have hg : Rule (ρ).toRingHom g := by
    constructor
    · intro x y
      unfold g
      rw [map_add,map_add,map_add]
    · intro x y
      unfold g
      rw [map_mul, Derivation.leibniz, map_add, map_smul, map_smul, add_comm]
      rfl
  have hp (p : k[X]) : f (parameter a O₀ (inside a) p) = g (parameter a O₀ (inside a) p) := by
    unfold f g
    rw [local_param, edge_param, edge_param, ← Forms.pullForm_D,
      Forms.pullForm_coordinate]
  exact fraction_ext _ (chart_fraction a O₀ (inside a)) _ f g hf hg (fun _ => hp _) (hp _) x

private theorem agree_edge (x : Γ(Z₀,O₀)) :
    localD ι₀ O₀ (inside _) x = localD ι∞ O₀ (inside _) x := by
  apply c[ι₀].injective
  apply (ρ).injective
  have e := (local_edge ι₀ x).trans (local_edge ι∞ x).symm
  rw [Forms.jacobian_zero, mul_one, Forms.jacobian_infinity] at e
  exact e.trans (overlap_coord E₀ _).symm

private theorem within {U : (Z₀).Opens} (h : U ≤ U[ι₀]) (g : U ≤ U[ι∞]) :
    U ≤ O₀ := by
  have range : (πₐ ι₀).opensRange = j ι₀ ⁻¹ᵁ U[ι∞] :=
    (Scheme.Hom.opensRange_comp_of_isIso (overlapIso k).hom
      (Limits.pullback.fst (j ι₀) (j ι∞))).trans
      (IsOpenImmersion.opensRange_pullback_fst_of_right _ _)
  change U ≤ (πₐ ι₀ ≫ j ι₀).opensRange
  rw [Scheme.Hom.opensRange_comp, range, Scheme.Hom.image_preimage_eq_opensRange_inter]
  exact le_inf h g

private theorem agree_local (a b : Side.{u}) (U : (Z₀).Opens)
    (h : U ≤ U[a]) (g : U ≤ U[b]) (x : Γ(Z₀,U)) :
    localD a U h x = localD b U g x := by
  have aux (h : U ≤ U[ι₀]) (g : U ≤ U[ι∞]) : localD ι₀ U h x = localD ι∞ U g x := by
    let i := homOfLE (within h g)
    have hp (p : k[X]) : localD ι₀ U h (parameter ι₀ U h p) =
        localD ι∞ U g (parameter ι₀ U h p) := by
      rw [← param_res ι₀ i (inside _) h, ← local_res ι₀ i (inside _),
        ← local_res ι∞ i (inside _), agree_edge]
    exact fraction_ext _ (chart_fraction ι₀ U h) _ _ _ (local_rule ι₀ U h)
      (local_rule ι∞ U g) (fun _ => hp _) (hp _) x
  cases a <;> cases b
  · rfl
  · exact aux h g
  · exact (aux g h).symm
  · rfl

private theorem assembleD (U : (Z₀).Opens) (x : Γ(Z₀,U)) :
    ∃ y : Sec Ω₀ U, ∀ (a : Side.{u}) (V : (Z₀).Opens) (i : V ⟶ U) (hv : V ≤ U[a]),
      (Ω₀).val.map i.op y = localD a V hv ((Z₀).presheaf.map i.op x) := by
  let A := GLCAffineCartier.Forms.atlas k
  let V := fun i : A.Index U => i.val
  let r : ∀ i, V i ⟶ U := fun i => homOfLE i.2.1
  let a := fun i : A.Index U => Classical.choose (show ∃ a, V i ≤ U[a] from i.2.2)
  have h (i : A.Index U) : V i ≤ U[a i] := Classical.choose_spec i.2.2
  let t := fun i => localD (a i) (V i) (h i) ((Z₀).presheaf.map (r i).op x)
  have hc : TopCat.Presheaf.IsCompatible ((SheafOfModules.toSheaf _).obj Ω₀).val V t := by
    intro i l
    let b : V i ⊓ V l ⟶ V i := homOfLE inf_le_left
    let c : V i ⊓ V l ⟶ V l := homOfLE inf_le_right
    change (Ω₀).val.map b.op (t i) = (Ω₀).val.map c.op (t l)
    unfold t
    rw [local_res _ b _ (inf_le_left.trans (h i)),
      local_res _ c _ (inf_le_right.trans (h l))]
    have twice {B C : (Z₀).Opens} (ji : B ⟶ U) (l : C ⟶ B) :
        (Z₀).presheaf.map l.op ((Z₀).presheaf.map ji.op x) =
          (Z₀).presheaf.map (l ≫ ji).op x :=
      (ConcreteCategory.congr_hom ((Z₀).presheaf.map_comp ji.op l.op) x).symm
    rw [twice, twice]
    exact agree_local _ _ _ _ _ _
  obtain ⟨y, hy, _⟩ := TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf _).obj Ω₀)
    V U r (A.covers U) t hc
  refine ⟨y, fun b W i hw => ?_⟩
  let l : A.Index U := ⟨W, leOfHom i, b, hw⟩
  exact (show (Ω₀).val.map i.op y = t l from hy l).trans (agree_local _ b W _ hw _)

private def gluedD (U : (Z₀).Opens) (x : Γ(Z₀,U)) := (assembleD U x).choose

private theorem glued_res {U V : (Z₀).Opens} (i : V ⟶ U) (x : Γ(Z₀,U)) :
    gluedD V ((Z₀).presheaf.map i.op x) = (Ω₀).val.map i.op (gluedD U x) := by
  apply (GLCAffineCartier.Forms.atlas k).detect (N := Ω₀) (U := V)
  rintro W j' ⟨a,ha⟩
  unfold gluedD
  rw [GLCAffineCartier.Forms.Patches.twice, (assembleD _ _).choose_spec a _ _ ha,
    (assembleD _ _).choose_spec a _ _ ha]
  exact congrArg (localD _ _ _) (ConcreteCategory.congr_hom
    ((Z₀).presheaf.map_comp i.op j'.op) x).symm

private theorem glued_local (a : Side.{u}) (U : (Z₀).Opens) (h : U ≤ U[a]) (x : Γ(Z₀,U)) :
    gluedD U x = localD a U h x := by
  have e := (assembleD U x).choose_spec a U (𝟙 U) h
  rw [show (𝟙 U).op = 𝟙 (op U) from rfl, (Ω₀).val.map_id, (Z₀).presheaf.map_id] at e
  exact e

/-- The relative differential on the actual twist −2. No characteristic restriction. -/
def signedDifferential : Relative k Ω₀ where
  app U := AddMonoidHom.mk' (gluedD U) (by
    intro x y
    apply (GLCAffineCartier.Forms.atlas k).detect (N := Ω₀) (U := U)
    rintro V i ⟨a,h⟩
    rw [map_add, ← glued_res, ← glued_res, ← glued_res, map_add,
      glued_local a _ h, glued_local a _ h, glued_local a _ h, (local_rule a V h).1])
  res i x := glued_res i x
  mul U x y := by
    change gluedD U (x*y) = y • gluedD U x + x • gluedD U y
    apply (GLCAffineCartier.Forms.atlas k).detect (N := Ω₀) (U := U)
    rintro V i ⟨a,h⟩
    rw [map_add, (Ω₀).val.map_smul, (Ω₀).val.map_smul, ← glued_res, ← glued_res,
      ← glued_res, map_mul, glued_local a _ h, glued_local a _ h, glued_local a _ h]
    exact (local_rule a V h).2 _ _
  constant a U h x c hc := by
    have e : x = parameter a U h (C c) :=
      (ringChart a U h).injective (hc.trans (parameter_chart a U h _).symm)
    change gluedD U x = 0
    apply (localCoord E₀ a U h).injective
    rw [glued_local a _ h, e, local_param, map_zero,
      show D k k[X] (C c) = 0 from (D k k[X]).map_algebraMap c, map_zero, map_zero]

local notation "δ₀" => signedDifferential (k := k)
local notation "𝒜" => GLCAffineCartier.Forms.atlas k

/-- On every chart subopen, the polynomial formula uses the actual Kähler frame. -/
theorem signed_polynomial (a : Side.{u}) (U : (Z₀).Opens) (h : U ≤ U[a]) (p : k[X]) :
    localCoord E₀ a U h ((δ₀).app U (parameter a U h p)) =
      parameter a U h (Forms.frame k a (D k k[X] p)) := by
  change localCoord E₀ a U h (gluedD U _) = _
  rw [glued_local a _ h, local_param]

/-- The signed differential on the actual intersection is the Laurent differential. -/
theorem signed_edge (x : Γ(Z₀,O₀)) :
    ρ (c[ι₀] ((δ₀).app O₀ x)) = Forms.laurentFrame k (D k L₀ (ρ x)) := by
  change ρ (c[ι₀] (gluedD O₀ x)) = _
  rw [glued_local ι₀ _ (inside _), ← local_edge ι₀, Forms.jacobian_zero, mul_one]

private theorem signed_free (a : Side.{u}) (U : (Z₀).Opens) (h : U ≤ U[a]) :
    Function.Bijective (fun r : Γ(Z₀,U) => r • (δ₀).app U (parameter a U h X)) := by
  apply cancel_bij _ _ (localCoord E₀ a U h).bijective
  simp only [Function.comp_def, map_smul, signed_polynomial, smul_eq_mul]
  cases a
  · simp only [Forms.frame,polynomialEquiv_D,derivative_X,map_one,mul_one]
    exact Function.bijective_id
  · simp only [Forms.frame,LinearEquiv.trans_apply,polynomialEquiv_D,derivative_X,
      LinearEquiv.neg_apply,map_neg,map_one,mul_neg,mul_one]
    exact neg_involutive.bijective

private theorem signed_generator (U : (Z₀).Opens) (hu : (𝒜).small U) (x : Sec Ω₀ U) :
    ∃ a f : Γ(Z₀, U), a • (δ₀).app U f = x := by
  obtain ⟨s, hs⟩ := hu
  obtain ⟨a, ha⟩ := (signed_free s U hs).2 x
  exact ⟨a, parameter s U hs X, ha⟩

variable (δ : Relative k N)

private theorem signed_factor (U : (Z₀).Opens) (hu : (𝒜).small U) :
    ∃ l : Sec Ω₀ U →ₗ[Γ(Z₀, U)] Sec N U, ∀ a, l ((δ₀).app U a) = δ.app U a := by
  obtain ⟨s, hs⟩ := hu
  let t := parameter s U hs
  let e : Γ(Z₀, U) ≃ₗ[Γ(Z₀, U)] Sec Ω₀ U :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ ((δ₀).app U (t X)))
      (signed_free s U hs)
  let l := (LinearMap.toSpanSingleton _ _ (δ.app U (t X))).comp e.symm.toLinearMap
  have hx : l ((δ₀).app U (t X)) = δ.app U (t X) := by
    have he : e 1 = (δ₀).app U (t X) := one_smul _ _
    rw [← he]
    change e.symm (e 1) • δ.app U (t X) = _
    rw [e.symm_apply_apply, one_smul]
  have hr : Rule (RingHom.id Γ(Z₀, U)) (fun a => l ((δ₀).app U a)) := by
    constructor
    · intro a b
      dsimp only
      rw [map_add, map_add]
    · intro a b
      dsimp only
      rw [(δ₀).mul, map_add, map_smul, map_smul]
      rfl
  have hc (c : k) : l ((δ₀).app U (t (C c))) = δ.app U (t (C c)) := by
    have h := parameter_chart s U hs (C c)
    exact (congrArg l ((δ₀).constant s U hs _ c h)).trans
      ((map_zero l).trans (δ.constant s U hs _ c h).symm)
  exact ⟨l, fraction_ext t (chart_fraction s U hs) (RingHom.id Γ(Z₀, U)) _ _ hr
    ⟨map_add _, δ.mul U⟩ hc hx⟩

/-- Every relative derivation into any sheaf of modules factors uniquely
through the differential of the glued scalar form line. -/
theorem signed_universal : ∃! u : Ω₀ ⟶ N, ∀ U a,
    u.val.app (op U) ((δ₀).app U a) = δ.app U a := by
  choose L hL using signed_factor δ
  have nat {U V : (Z₀).Opens} (i : V ⟶ U) (hu : (𝒜).small U) (hv : (𝒜).small V)
      (x : Sec Ω₀ U) : N.val.map i.op (L U hu x) = L V hv ((Ω₀).val.map i.op x) := by
    obtain ⟨a, f, rfl⟩ := signed_generator U hu x
    rw [map_smul, hL, N.val.map_smul, (Ω₀).val.map_smul, ← (δ₀).res, ← δ.res, map_smul, hL]
  let m := (𝒜).morphism L nat
  have hm (U : (Z₀).Opens) (a : Γ(Z₀, U)) : m.val.app (op U) ((δ₀).app U a) = δ.app U a := by
    apply (𝒜).detect (N := N) (U := U)
    intro V i hv
    rw [← PresheafOfModules.naturality_apply, ← (δ₀).res, ← δ.res]
    exact ((𝒜).on_patch L nat V hv _).trans (hL V hv _)
  refine ⟨m, hm, ?_⟩
  intro n hn
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change n.val.app (op U) x = m.val.app (op U) x
  apply (𝒜).detect (N := N) (U := U)
  intro V i hv
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply]
  obtain ⟨a, f, h⟩ := signed_generator V hv ((Ω₀).val.map i.op x)
  rw [← h, map_smul, map_smul, hn, hm]

open Cohomology (underlying)

/-- An ordinary connection with any module sheaf representing the tensor target.
The additive arrow and the Leibniz law are required on all opens. -/
def IsConnection (d : underlying M ⟶ underlying N) : Prop :=
  ∃ β : Bilinear Ω₀ M N, IsTensor β ∧ ∀ U (r : Γ(Z₀,U)) (x : Sec M U),
    d.val.app (op U) (r • x) = β.app U ((δ₀).app U r) x + r •
      (show Sec N U from d.val.app (op U) x)

def act (d : underlying M ⟶ underlying N) (f : N ⟶ P) (U : (Z₀).Opens)
    (x : Sec M U) : Sec P U := f.val.app (op U) (d.val.app (op U) x)

private theorem action_res (d : underlying M ⟶ underlying N) (f : N ⟶ P)
    {U V : (Z₀).Opens} (i : V ⟶ U) (x : Sec M U) :
    P.val.map i.op (act d f U x) = act d f V (M.val.map i.op x) := by
  unfold act
  rw [← PresheafOfModules.naturality_apply]
  exact congrArg (f.val.app (op V)) (ConcreteCategory.congr_hom (d.val.naturality i.op) x).symm

private theorem coordinate_law (e : Normal M m) (t : Normal P (-2 + m))
    (d : underlying M ⟶ underlying N) (hd : IsConnection d) :
    ∃ f : N ≅ P, ∀ (a : Side.{u}) (U : (Z₀).Opens) (h : U ≤ U[a]) (r : Γ(Z₀,U)) (x : Sec M U),
      localCoord t a U h (act d f.hom U (r • x)) =
        localCoord E₀ a U h ((δ₀).app U r) * localCoord e a U h x +
          r * localCoord t a U h (act d f.hom U x) := by
  obtain ⟨β,hβ,hL⟩ := hd
  obtain ⟨b,ht,hb⟩ := tensor_normal E₀ e t
  let f := tensor_unique hβ ht
  have hf : ∀ U w x, f.hom.val.app (op U) (β.app U w x) = b.app U w x :=
    (hβ P b).exists.choose_spec
  refine ⟨f, fun a U h r x => ?_⟩
  have mul (w : Sec Ω₀ U) :
      localCoord t a U h (b.app U w x) = localCoord E₀ a U h w * localCoord e a U h x := by
    apply (ringChart a U h).injective
    change (j a).app U _ = (j a).app U _
    rw [map_mul,local_apply,local_apply,local_apply,hb]
  unfold act
  rw [hL, map_add, map_smul, hf, map_add, map_smul, mul]
  rfl

private theorem chart_potential (e : Normal M m) (t : Normal P n)
    (d : underlying M ⟶ underlying N) (f : N ⟶ P) (a : Side.{u}) :
    ∃ p : k[X], localCoord t a O₀ (inside a)
      (act d f O₀ ((localCoord e a O₀ (inside a)).symm 1)) =
        parameter a O₀ (inside a) p := by
  let v := (localCoord e a U[a] le_rfl).symm 1
  let i := homOfLE (inside (k := k) a)
  obtain ⟨p,hp⟩ := chart_poly a (localCoord t a U[a] le_rfl (act d f U[a] v))
  have hv : M.val.map i.op v = (localCoord e a O₀ (inside a)).symm 1 := by
    apply (localCoord e a O₀ (inside a)).injective
    rw [coord_res e a i le_rfl, LinearEquiv.apply_symm_apply]
    rw [LinearEquiv.apply_symm_apply,map_one]
  refine ⟨p, ?_⟩
  rw [← hv, ← action_res, coord_res t a i le_rfl, hp, param_res a i le_rfl (inside a)]

def edgeValue (e : Normal M m) (a : Side.{u}) (x : Sec M O₀) :=
  ρ (localCoord e a O₀ (inside _) x)

/-- The actual connection, evaluated on the common open, in both normalized chart
frames. The target comparison is an isomorphism, and both potentials are regular. -/
theorem chart_law (e : Normal M m) (t : Normal P (-2 + m))
    {d : underlying M ⟶ underlying N} (hd : IsConnection d) :
    ∃ (f : N ≅ P) (w : Side.{u} → Ω[k[X]⁄k]), ∀ a (x : Sec M O₀),
      edgeValue t a (act d f.hom O₀ x) * Forms.jacobian k a =
        Forms.laurentFrame k (Connection.nabla k
          (Forms.pullForm k (Forms.chartRing k a) (w a)) (edgeValue e a x)) := by
  obtain ⟨f,hf⟩ := coordinate_law e t d hd
  choose p hp using chart_potential e t d f.hom
  refine ⟨f, fun a => (Forms.frame k a).symm (p a), ?_⟩
  intro a x
  let l := localCoord e a O₀ (inside a)
  let r := l x
  have he : r • l.symm 1 = x := by
    apply l.injective
    rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
  have h := hf a O₀ (inside a) r (l.symm 1)
  rw [he,show localCoord e a O₀ (inside a) (l.symm 1) = 1 from l.apply_symm_apply _,
    mul_one, hp a] at h
  have h' : ρ (c[a] ((δ₀).app O₀ r)) * Forms.jacobian k a =
      Forms.laurentFrame k (D k L₀ (ρ r)) := by
    change ρ (c[a] (gluedD O₀ r)) * _ = _
    rw [glued_local a _ (inside a),local_edge]
  rw [edgeValue, h, map_add, map_mul, edge_param, add_mul, h', Connection.nabla_apply,
    map_add, map_smul, Forms.pullForm_coordinate, LinearEquiv.apply_symm_apply, mul_assoc]
  rfl

/-- Local connection forms compatible for *all* Laurent sections,
obtained from the global sheaf operator. -/
theorem extract_forms (e : Normal M m) {d : underlying M ⟶ underlying N}
    (hd : IsConnection d) : ∃ a b, Connection.Compatible k m a b := by
  let t := normalize _ (chart_compatible k (-2 + m))
  obtain ⟨f,w,hw⟩ := chart_law e t hd
  refine ⟨w ι₀,w ι∞,fun s => ?_⟩
  obtain ⟨x,hx⟩ : ∃ x : Sec M O₀, edgeValue e ι∞ x = s :=
    ((ρ).surjective.comp (localCoord e ι∞ O₀ (inside _)).surjective) s
  have h : (LogClass.transition k m).val * s = edgeValue e ι₀ x := by
    rw [show (LogClass.transition k m).val = T m from LogClass.entry_one k m,
      ← hx,mul_comm]
    exact (overlap_coord e x).symm
  apply (Forms.laurentFrame k).injective
  rw [h, ← hw, map_smul, ← hx, ← hw, Forms.jacobian_zero, Forms.jacobian_infinity,
    smul_eq_mul, mul_one, show (LogClass.transition k m).val = T m from LogClass.entry_one k m]
  unfold edgeValue
  rw [overlap_coord t, LaurentPolynomial.T_add, ← mul_assoc, mul_comm (T m : L₀), mul_assoc]

theorem residue_obstruction (h : Line M) {d : underlying M ⟶ underlying N}
    (hd : IsConnection d) : LogClass.twistClass k (degree h) = 0 := by
  obtain ⟨f,hf⟩ := (twist_iff M _).mp (iso_degree h)
  obtain ⟨_,_,hp⟩ := extract_forms (normalize f hf) hd
  exact Connection.class_zero k hp

theorem degree_zero [CharZero k] (h : Line M) {d : underlying M ⟶ underlying N}
    (hd : IsConnection d) : degree h = 0 := by
  apply (show (degree h : k) = 0 ↔ degree h = 0 from Int.cast_eq_zero).mp
  rw [← LogClass.class_residue, residue_obstruction h hd, map_zero]

local notation "R₀" => Effective.along j πₐ (inclusion k) route (edge 0)
local notation "𝒪₀" => (𝒪₁ Z₀)

private theorem to_unit (a : Side.{u}) : toPushUnit (j a) ≫ R₀ a = toPushUnit (inclusion k) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (R₀ a).val.app (op U) ((toPushUnit (j a)).val.app (op U) x) =
    (toPushUnit (inclusion k)).val.app (op U) x
  rw [toPushUnit_app, toPushUnit_app]
  have eq := along_scalar (j a) (πₐ a) (inclusion k) (route a) (edge 0 a)
    (power k (weight 0 a)) rfl U x
  rw [show weight 0 a = 0 by cases a <;> rfl, power, LaurentPolynomial.T_zero,
    map_one, map_one, mul_one] at eq
  exact eq

private def unitNormal : Normal 𝒪₀ 0 where
  coord a := pullUnitIso (j a)
  match_eq := by
    apply Iso.ext
    apply ((schemeAdj (inclusion k)).homEquiv _ _).injective
    rw [common_transpose,common_transpose]
    have h (a : Side.{u}) : leg j (fun i => pullUnitIso (j i)) a = toPushUnit (j a) :=
      pullUnitIso_transpose _
    rw [h,h,to_unit,to_unit]

/-- In a degree-zero normalization, the two unit generators glue to an actual frame. -/
def trivialization (e : Normal M 0) : 𝒪₀ ≅ M :=
  paired unitNormal ≪≫ (paired e).symm

theorem trivialization_read (e : Normal M 0) (a : Side.{u}) (U : (Z₀).Opens)
    (r : Γ(Z₀,U)) :
    readAt e a U ((trivialization e).hom.val.app (op U) r) = (j a).app U r := by
  have he : (paired e).inv ≫ leg j e.coord a = Effective.pr R₀ a := by
    rw [Iso.inv_comp_eq]
    exact (comparison_proj j πₐ (inclusion k) route (edge 0) e.coord e.match_eq a).symm
  have hf : (trivialization e).hom ≫ leg j e.coord a = toPushUnit (j a) := by
    rw [trivialization, Iso.trans_hom, Iso.symm_hom, Category.assoc, he]
    exact (comparison_proj j πₐ (inclusion k) route (edge 0) unitNormal.coord
      unitNormal.match_eq a).trans (pullUnitIso_transpose _)
  exact (congrArg (fun g : 𝒪₀ ⟶ (push (j a)).obj (𝒪₁ A₀) => g.val.app (op U) r) hf).trans
    (toPushUnit_app _ _ _)

private theorem product_zero (t : Normal N n) (e : Normal M 0) :
    ∃ b : Bilinear N M N, IsTensor b ∧ ∀ U x y a,
      readAt t a U (b.app U x y) = readAt t a U x * readAt e a U y := by
  have h := tensor_normal (P := N) t e
  rw [add_zero] at h
  exact h t

set_option maxHeartbeats 950000 in
private theorem unit_tensor (e : Normal M 0) :
    ∃ b : Bilinear Ω₀ M Ω₀, IsTensor b ∧ ∀ U w (r : Γ(Z₀,U)),
      b.app U w ((trivialization e).hom.val.app (op U) r) = r • w := by
  obtain ⟨b,hb,h⟩ := product_zero E₀ e
  refine ⟨b,hb,?_⟩
  intro U w r
  apply read_joint E₀
  intro a
  rw [h,trivialization_read,read_smul,mul_comm]

/-- In the glued frame, the given connection is the relative differential on all opens.
The isomorphism of targets is the tensor comparison for that frame. -/
theorem in_frame (e : Normal M 0) {d : underlying M ⟶ underlying N}
    (hd : IsConnection d) :
    ∃ (β : Bilinear Ω₀ M N) (f : N ≅ Ω₀), IsTensor β ∧
      (∀ U w (r : Γ(Z₀,U)), f.hom.val.app (op U)
        (β.app U w ((trivialization e).hom.val.app (op U) r)) = r • w) ∧
      ∀ U (r : Γ(Z₀,U)), act d f.hom U ((trivialization e).hom.val.app (op U) r) =
        (δ₀).app U r := by
  obtain ⟨β,hβ,hL⟩ := hd
  obtain ⟨b,hb,hm⟩ := unit_tensor e
  let f := tensor_unique hβ hb
  have hf : ∀ U w x, f.hom.val.app (op U) (β.app U w x) = b.app U w x :=
    (hβ Ω₀ b).exists.choose_spec
  refine ⟨β,f,hβ,fun U w r => (hf _ _ _).trans (hm U w r),?_⟩
  intro U r
  let v := (trivialization e).hom
  let u := fun V : (Z₀).Opens => v.val.app (op V) (1 : Γ(Z₀,V))
  have hz : act d f.hom ⊤ (u ⊤) = 0 := Sections.global_negative k (by decide : (-2 : ℤ) < 0) _
  let i := homOfLE (show U ≤ ⊤ from le_top)
  have hu : M.val.map i.op (u ⊤) = u U := by
    unfold u
    rw [← PresheafOfModules.naturality_apply]
    exact congrArg (v.val.app (op U)) (map_one ((Z₀).presheaf.map i.op).hom)
  have zero : act d f.hom U (u U) = 0 := by
    rw [← hu, ← action_res, hz, map_zero]
  have eq : v.val.app (op U) r = r • u U := by
    have h := (v.val.app (op U)).hom.map_smul r (1 : Γ(Z₀,U))
    exact (congrArg (v.val.app (op U)) (mul_one r).symm).trans h
  change act d f.hom U (v.val.app (op U) r) = _
  rw [eq]
  unfold act at zero ⊢
  rw [hL, map_add, map_smul, zero, smul_zero, add_zero, hf]
  exact (hm U _ 1).trans (one_smul _ _)

def plain : underlying 𝒪₀ ⟶ underlying Ω₀ :=
  ⟨{ app := fun U => AddCommGrp.ofHom ((δ₀).app U.unop)
     naturality := by
       intro U V i
       apply ConcreteCategory.hom_ext
       exact fun x => (δ₀).res i.unop x }⟩

private def plainIn (e : Normal M 0) : underlying M ⟶ underlying Ω₀ :=
  (SheafOfModules.toSheaf _).map (trivialization e).inv ≫ plain

private theorem plain_connection (e : Normal M 0) : IsConnection (plainIn e) := by
  obtain ⟨b,hb,hm⟩ := unit_tensor e
  refine ⟨b,hb,fun U r x => ?_⟩
  let u := (trivialization e).inv
  change (δ₀).app U (u.val.app (op U) (r • x)) =
    b.app U ((δ₀).app U r) x + r • (δ₀).app U (u.val.app (op U) x)
  have h := hm U ((δ₀).app U r) (u.val.app (op U) x)
  rw [show (trivialization e).hom.val.app (op U) (u.val.app (op U) x) = x from
    iso_cancel (trivialization e).symm U x] at h
  have eq : u.val.app (op U) (r • x) = r * (show Γ(Z₀,U) from u.val.app (op U) x) :=
    (u.val.app (op U)).hom.map_smul r x
  rw [eq, (δ₀).mul,h]

theorem connection_iff [CharZero k] (h : Line M) :
    (∃ (N : (Z₀).Modules) (d : underlying M ⟶ underlying N), IsConnection d) ↔ degree h = 0 := by
  constructor
  · rintro ⟨_,_,hd⟩
    exact degree_zero h hd
  · intro hz
    obtain ⟨f,hf⟩ := (twist_iff M 0).mp ((degree_eq h 0).mp hz)
    exact ⟨_,_,plain_connection (normalize f hf)⟩

/-- Horizontal triviality as an equation of actual abelian sheaf arrows. -/
theorem horizontal_trivial [CharZero k] (h : Line M) {d : underlying M ⟶ underlying N}
    (hd : IsConnection d) :
    ∃ (v : 𝒪₀ ≅ M) (f : N ≅ Ω₀),
      (SheafOfModules.toSheaf _).map v.hom ≫ d ≫
        (SheafOfModules.toSheaf _).map f.hom = plain := by
  obtain ⟨g,hg⟩ := (twist_iff M 0).mp ((degree_eq h 0).mp (degree_zero h hd))
  let e := normalize g hg
  obtain ⟨_,f,_,_,hf⟩ := in_frame e hd
  refine ⟨trivialization e,f,?_⟩
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  exact hf U.unop

end
end GLCProjectiveGlobal
