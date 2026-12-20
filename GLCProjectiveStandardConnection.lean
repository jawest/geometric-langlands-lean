import GLCProjectiveShiftProduct
import GLCTwoChartReverseDescent
import GLCAffineCartierRecoveredTensor

/-!
## Relative connections on standard binary Proj

Transport along the scheme isomorphism over Spec k. The signed form
line becomes the graded shift −2. Test constants in the coordinates
of the two standard basic opens. The universal property allows every
target module sheaf. The source of a connection need only be locally
free of rank one on the two standard charts, without chosen frames.

On the overlap use the infinity-to-zero transition. Its logarithmic
derivative is a section of shift −2 on Proj. The Čech residue uses
the coordinate on the glued scheme via the actual comparison.
-/

namespace GLCProjectiveGlobal.OnProj
open CategoryTheory Opposite AlgebraicGeometry GLCSchemeModulePullback
open GLCAffineCartier.Regular
open GLCAffineCartier.Forms (Bilinear IsTensor functions)
open GLC1.ProjectiveLine TwoChart Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option maxRecDepth 1600
set_option quotPrecheck false
variable {X Y : Scheme.{u}} {k : Type u} [Field k]
local notation "P₀" => Standard.ProjLine k
local notation "L₀" => model k
local notation "E₀" => Standard.comparison k
local notation "F₀" => (Standard.comparison k).hom
local notation "Ω₀" => Equalizer.sheaf k (-2)
local notation "Ω₁" => Shift.sheaf k (-2)
local notation "O₀" => functions (model k)
local notation "O₁" => functions (Standard.ProjLine k)
local notation "J₀" => SheafOfModules.toSheaf (model k).ringCatSheaf
local notation "J₁" => SheafOfModules.toSheaf (Standard.ProjLine k).ringCatSheaf

section
variable (e : X ≅ Y)

theorem cover_opens (V : X.Opens) : ∃ U : Y.Opens, e.hom ⁻¹ᵁ U = V := by
  refine ⟨e.inv ⁻¹ᵁ V, ?_⟩
  change (e.hom ≫ e.inv) ⁻¹ᵁ V = V
  rw [e.hom_inv_id]
  rfl

theorem reflect_le {U V : Y.Opens} (h : e.hom ⁻¹ᵁ U ≤ e.hom ⁻¹ᵁ V) : U ≤ V := by
  have g : (e.inv ≫ e.hom) ⁻¹ᵁ U ≤ (e.inv ≫ e.hom) ⁻¹ᵁ V :=
    (TopologicalSpace.Opens.map e.inv.base).monotone h
  rw [e.inv_hom_id] at g
  exact g

theorem reindex (B : X.Opens → Type u) (s : ∀ U : Y.Opens, B (e.hom ⁻¹ᵁ U)) :
    ∃ t : ∀ V, B V, ∀ U, t (e.hom ⁻¹ᵁ U) = s U := by
  have aux (V : X.Opens) : ∃ t : B V, ∀ (U : Y.Opens) (h : e.hom ⁻¹ᵁ U = V),
      t = h ▸ s U := by
    obtain ⟨U, rfl⟩ := cover_opens e V
    refine ⟨s U, fun A h => ?_⟩
    obtain rfl : A = U := le_antisymm (reflect_le e h.le) (reflect_le e h.ge)
    rfl
  choose t ht using aux
  exact ⟨t, fun U => ht _ U rfl⟩

theorem rings (U : Y.Opens) : Function.Bijective (e.hom.app U) :=
  ConcreteCategory.bijective_of_isIso _

def round : push e.hom ⋙ push e.inv ≅ 𝟭 X.Modules :=
  (GLCSchemeModuleComposition.pushCompIso _ _).symm ≪≫ eqToIso (congrArg push e.hom_inv_id)

def modules : X.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (push e.hom) (push e.inv) (round e).symm (round e.symm)

def functionsIso : functions Y ≅ (push e.hom).obj (functions X) := by
  haveI : IsIso (toPushUnit e.hom) := by
    apply GLCAffineCartier.Signed.patch_iso (GLCAffineCartier.Forms.Patches.mk
      (fun _ => True) (fun _ _ => trivial) (fun z => ⟨⊤, trivial, trivial⟩))
    intro U _
    change Function.Bijective (fun x : Γ(Y, U) => (toPushUnit e.hom).val.app (op U) x)
    simp only [toPushUnit_app]
    exact rings e U
  exact asIso (toPushUnit e.hom)

end

section
variable (e : X ≅ Y) {M N : X.Modules}

/-- Recover an additive sheaf map on the source by its action on all inverse-image opens. -/
theorem back_add (d : underlying ((push e.hom).obj M) ⟶ underlying ((push e.hom).obj N)) :
    ∃ g : underlying M ⟶ underlying N, ∀ U (x : Sec M (e.hom ⁻¹ᵁ U)),
      g.val.app (op (e.hom ⁻¹ᵁ U)) x = d.val.app (op U) x := by
  obtain ⟨t, ht⟩ := reindex e (fun V => Sec M V →+ Sec N V)
    (fun U => (d.val.app (op U)).hom)
  refine ⟨⟨{app := fun V => AddCommGrp.ofHom (t V.unop), naturality := ?_}⟩, ?_⟩
  · rintro ⟨V⟩ ⟨W⟩ i
    obtain ⟨U, rfl⟩ := cover_opens e V
    obtain ⟨T, rfl⟩ := cover_opens e W
    let j : T ⟶ U := homOfLE (reflect_le e (leOfHom i.unop))
    apply ConcreteCategory.hom_ext
    intro x
    change t (e.hom ⁻¹ᵁ T) (M.val.map i x) = N.val.map i (t (e.hom ⁻¹ᵁ U) x)
    rw [ht, ht]
    exact CategoryTheory.congr_fun (d.val.naturality j.op) x
  · intro U x
    exact DFunLike.congr_fun (ht U) x

theorem read_functions (U : Y.Opens) (x : Γ(Y, U)) :
    (functionsIso e).hom.val.app (op U) x = e.hom.app U x :=
  toPushUnit_app e.hom U x

end

section
open GLCAffineBundle GLCSchemeModuleComposition

/-- Local finite freeness and rank one at every prime of both standard affine charts. -/
def Line (M : (Standard.ProjLine k).Modules) : Prop :=
  ∀ i : Side.{u}, let A := (pull (Standard.inclusion k (Standard.index i))).obj M
                  LocallyFree A ∧ ∀ p, rank (Polynomial k) A p = 1

variable {M : (Standard.ProjLine k).Modules}

theorem line_pull (h : Line M) : GLCProjectiveGlobal.Line ((pull F₀).obj M) :=
  GLCProjectiveDegree.isLine_of_frames (D := restrict ((pull F₀).obj M)) (fun i =>
    (pullCompIso (chartMap k i) F₀).app M ≪≫
    eqToIso (congrArg (fun f => (pull f).obj M) (Standard.comparison_chart k i)) ≪≫
    GLCProjectiveDegree.affineFrame _ (h i).1 (h i).2)

def indexOf (h : Line M) : ℤ := degree (line_pull h)

def roundPull (e : X ≅ Y) : pull e.hom ⋙ push e.hom ≅ 𝟭 Y.Modules :=
  isoWhiskerRight ((schemeAdj e.hom).leftAdjointUniq (modules e).symm.toAdjunction)
    (push e.hom) ≪≫ round e.symm

/-- The geometric degree is detected by the sheaves of shifted homogeneous pieces. -/
theorem index_iff (h : Line M) (n : ℤ) :
    indexOf h = n ↔ Nonempty (M ≅ Shift.sheaf k n) := by
  rw [indexOf, degree_eq]
  constructor
  · rintro ⟨e⟩
    exact ⟨((roundPull E₀).app M).symm ≪≫ (push F₀).mapIso e ≪≫ Shift.direct k n⟩
  · rintro ⟨e⟩
    exact ⟨(pull F₀).mapIso e ≪≫ Shift.pullTwist k n⟩

end

section
open GLCAffineCartier.Forms (poly)
open ShiftProduct (chart)
variable {N : (Standard.ProjLine k).Modules}

/-- A derivation over k on Proj, testing constants on opens inside each standard chart. -/
structure Relative (N : (Standard.ProjLine k).Modules) where
  app : ∀ U : (P₀).Opens, Γ(P₀, U) →+ Sec N U
  res : ∀ {U V : (P₀).Opens} (i : V ⟶ U) x, app V ((P₀).presheaf.map i.op x) =
    N.val.map i.op (app U x)
  mul : ∀ U x y, app U (x*y) = y • app U x + x • app U y
  constant : ∀ (s : Side.{u}) (U : (P₀).Opens), (U : Set P₀) ⊆ Set.range (chart k s).base →
    ∀ x c, (chart k s).app U x = poly (chart k s ⁻¹ᵁ U) (Polynomial.C c) → app U x = 0

theorem in_chart (s : Side.{u}) (U : (P₀).Opens) :
    (U : Set P₀) ⊆ Set.range (chart k s).base ↔
    F₀ ⁻¹ᵁ U ≤ (chartMap k s).opensRange := by
  constructor
  · intro h x hx
    obtain ⟨y, hy⟩ := h (show (F₀).base x ∈ U from hx)
    exact ⟨y, (F₀).isOpenEmbedding.injective hy⟩
  · intro h y hy
    have eq : (F₀).base ((E₀).inv.base y) = y :=
      congrArg (fun f : P₀ ⟶ P₀ => f.base y) (E₀).inv_hom_id
    obtain ⟨x, hx⟩ := h (show (E₀).inv.base y ∈ F₀ ⁻¹ᵁ U from show (F₀).base ((E₀).inv.base y) ∈ U by rw [eq];exact hy)
    exact ⟨x, (congrArg (F₀).base hx).trans eq⟩

end

section
/-- The signed relative differential transported to the graded shift −2. -/
def differential : Relative (Shift.sheaf k (-2)) where
  app U := ((Shift.direct k (-2)).hom.val.app (op U)).hom.toAddMonoidHom.comp
    ((signedDifferential.app (F₀ ⁻¹ᵁ U)).comp ((F₀).app U).hom.toAddMonoidHom)
  res := by
    intro U V i x
    let j := (TopologicalSpace.Opens.map (F₀).base).map i
    change (Shift.direct k (-2)).hom.val.app (op V)
      (signedDifferential.app _ ((F₀).app V ((P₀).presheaf.map i.op x))) = _
    rw [show (F₀).app V ((P₀).presheaf.map i.op x) =
      (L₀).presheaf.map j.op ((F₀).app U x) from CategoryTheory.congr_fun ((F₀).c.naturality i.op) x,
      signedDifferential.res]
    exact PresheafOfModules.naturality_apply (Shift.direct k (-2)).hom.val i.op _
  mul := by
    intro U x y
    let f := (Shift.direct k (-2)).hom.val.app (op U)
    change f (signedDifferential.app _ ((F₀).app U (x*y))) =
      y • f (signedDifferential.app _ ((F₀).app U x)) + x • f (signedDifferential.app _ ((F₀).app U y))
    rw [map_mul, signedDifferential.mul, map_add]
    exact congrArg₂ (· + ·) (f.hom.map_smul y _) (f.hom.map_smul x _)
  constant := by
    intro s U h x c hc
    change (Shift.direct k (-2)).hom.val.app (op U) (signedDifferential.app _ ((F₀).app U x)) = 0
    exact (congrArg ((Shift.direct k (-2)).hom.val.app (op U))
      (signedDifferential.constant s _ ((in_chart s U).mp h) ((F₀).app U x) c hc)).trans
        (map_zero ((Shift.direct k (-2)).hom.val.app (op U)).hom)
theorem derivative (U : (P₀).Opens) (x : Γ(P₀, U)) :
    (Shift.direct k (-2)).inv.val.app (op U) (differential.app U x) =
      signedDifferential.app (F₀ ⁻¹ᵁ U) ((F₀).app U x) :=
  iso_cancel (Shift.direct k (-2)) U _

end

section
variable {N : (Standard.ProjLine k).Modules} {M : (model k).Modules}

def additive (D : Relative N) : underlying O₁ ⟶ underlying N :=
  ⟨{ app := fun U => AddCommGrp.ofHom (D.app U.unop)
     naturality := by
       intro U V i
       apply ConcreteCategory.hom_ext
       exact fun x => D.res i.unop x }⟩

theorem back_relative (D : Relative N) (e : N ≅ (push F₀).obj M) :
    ∃ d : GLCAffineCartier.Forms.Relative k M, ∀ U x,
      d.app (F₀ ⁻¹ᵁ U) ((F₀).app U x) = e.hom.val.app (op U) (D.app U x) := by
  obtain ⟨g, hg⟩ := back_add E₀ (M := O₀) (N := M)
    ((J₁).map (functionsIso E₀).inv ≫ additive D ≫ (J₁).map e.hom)
  have eq (U : (P₀).Opens) (x : Γ(P₀, U)) :
      g.val.app (op (F₀ ⁻¹ᵁ U)) ((F₀).app U x) = e.hom.val.app (op U) (D.app U x) := by
    rw [← read_functions E₀, hg]
    exact congrArg (fun y => e.hom.val.app (op U) (D.app U y)) (iso_cancel (functionsIso E₀) U x)
  refine ⟨{app := fun V => (g.val.app (op V)).hom
           res := fun i x => CategoryTheory.congr_fun (g.val.naturality i.op) x
           mul := ?_
           constant := ?_}, eq⟩
  · intro V r s
    obtain ⟨U, rfl⟩ := cover_opens E₀ V
    obtain ⟨x, rfl⟩ := (rings E₀ U).2 r
    obtain ⟨y, rfl⟩ := (rings E₀ U).2 s
    change g.val.app (op (F₀ ⁻¹ᵁ U)) ((F₀).app U x * (F₀).app U y) =
      (F₀).app U y • (show Sec M (F₀ ⁻¹ᵁ U) from g.val.app (op (F₀ ⁻¹ᵁ U)) ((F₀).app U x)) +
      (F₀).app U x • (show Sec M (F₀ ⁻¹ᵁ U) from g.val.app (op (F₀ ⁻¹ᵁ U)) ((F₀).app U y))
    rw [← map_mul, eq, eq, eq, D.mul, map_add]
    exact congrArg₂ (· + ·) ((e.hom.val.app _).hom.map_smul y _) ((e.hom.val.app _).hom.map_smul x _)
  · intro i V hi x c hc
    obtain ⟨U, rfl⟩ := cover_opens E₀ V
    obtain ⟨r, rfl⟩ := (rings E₀ U).2 x
    exact (eq U r).trans (by rw [D.constant i U ((in_chart i U).mpr hi) r c hc, map_zero])

end

section
variable {N : (Standard.ProjLine k).Modules}

/-- Universality against independently supplied module sheaves on Proj. -/
theorem universal (D : Relative N) : ∃! f : Ω₁ ⟶ N, ∀ U a,
    f.val.app (op U) (differential.app U a) = D.app U a := by
  let M := (push (E₀).inv).obj N
  let e : N ≅ (push F₀).obj M := ((round (E₀).symm).app N).symm
  obtain ⟨δ, hδ⟩ := back_relative D e
  obtain ⟨g, hg, uniq⟩ := signed_universal δ
  let t := Shift.direct k (-2)
  refine ⟨t.inv ≫ (push F₀).map g ≫ e.inv, ?_, ?_⟩
  · intro U x
    change e.inv.val.app (op U) (g.val.app (op (F₀ ⁻¹ᵁ U))
      ((Shift.direct k (-2)).inv.val.app (op U) (differential.app U x))) = _
    rw [derivative, hg, hδ, iso_cancel]
  · intro f hf
    haveI : (push F₀).Full := inferInstanceAs (modules E₀).functor.Full
    obtain ⟨z, hz⟩ := (push F₀).map_surjective
      (show (push F₀).obj Ω₀ ⟶ (push F₀).obj M from t.hom ≫ f ≫ e.hom)
    have eq : z = g := by
      apply uniq
      intro V x
      obtain ⟨U, rfl⟩ := cover_opens E₀ V
      obtain ⟨r, rfl⟩ := (rings E₀ U).2 x
      rw [hδ, ← hf]
      exact congrArg (fun a : (push F₀).obj Ω₀ ⟶ (push F₀).obj M =>
        a.val.app (op U) (signedDifferential.app (F₀ ⁻¹ᵁ U) ((F₀).app U r))) hz
    rw [← eq, hz]
    simp

end

section
open ShiftProduct (standard pairing times)
variable {M N S : (Standard.ProjLine k).Modules}

/-- Leibniz on every open, with a target representing the sheaf tensor product. -/
def Connection (d : underlying M ⟶ underlying N) : Prop :=
  ∃ b : Bilinear Ω₁ M N, IsTensor b ∧ ∀ U (r : Γ(P₀, U)) (x : Sec M U),
    d.val.app (op U) (r • x) = b.app U (differential.app U r) x +
      r • (show Sec N U from d.val.app (op U) x)

theorem changeSource (e : S ≅ M) {d : underlying M ⟶ underlying N}
    (h : Connection d) : Connection ((J₁).map e.hom ≫ d) := by
  obtain ⟨b, hb, h⟩ := h
  refine ⟨_, GLCAffineCartier.Recovery.tensor_second e b hb, ?_⟩
  intro U r x
  change d.val.app (op U) (e.hom.val.app (op U) (r • x)) = _
  rw [show e.hom.val.app (op U) (r • x) = r • e.hom.val.app (op U) x from
    (e.hom.val.app (op U)).hom.map_smul r x]
  exact h U r _

def ordinary : underlying O₁ ⟶ underlying Ω₁ := additive differential
def action : Bilinear Ω₁ O₁ Ω₁ where
  app U := (LinearMap.lsmul Γ(P₀, U) (Sec Ω₁ U)).flip
  res i w r := (Ω₁).val.map_smul i.op r w

theorem ordinary_connection : Connection (ordinary (k := k)) := by
  refine ⟨action, ?_, fun U a x => differential.mul U a x⟩
  apply GLCAffineCartier.Forms.tensor_of_frames (ShiftProduct.patches (standard k))
  rintro U ⟨i, hi⟩
  obtain ⟨w, hw⟩ := ((standard k).free (-2) i U hi).2 1
  letI := (standard k).opened i
  letI := (ShiftProduct.chart k i).isIso_app U hi
  have b : Function.Bijective (fun r : Γ(P₀, U) => r • w) := by
    apply (Function.Bijective.of_comp_iff' ((standard k).free (-2) i U hi) _).mp
    change Function.Bijective (fun r : Γ(P₀, U) =>
      ShiftProduct.value ((standard k).read (-2) i) U (r • w))
    simp only [ShiftProduct.read_smul, hw, mul_one]
    exact ConcreteCategory.bijective_of_isIso _
  exact ⟨w, b, b⟩

variable {n : ℤ}

def Normalized (d : underlying (Shift.sheaf k n) ⟶
    underlying (Shift.sheaf k (-2+n))) : Prop :=
  ∀ U (r : Γ(P₀, U)) (x : Sec (Shift.sheaf k n) U),
    d.val.app (op U) (r • x) = times (standard k) (-2) n U (differential.app U r) x +
      r • (show Sec (Shift.sheaf k (-2+n)) U from d.val.app (op U) x)

/-- Compare the arbitrary tensor target with multiplication of graded shifts. -/
theorem normalize_target {d : underlying (Shift.sheaf k n) ⟶ underlying N}
    (h : Connection d) : ∃ e : N ≅ Shift.sheaf k (-2+n), Normalized (d ≫ (J₁).map e.hom) := by
  obtain ⟨b, hb, h⟩ := h
  let e := ShiftProduct.tensorIso k (-2) n hb
  refine ⟨e, fun U r x => ?_⟩
  let f := e.hom.val.app (op U)
  change f (d.val.app (op U) (r • x)) =
    times (standard k) (-2) n U (differential.app U r) x + r • f (d.val.app (op U) x)
  rw [h, map_add]
  exact congrArg₂ (· + ·) (ShiftProduct.compare_apply (standard k) (-2) n hb U _ _)
    (f.hom.map_smul r _)

end

section
variable {n : ℤ}
local notation "A" z:max => Equalizer.sheaf k z
local notation "B" z:max => Shift.sheaf k z
local notation "I" z:max => Shift.direct k z


/-- Transfer the Leibniz identity using the actual multiplication square on every open. -/
theorem back_connection {d : underlying (B n) ⟶ underlying (B (-2+n))} (h : Normalized d) :
    ∃ g : underlying (A n) ⟶ underlying (A (-2+n)), IsConnection g ∧
      ∀ U (x : Sec (A n) (F₀ ⁻¹ᵁ U)), g.val.app (op (F₀ ⁻¹ᵁ U)) x =
        (I (-2+n)).inv.val.app (op U) (d.val.app (op U) ((I n).hom.val.app (op U) x)) := by
  obtain ⟨g, hg⟩ := back_add E₀ (M := A n) (N := A (-2+n))
    ((J₁).map (I n).hom ≫ d ≫ (J₁).map (I (-2+n)).inv)
  refine ⟨g, ⟨_, ShiftProduct.universal (ShiftProduct.coords k) (-2) n, ?_⟩, hg⟩
  intro V r x
  obtain ⟨U, rfl⟩ := cover_opens E₀ V
  obtain ⟨s, rfl⟩ := (rings E₀ U).2 r
  rw [hg, hg]
  let u := (I n).hom.val.app (op U)
  let v := (I (-2+n)).inv.val.app (op U)
  change v (d.val.app (op U) (u (s • (show Sec ((push F₀).obj (A n)) U from x)))) =
    (show Sec ((push F₀).obj (A (-2+n))) U from ShiftProduct.times (ShiftProduct.coords k) (-2) n (F₀ ⁻¹ᵁ U)
      (signedDifferential.app _ ((F₀).app U s)) x) +
      s • v (d.val.app (op U) (u x))
  rw [show u (s • (show Sec ((push F₀).obj (A n)) U from x)) = s • u x from
    u.hom.map_smul s x, h U s (u x), map_add]
  refine congrArg₂ (· + ·) ?_ (v.hom.map_smul s _)
  rw [show v = (I (-2+n)).inv.val.app (op U) from rfl,
    ShiftProduct.gluing, derivative, show u = (I n).hom.val.app (op U) from rfl, iso_cancel]

end

section
variable {M N : (Standard.ProjLine k).Modules} {n : ℤ}

theorem obstruction {d : underlying (Shift.sheaf k n) ⟶ underlying N} (h : Connection d) :
    LogClass.twistClass k n = 0 := by
  obtain ⟨_, ht⟩ := normalize_target h
  obtain ⟨_, hg, _⟩ := back_connection ht
  have he : degree (twist_line k n) = n := (degree_eq _ n).mpr ⟨Iso.refl _⟩
  exact he ▸ residue_obstruction (twist_line k n) hg

def Admits (M : (Standard.ProjLine k).Modules) : Prop :=
  ∃ (N : (Standard.ProjLine k).Modules) (d : underlying M ⟶ underlying N), Connection d

theorem shift_criterion [CharZero k] (n : ℤ) : Admits (Shift.sheaf k n) ↔ n = 0 := by
  constructor
  · rintro ⟨_, _, h⟩
    apply (show (n : k) = 0 ↔ n = 0 from Int.cast_eq_zero).mp
    rw [← LogClass.class_residue, obstruction h, map_zero]
  · rintro rfl
    exact ⟨_, _, changeSource (ShiftProduct.unit k).symm ordinary_connection⟩

/-- In characteristic zero, existence of a connection detects degree zero. -/
theorem criterion [CharZero k] (h : Line M) : Admits M ↔ indexOf h = 0 := by
  obtain ⟨i⟩ := (index_iff h (indexOf h)).mp rfl
  rw [← shift_criterion (k := k)]
  constructor
  · rintro ⟨_, _, hd⟩
    exact ⟨_, _, changeSource i.symm hd⟩
  · rintro ⟨_, _, hd⟩
    exact ⟨_, _, changeSource i hd⟩

theorem in_standard_frame [CharZero k] {d : underlying (Shift.sheaf k n) ⟶
    underlying (Shift.sheaf k (-2+n))} (h : Normalized d) :
    ∃ (v : O₁ ≅ Shift.sheaf k n) (w : Shift.sheaf k (-2+n) ≅ Ω₁),
      (J₁).map v.hom ≫ d ≫ (J₁).map w.hom = ordinary := by
  obtain ⟨g, hg, he⟩ := back_connection h
  obtain ⟨u, f, hf⟩ := horizontal_trivial (twist_line k n) hg
  refine ⟨functionsIso E₀ ≪≫ (push F₀).mapIso u ≪≫ Shift.direct k n,
    (Shift.direct k (-2+n)).symm ≪≫ (push F₀).mapIso f ≪≫ Shift.direct k (-2), ?_⟩
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  let V := F₀ ⁻¹ᵁ U.unop
  let r := (F₀).app U.unop x
  have hv := congrArg (fun a : underlying O₀ ⟶ underlying Ω₀ => a.val.app (op V) r) hf
  change f.hom.val.app (op V) (g.val.app (op V) (u.hom.val.app (op V) r)) =
    signedDifferential.app V r at hv
  have ht := he U.unop (u.hom.val.app (op V) r)
  rw [ht] at hv
  change (Shift.direct k (-2)).hom.val.app (op U.unop)
    (f.hom.val.app (op V) ((Shift.direct k (-2+n)).inv.val.app (op U.unop)
      (d.val.app (op U.unop) ((Shift.direct k n).hom.val.app (op U.unop)
        (u.hom.val.app (op V) ((functionsIso E₀).hom.val.app (op U.unop) x)))))) = _
  rw [read_functions]
  exact congrArg ((Shift.direct k (-2)).hom.val.app (op U.unop)) hv

/-- Horizontal trivialization as an equality of morphisms of abelian sheaves. -/
theorem horizontal [CharZero k] (h : Line M) {d : underlying M ⟶ underlying N}
    (hd : Connection d) :
    ∃ (v : O₁ ≅ M) (w : N ≅ Ω₁), (J₁).map v.hom ≫ d ≫ (J₁).map w.hom = ordinary := by
  obtain ⟨i⟩ := (index_iff h (indexOf h)).mp rfl
  obtain ⟨e, he⟩ := normalize_target (changeSource i.symm hd)
  obtain ⟨v, w, hw⟩ := in_standard_frame he
  refine ⟨v ≪≫ i.symm, e ≪≫ w, ?_⟩
  simpa only [Iso.trans_hom, Functor.map_comp, Category.assoc] using hw

end

section
open LaurentPolynomial (T)
open KaehlerDifferential
attribute [local instance] GLCProjectiveGlobal.openIntersection
local notation "W" => (Equalizer.inclusion k).opensRange
local notation "H" => F₀ ''ᵁ W
local notation "j" => eqToHom ((F₀).preimage_image_eq W).symm
local notation "ρ" => toEdge (k := k)
local notation "E" => normalize _ (chart_compatible k (-2))

def overlap (k : Type u) [Field k] : (Standard.ProjLine k).Opens :=
  (Standard.comparison k).hom ''ᵁ (Equalizer.inclusion k).opensRange

def coordinate : Γ(P₀, H) ≃+* LaurentPolynomial k :=
  ((F₀).appIso W).commRingCatIsoToRingEquiv.trans ρ

theorem coordinate_eq (x : Γ(P₀, H)) :
    coordinate x = ρ ((L₀).presheaf.map (j).op ((F₀).app H x)) := by
  change ρ (((F₀).appIso W).hom x) = _
  rw [Scheme.Hom.appIso_hom]
  rfl

def coefficient (x : Sec Ω₁ H) : LaurentPolynomial k :=
  edgeValue E Side.zero ((Ω₀).val.map (j).op
    ((Shift.direct k (-2)).inv.val.app (op H) x))

theorem coefficient_smul (a : Γ(P₀, H)) (x : Sec Ω₁ H) :
    coefficient (a • x) = coordinate a * coefficient x := by
  let f := (Shift.direct k (-2)).inv.val.app (op H)
  have he : f (a • x) = (F₀).app H a • (show Sec Ω₀ (F₀ ⁻¹ᵁ H) from f x) :=
    f.hom.map_smul a x
  unfold f at he
  have linear (r : Γ(L₀, W)) (v : Sec Ω₀ W) :
      edgeValue E Side.zero (r • v) = ρ r * edgeValue E Side.zero v := by
    rw [edgeValue, map_smul, smul_eq_mul, map_mul]
    rfl
  rw [coordinate_eq, coefficient, he, (Ω₀).val.map_smul]
  exact linear ((L₀).presheaf.map (j).op ((F₀).app H a)) _

theorem overlap_D (x : Γ(P₀, H)) :
    coefficient (differential.app H x) =
      Forms.laurentFrame k (D k (LaurentPolynomial k) (coordinate x)) := by
  rw [coefficient, derivative, ← signedDifferential.res, coordinate_eq]
  exact signed_edge _

/-- The actual shift multiplier in the Laurent coordinate on the Proj overlap. -/
def factor (k : Type u) [Field k] (n : ℤ) : Γ(Standard.ProjLine k, overlap k) :=
  (coordinate (k := k)).symm (Twist.coeff k (Shift.shiftSection k n))

theorem factor_eq (n : ℤ) :
    coordinate (factor k n) = (LogClass.transition k n).val := by
  rw [factor, RingEquiv.apply_symm_apply, Shift.shiftSection_eq, Twist.power,
    RingEquiv.apply_symm_apply]
  exact (LogClass.entry_one k n).symm

theorem factor_inverse (n : ℤ) : factor k (-n) * factor k n = 1 := by
  apply (coordinate (k := k)).injective
  rw [map_mul, factor_eq, factor_eq, map_one]
  exact (LogClass.transition k n).inv_val

def logarithmic (k : Type u) [Field k] (n : ℤ) :
    Sec (Shift.sheaf k (-2)) (overlap k) :=
  factor k (-n) • differential.app ((Standard.comparison k).hom ''ᵁ (Equalizer.inclusion k).opensRange) (factor k n)

/-- Read the logarithmic derivative in the zero frame, with the signed infinity frame. -/
theorem signed_residue (n : ℤ) :
    DeRham.residue k ((Cech.overlapCoordinate k).symm
      (coefficient (logarithmic k n))) = (n : k) := by
  rw [logarithmic, coefficient_smul, overlap_D, factor_eq, factor_eq, ← smul_eq_mul, ← map_smul]
  exact LogClass.class_residue k n

end

end
end GLCProjectiveGlobal.OnProj
