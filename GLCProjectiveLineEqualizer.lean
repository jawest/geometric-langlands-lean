import GLCProjectiveLineTwist
import GLCSchemeModuleComposition
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-!
# An equalizer sheaf for the two-chart twist

Push both chart modules to the glued scheme. Their two maps into the
pushforward from D(X) use the adjunction units and the given transition.
The equalizer of the induced parallel maps from the product exists in
sheaves of modules and computes matching pairs on every open.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open GLCSchemeModulePullback GLCSchemeModuleComposition
set_option warningAsError true
set_option maxHeartbeats 650000

namespace GLC1.ProjectiveLine.Equalizer
noncomputable section
universe u

section
variable {X : Scheme.{u}} {P Q B : X.Modules} (f : P ⟶ B) (g : Q ⟶ B)

private theorem product_equalizer :
    IsPullback (equalizer.ι (prod.fst ≫ f) (prod.snd ≫ g) ≫ prod.fst)
      (equalizer.ι (prod.fst ≫ f) (prod.snd ≫ g) ≫ prod.snd) f g := by
  let e := equalizer.ι (prod.fst ≫ f) (prod.snd ≫ g)
  have h : (e ≫ prod.fst) ≫ f = (e ≫ prod.snd) ≫ g := by
    rw [Category.assoc, Category.assoc]
    exact equalizer.condition _ _
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ h) ?_
  refine PullbackCone.IsLimit.mk _ (fun s => equalizer.lift (prod.lift s.fst s.snd) ?_)
    ?_ ?_ ?_
  · rw [← Category.assoc, prod.lift_fst, ← Category.assoc, prod.lift_snd]
    exact s.condition
  · intro s
    simp [e]
  · intro s
    simp [e]
  · intro s m h₁ h₂
    apply (cancel_mono e).mp
    apply Limits.prod.hom_ext
    · simpa [e] using h₁
    · simpa [e] using h₂

private theorem pair_lift {A C D E : Type u} {a : A ⟶ C} {b : A ⟶ D}
    {c : C ⟶ E} {d : D ⟶ E} (h : IsPullback a b c d) (x : C) (y : D) :
    (∃! t : A, a t = x ∧ b t = y) ↔ c x = d y := by
  constructor
  · rintro ⟨t, ⟨rfl, rfl⟩, _⟩
    exact congrFun h.w t
  · intro he
    let l : PUnit.{u+1} ⟶ C := fun _ => x
    let r : PUnit.{u+1} ⟶ D := fun _ => y
    have w : l ≫ c = r ≫ d := funext fun _ => he
    refine ⟨h.lift l r w PUnit.unit,
      ⟨congrFun (h.lift_fst l r w) PUnit.unit, congrFun (h.lift_snd l r w) PUnit.unit⟩, ?_⟩
    rintro t ⟨ht, ht'⟩
    have h' : (fun _ : PUnit.{u+1} => t) = h.lift l r w := by
      apply h.hom_ext
      · rw [h.lift_fst]
        exact funext fun _ => ht
      · rw [h.lift_snd]
        exact funext fun _ => ht'
    exact congrFun h' PUnit.unit

private theorem lift_on_open {M : X.Modules} {a : M ⟶ P} {b : M ⟶ Q}
    (h : IsPullback a b f g) (U : X.Opens) (x : P.val.obj (op U)) (y : Q.val.obj (op U)) :
    (∃! t : M.val.obj (op U), a.val.app (op U) t = x ∧ b.val.app (op U) t = y) ↔
      f.val.app (op U) x = g.val.app (op U) y := by
  let F := SheafOfModules.evaluation.{u} X.ringCatSheaf (op U) ⋙ forget _
  exact pair_lift (h.map F) x y

end

section
variable {Y W Z : Scheme.{u}} (j : Y ⟶ Z) (p : W ⟶ Y) (i : W ⟶ Z) (h : p ≫ j = i)
  (M : Y.Modules) (N : W.Modules) (t : (pull p).obj M ⟶ N)

/-- Restrict via the adjunction unit, change frame, and identify the two
routes from the common open to the glued scheme. -/
def boundary : (push j).obj M ⟶ (push i).obj N :=
  (push j).map ((schemeAdj p).homEquiv M N t) ≫
    (pushCompIso p j).inv.app N ≫ eqToHom (congrArg (fun r => (push r).obj N) h)

theorem boundary_top (x : M.val.obj (op ⊤)) :
    (boundary j p i h M N t).val.app (op ⊤) x =
      t.val.app (op ⊤) (((schemeAdj p).unit.app M).val.app (op ⊤) x) := by
  subst i
  rfl

end

open TwoChart Twist Polynomial
variable (k : Type u) [Field k]
local notation "Y₀" => model k
local notation "W₀" => Scheme.Opens.toScheme (Overlap.punctured k)

def inclusion : W₀ ⟶ Y₀ := projection k Side.zero ≫ chartMap k Side.zero

abbrev chartPush (i : Side.{u}) : (Y₀).Modules :=
  (push (chartMap k i)).obj (chartLine k)

abbrev overlapPush : (Y₀).Modules :=
  (push (inclusion k)).obj (restricted k Side.zero)

/-- Both maps land in the zero-chart frame on the intersection. -/
def fromZero : chartPush k Side.zero ⟶ overlapPush k :=
  boundary (chartMap k Side.zero) (projection k Side.zero) (inclusion k) rfl
    (chartLine k) (restricted k Side.zero) (𝟙 _)

def fromInfinity (z : ℤ) : chartPush k Side.infinity ⟶ overlapPush k :=
  boundary (chartMap k Side.infinity) (projection k Side.infinity) (inclusion k)
    (intersection k).w.symm (chartLine k) (restricted k Side.zero)
    ((twist k z).change Side.infinity Side.zero).hom

/-- The equalizer in the category of sheaves of modules on the glued scheme. -/
def sheaf (z : ℤ) : (Y₀).Modules :=
  equalizer (prod.fst ≫ fromZero k) (prod.snd ≫ fromInfinity k z)

def left (z : ℤ) : sheaf k z ⟶ chartPush k Side.zero :=
  equalizer.ι (prod.fst ≫ fromZero k) (prod.snd ≫ fromInfinity k z) ≫ prod.fst

def right (z : ℤ) : sheaf k z ⟶ chartPush k Side.infinity :=
  equalizer.ι (prod.fst ≫ fromZero k) (prod.snd ≫ fromInfinity k z) ≫ prod.snd

theorem square (z : ℤ) :
    IsPullback (left k z) (right k z) (fromZero k) (fromInfinity k z) :=
  product_equalizer _ _

/-- Each section has equal images on the overlap in the zero-chart frame. -/
theorem compatible (z : ℤ) (U : (Y₀).Opens) (x : (sheaf k z).val.obj (op U)) :
    (fromZero k).val.app (op U) ((left k z).val.app (op U) x) =
      (fromInfinity k z).val.app (op U) ((right k z).val.app (op U) x) :=
  congrArg (fun a : sheaf k z ⟶ overlapPush k => a.val.app (op U) x) (square k z).w

/-- A matching pair on any open comes from exactly one section. -/
theorem sections_iff (z : ℤ) (U : (Y₀).Opens)
    (s : (chartPush k Side.zero).val.obj (op U))
    (t : (chartPush k Side.infinity).val.obj (op U)) :
    (∃! x : (sheaf k z).val.obj (op U),
      (left k z).val.app (op U) x = s ∧ (right k z).val.app (op U) x = t) ↔
      (fromZero k).val.app (op U) s = (fromInfinity k z).val.app (op U) t :=
  lift_on_open _ _ (square k z) U s t

theorem restriction (z : ℤ) {U V : (Y₀).Opens} (i : V ⟶ U)
    (x : (sheaf k z).val.obj (op U)) :
    (left k z).val.app (op V) ((sheaf k z).val.map i.op x) =
      (chartPush k Side.zero).val.map i.op ((left k z).val.app (op U) x) ∧
    (right k z).val.app (op V) ((sheaf k z).val.map i.op x) =
      (chartPush k Side.infinity).val.map i.op ((right k z).val.app (op U) x) :=
  ⟨PresheafOfModules.naturality_apply (left k z).val i.op x,
    PresheafOfModules.naturality_apply (right k z).val i.op x⟩

/-- A polynomial on a chart, viewed on the whole glued scheme by pushforward. -/
def polynomial (i : Side.{u}) (p : k[X]) : (chartPush k i).val.obj (op ⊤) :=
  ModuleCat.Tilde.const (ModuleCat.of k[X] k[X]) p 1 ⊤ (fun _ _ => Submonoid.one_mem _)

theorem fromZero_polynomial (p : k[X]) :
    (fromZero k).val.app (op ⊤) (polynomial k Side.zero p) =
      numerator (projection k Side.zero) p := rfl

theorem fromInfinity_polynomial (z : ℤ) (q : k[X]) :
    (fromInfinity k z).val.app (op ⊤) (polynomial k Side.infinity q) =
      ((twist k z).change Side.infinity Side.zero).hom.val.app (op ⊤)
        (numerator (projection k Side.infinity) q) :=
  boundary_top (chartMap k Side.infinity) (projection k Side.infinity) (inclusion k)
    (intersection k).w.symm (chartLine k) (restricted k Side.zero)
    ((twist k z).change Side.infinity Side.zero).hom (polynomial k Side.infinity q)

/-- The Laurent equation tests existence and uniqueness of an actual
global section of this equalizer with the prescribed chart values. -/
theorem global_iff (z : ℤ) (p q : k[X]) :
    (∃! x : (sheaf k z).val.obj (op ⊤),
      (left k z).val.app (op ⊤) x = polynomial k Side.zero p ∧
      (right k z).val.app (op ⊤) x = polynomial k Side.infinity q) ↔
    p.toLaurent = LaurentPolynomial.invert q.toLaurent * LaurentPolynomial.T z := by
  rw [sections_iff, fromZero_polynomial, fromInfinity_polynomial]
  exact Twist.matching_iff k z p q

end
end GLC1.ProjectiveLine.Equalizer
