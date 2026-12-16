import GLCOperatorTransposeOverlap

/-!
# Formal transpose of matching sections on the glued scheme

Use the underlying additive sheaves. Transpose exchanges left and right
multiplication by a function, so it is not asserted to be linear for the
two left module structures.
-/

open CategoryTheory Opposite AlgebraicGeometry GLCSchemeModulePullback GLCSchemeModuleComposition
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart GLC1.ProjectiveLine.Twist
open GLC1.ProjectiveLine.Equalizer
namespace GLCOperatorSheaf
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

variable (k : Type u) [Field k] [CharZero k]
section
variable {W Z : Scheme.{u}} (p : W ⟶ line k) [IsOpenImmersion p]

def toPull (U : Domain k) {n : ℕ} (s : Sections k U n) : PullSections k p (p ⁻¹ᵁ U) n :=
  ((schemeAdj p).unit.app (level k n)).val.app (op U) s

omit [CharZero k] in
theorem toPull_read (U : Domain k) {n : ℕ} (s : Sections k U n) :
    chartSection k p (p ⁻¹ᵁ U) n (toPull k p U s) =
      sectionRes k U _ (homOfLE (Set.image_preimage_subset p.base U.1)) s := by
  have he : (schemeAdj p).unit.app (level k n) ≫ (push p).map (frameIso p n).hom =
      toFrame p n := (frameIso_adjoint p n)
  have hx := congrArg (fun f : level k n ⟶ (push p).obj (frame W n) =>
    f.val.app (op U) s) he
  change (frameIso p n).hom.val.app (op (p ⁻¹ᵁ U)) (toPull k p U s) = _ at hx
  change readFrame k p (p ⁻¹ᵁ U) n ((frameIso p n).hom.val.app _ _) = _
  rw [hx]
  funext j
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (p.app_appIso_inv U)) (s j)

theorem toPull_transpose (U : Domain k) {n : ℕ} (s : Sections k U n) :
    toPull k p U (localTranspose k U n s) =
      pullTranspose k p (p ⁻¹ᵁ U) (toPull k p U s) := by
  apply (chartSection k p (p ⁻¹ᵁ U) n).injective
  rw [toPull_read, pullTranspose_read, toPull_read, localTranspose_res]

theorem toPull_compose (U : Domain k) {i j : ℕ} (s : Sections k U i) (t : Sections k U j) :
    toPull k p U (compose k U s t) =
      pullCompose k p (p ⁻¹ᵁ U) (toPull k p U s) (toPull k p U t) := by
  apply (chartSection k p (p ⁻¹ᵁ U) (i+j)).injective
  rw [toPull_read, pullCompose, Equiv.apply_symm_apply, toPull_read, toPull_read, compose_res]

variable (q : W ⟶ line k) [IsOpenImmersion q] (j : line k ⟶ Z)
  (ι : W ⟶ Z) (h : p ≫ j = ι)

private theorem boundary_transpose {n : ℕ}
    (t t' : (pull p).obj (level k n) ⟶ (pull q).obj (level k n))
    (ht : ∀ (V : W.Opens) (x : PullSections k p V n),
      pullTranspose k q V (t.val.app (op V) x) = t'.val.app (op V) (pullTranspose k p V x))
    (U : Z.Opens) (s : Sections k (j ⁻¹ᵁ U) n) :
    (boundary j p ι h _ _ t').val.app (op U) (localTranspose k _ n s) =
      pullTranspose k q (ι ⁻¹ᵁ U) ((boundary j p ι h _ _ t).val.app (op U) s) := by
  subst ι
  change t'.val.app _ (toPull k p _ (localTranspose k _ n s)) =
    pullTranspose k q (p ⁻¹ᵁ j ⁻¹ᵁ U) (t.val.app _ (toPull k p _ s))
  rw [toPull_transpose, ht]

private theorem boundary_compose
    (t : ∀ n, (pull p).obj (level k n) ⟶ (pull q).obj (level k n)) {a b : ℕ}
    (ht : ∀ (V : W.Opens) (x : PullSections k p V a) (y : PullSections k p V b),
      (t (a+b)).val.app (op V) (pullCompose k p V x y) =
        pullCompose k q V ((t a).val.app (op V) x) ((t b).val.app (op V) y))
    (U : Z.Opens) (s : Sections k (j ⁻¹ᵁ U) a) (r : Sections k (j ⁻¹ᵁ U) b) :
    (boundary j p ι h _ _ (t (a+b))).val.app (op U) (compose k _ s r) =
      pullCompose k q (ι ⁻¹ᵁ U) ((boundary j p ι h _ _ (t a)).val.app (op U) s)
        ((boundary j p ι h _ _ (t b)).val.app (op U) r) := by
  subst ι
  change (t (a+b)).val.app _ (toPull k p _ (compose k _ s r)) =
    pullCompose k q (p ⁻¹ᵁ j ⁻¹ᵁ U) ((t a).val.app _ (toPull k p _ s))
      ((t b).val.app _ (toPull k p _ r))
  rw [toPull_compose, ht]
end

local notation "Y₀" => model k
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity
local notation "p₀" => projection k Side.zero
local notation "p₁" => projection k Side.infinity
local notation "ι₀" => Equalizer.inclusion k

variable (z : ℤ) (U V : (model k).Opens)

abbrev TwistedSections (n : ℕ) := (twistedLevel k z n).val.obj (op U)

def atZero {n : ℕ} (s : TwistedSections k z U n) : Sections k (j₀ ⁻¹ᵁ U) n :=
  (zeroProjection k n (twistedIso k z n)).val.app (op U) s

def atInfinity {n : ℕ} (s : TwistedSections k z U n) : Sections k (j₁ ⁻¹ᵁ U) n :=
  (infinityProjection k n (twistedIso k z n)).val.app (op U) s

def agrees {n : ℕ} (x : Sections k (j₀ ⁻¹ᵁ U) n) (y : Sections k (j₁ ⁻¹ᵁ U) n) : Prop :=
  (zeroBoundary k n).val.app (op U) x =
    (infinityBoundary k n (twistedIso k z n)).val.app (op U) y

theorem agrees_sections {n : ℕ} (s : TwistedSections k z U n) :
    agrees k z U (atZero k z U s) (atInfinity k z U s) :=
  congrArg (fun f : twistedLevel k z n ⟶ (push ι₀).obj ((pull p₀).obj (level k n)) =>
    f.val.app (op U) s) (matching k n (twistedIso k z n)).w

private theorem unique_pair {A B C D : Type u} {r : A ⟶ B} {s : A ⟶ C}
    {f : B ⟶ D} {g : C ⟶ D} (h : IsPullback r s f g)
    (x : B) (y : C) (he : f x = g y) : ∃! a, r a = x ∧ s a = y := by
  let l : PUnit.{u+1} ⟶ B := fun _ => x
  let m : PUnit.{u+1} ⟶ C := fun _ => y
  have w : l ≫ f = m ≫ g := funext fun _ => he
  refine ⟨h.lift l m w PUnit.unit,
    ⟨congrFun (h.lift_fst l m w) PUnit.unit, congrFun (h.lift_snd l m w) PUnit.unit⟩, ?_⟩
  rintro a ⟨ha,hb⟩
  have ht : (fun _ : PUnit.{u+1} => a) = h.lift l m w := by
    apply h.hom_ext
    · rw [h.lift_fst]; exact funext fun _ => ha
    · rw [h.lift_snd]; exact funext fun _ => hb
  exact congrFun ht PUnit.unit

theorem match_unique {n : ℕ} {x : Sections k (j₀ ⁻¹ᵁ U) n} {y : Sections k (j₁ ⁻¹ᵁ U) n}
    (h : agrees k z U x y) :
    ∃! s : TwistedSections k z U n, atZero k z U s = x ∧ atInfinity k z U s = y := by
  let F := SheafOfModules.evaluation.{u} (Y₀).ringCatSheaf (op U) ⋙ forget _
  exact unique_pair ((matching k n (twistedIso k z n)).map F) x y h

theorem twisted_ext {n : ℕ} {x y : TwistedSections k z U n}
    (h₀ : atZero k z U x = atZero k z U y)
    (h₁ : atInfinity k z U x = atInfinity k z U y) : x = y :=
  (match_unique k z U (agrees_sections k z U y)).unique ⟨h₀,h₁⟩ ⟨rfl,rfl⟩

theorem agrees_transpose {n : ℕ} {x : Sections k (j₀ ⁻¹ᵁ U) n}
    {y : Sections k (j₁ ⁻¹ᵁ U) n} (h : agrees k z U x y) :
    agrees k (-z-2) U (localTranspose k _ n x) (localTranspose k _ n y) := by
  unfold agrees zeroBoundary infinityBoundary
  rw [boundary_transpose k p₀ p₀ j₀ ι₀ rfl (𝟙 _) _ (fun _ _ => rfl),
    boundary_transpose k p₁ p₀ j₁ ι₀ _ _ _ (transpose_twisted k z ·) U]
  exact congrArg (pullTranspose k p₀ (ι₀ ⁻¹ᵁ U)) h


variable (w : ℤ)

private theorem exists_transpose (hw : w = -z-2) {n : ℕ} (s : TwistedSections k z U n) :
    ∃! t : TwistedSections k w U n,
      atZero k w U t = localTranspose k _ n (atZero k z U s) ∧
      atInfinity k w U t = localTranspose k _ n (atInfinity k z U s) := by
  subst w
  exact match_unique k _ U (agrees_transpose k z U (agrees_sections k z U s))

def transposeTo (hw : w = -z-2) {n : ℕ} (s : TwistedSections k z U n) :
    TwistedSections k w U n := (exists_transpose k z U w hw s).choose

theorem transposeTo_zero (hw : w = -z-2) {n : ℕ} (s : TwistedSections k z U n) :
    atZero k w U (transposeTo k z U w hw s) = localTranspose k _ n (atZero k z U s) :=
  (exists_transpose k z U w hw s).choose_spec.1.1

theorem transposeTo_infinity (hw : w = -z-2) {n : ℕ} (s : TwistedSections k z U n) :
    atInfinity k w U (transposeTo k z U w hw s) = localTranspose k _ n (atInfinity k z U s) :=
  (exists_transpose k z U w hw s).choose_spec.1.2

theorem transposeTo_twice (hw : w = -z-2) (hz : z = -w-2) {n : ℕ}
    (s : TwistedSections k z U n) :
    transposeTo k w U z hz (transposeTo k z U w hw s) = s := by
  apply twisted_ext
  · rw [transposeTo_zero, transposeTo_zero, localTranspose_twice]
  · rw [transposeTo_infinity, transposeTo_infinity, localTranspose_twice]

private theorem atZero_add {n : ℕ} (x y : TwistedSections k z U n) :
    atZero k z U (x+y) = atZero k z U x + atZero k z U y :=
  map_add ((zeroProjection k n (twistedIso k z n)).val.app (op U)).hom x y

private theorem atInfinity_add {n : ℕ} (x y : TwistedSections k z U n) :
    atInfinity k z U (x+y) = atInfinity k z U x + atInfinity k z U y :=
  map_add ((infinityProjection k n (twistedIso k z n)).val.app (op U)).hom x y

/-- The additive equivalence on the sections of each projective open. -/
def twistedTranspose (hw : w = -z-2) (n : ℕ) :
    TwistedSections k z U n ≃+ TwistedSections k w U n where
  toFun := transposeTo k z U w hw
  invFun := transposeTo k w U z (by omega)
  left_inv := transposeTo_twice k z U w hw (by omega)
  right_inv := transposeTo_twice k w U z (by omega) hw
  map_add' x y := by
    apply twisted_ext
    · rw [transposeTo_zero, atZero_add, atZero_add, transposeTo_zero, transposeTo_zero, map_add]
    · rw [transposeTo_infinity, atInfinity_add, atInfinity_add, transposeTo_infinity,
        transposeTo_infinity, map_add]

theorem atZero_res (f : V ⟶ U) {n : ℕ} (s : TwistedSections k z U n) :
    atZero k z V ((twistedLevel k z n).val.map f.op s) =
      sectionRes k _ _ ((TopologicalSpace.Opens.map (j₀).base).map f) (atZero k z U s) :=
  PresheafOfModules.naturality_apply (zeroProjection k n (twistedIso k z n)).val f.op s

theorem atInfinity_res (f : V ⟶ U) {n : ℕ} (s : TwistedSections k z U n) :
    atInfinity k z V ((twistedLevel k z n).val.map f.op s) =
      sectionRes k _ _ ((TopologicalSpace.Opens.map (j₁).base).map f) (atInfinity k z U s) :=
  PresheafOfModules.naturality_apply (infinityProjection k n (twistedIso k z n)).val f.op s

theorem twistedTranspose_res (hw : w = -z-2) (f : V ⟶ U) {n : ℕ}
    (s : TwistedSections k z U n) :
    twistedTranspose k z V w hw n ((twistedLevel k z n).val.map f.op s) =
      (twistedLevel k w n).val.map f.op (twistedTranspose k z U w hw n s) := by
  change transposeTo k z V w hw _ = (twistedLevel k w n).val.map f.op (transposeTo k z U w hw s)
  apply twisted_ext
  · rw [transposeTo_zero, atZero_res, atZero_res, transposeTo_zero, localTranspose_res]
  · rw [transposeTo_infinity, atInfinity_res, atInfinity_res, transposeTo_infinity, localTranspose_res]

theorem atZero_raise {a b : ℕ} (h : a ≤ b) (s : TwistedSections k z U a) :
    atZero k z U ((twistedInclusion k z h).val.app (op U) s) =
      raise k _ h (atZero k z U s) :=
  congrArg (fun f : twistedLevel k z a ⟶ (push j₀).obj (level k b) =>
    f.val.app (op U) s) (twistedInclusion_zero k z h)

theorem atInfinity_raise {a b : ℕ} (h : a ≤ b) (s : TwistedSections k z U a) :
    atInfinity k z U ((twistedInclusion k z h).val.app (op U) s) =
      raise k _ h (atInfinity k z U s) :=
  congrArg (fun f : twistedLevel k z a ⟶ (push j₁).obj (level k b) =>
    f.val.app (op U) s) (twistedInclusion_infinity k z h)

theorem twistedTranspose_raise (hw : w = -z-2) {a b : ℕ} (h : a ≤ b)
    (s : TwistedSections k z U a) :
    twistedTranspose k z U w hw b ((twistedInclusion k z h).val.app (op U) s) =
      (twistedInclusion k w h).val.app (op U) (twistedTranspose k z U w hw a s) := by
  change transposeTo k z U w hw _ =
    (twistedInclusion k w h).val.app (op U) (transposeTo k z U w hw s)
  apply twisted_ext
  · rw [transposeTo_zero, atZero_raise, atZero_raise, transposeTo_zero, localTranspose_raise]
  · rw [transposeTo_infinity, atInfinity_raise, atInfinity_raise, transposeTo_infinity,
      localTranspose_raise]


theorem agrees_compose {a b : ℕ} (s : TwistedSections k z U a) (t : TwistedSections k z U b) :
    agrees k z U (compose k _ (atZero k z U s) (atZero k z U t))
      (compose k _ (atInfinity k z U s) (atInfinity k z U t)) := by
  unfold agrees zeroBoundary infinityBoundary
  rw [boundary_compose k p₀ p₀ j₀ ι₀ rfl (fun _ => 𝟙 _) (fun _ _ _ => rfl),
    boundary_compose k p₁ p₀ j₁ ι₀ _ (fun n => (twistedIso k z n).hom)
      (fun V x y => twistedIso_compose k z V x y)]
  exact congrArg₂ (pullCompose k p₀ (ι₀ ⁻¹ᵁ U)) (agrees_sections k z U s)
    (agrees_sections k z U t)

/-- Chartwise composition on the glued sections, with order bounds added. -/
def twistedCompose {a b : ℕ} (s : TwistedSections k z U a) (t : TwistedSections k z U b) :
    TwistedSections k z U (a+b) :=
  (match_unique k z U (agrees_compose k z U s t)).choose

theorem twistedCompose_zero {a b : ℕ} (s : TwistedSections k z U a) (t : TwistedSections k z U b) :
    atZero k z U (twistedCompose k z U s t) =
      compose k _ (atZero k z U s) (atZero k z U t) :=
  (match_unique k z U (agrees_compose k z U s t)).choose_spec.1.1

theorem twistedCompose_infinity {a b : ℕ} (s : TwistedSections k z U a)
    (t : TwistedSections k z U b) :
    atInfinity k z U (twistedCompose k z U s t) =
      compose k _ (atInfinity k z U s) (atInfinity k z U t) :=
  (match_unique k z U (agrees_compose k z U s t)).choose_spec.1.2

theorem twistedCompose_res (f : V ⟶ U) {a b : ℕ}
    (s : TwistedSections k z U a) (t : TwistedSections k z U b) :
    (twistedLevel k z (a+b)).val.map f.op (twistedCompose k z U s t) =
      twistedCompose k z V ((twistedLevel k z a).val.map f.op s)
        ((twistedLevel k z b).val.map f.op t) := by
  apply twisted_ext k z V (n := a+b)
  · rw [atZero_res, twistedCompose_zero, twistedCompose_zero, atZero_res, atZero_res, compose_res]
  · rw [atInfinity_res, twistedCompose_infinity, twistedCompose_infinity, atInfinity_res,
      atInfinity_res, compose_res]

/-- Formal transpose reverses composition. The inclusion just reconciles
the two presentations b+a and a+b of the same order. -/
theorem twistedTranspose_compose (hw : w = -z-2) {a b : ℕ}
    (s : TwistedSections k z U a) (t : TwistedSections k z U b) :
    twistedTranspose k z U w hw (a+b) (twistedCompose k z U s t) =
      (twistedInclusion k w (Nat.add_comm b a).le).val.app (op U)
        (twistedCompose k w U (twistedTranspose k z U w hw b t)
          (twistedTranspose k z U w hw a s)) := by
  change transposeTo k z U w hw _ = (twistedInclusion k w (Nat.add_comm b a).le).val.app (op U)
    (twistedCompose k w U (transposeTo k z U w hw t) (transposeTo k z U w hw s))
  apply twisted_ext
  · rw [transposeTo_zero, twistedCompose_zero, atZero_raise, twistedCompose_zero,
      transposeTo_zero, transposeTo_zero]
    apply (operator k _ (a+b)).injective
    apply Subtype.ext
    rw [operator_raise, localTranspose_compose]
  · rw [transposeTo_infinity, twistedCompose_infinity, atInfinity_raise, twistedCompose_infinity,
      transposeTo_infinity, transposeTo_infinity]
    apply (operator k _ (a+b)).injective
    apply Subtype.ext
    rw [operator_raise, localTranspose_compose]

/-- Self-transpose twist at z = −1. -/
def halfTranspose (n : ℕ) :
    TwistedSections k (-1) U n ≃+ TwistedSections k (-1) U n :=
  twistedTranspose k (-1) U (-1) (by decide) n

theorem halfTranspose_twice {n : ℕ} (s : TwistedSections k (-1) U n) :
    halfTranspose k U n (halfTranspose k U n s) = s :=
  transposeTo_twice k (-1) U (-1) (by decide) (by decide) s

end
end GLCOperatorSheaf
