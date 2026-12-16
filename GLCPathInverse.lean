import GLCPathPrism

/-! # Lifting standard paths through the connective fiber of the identity -/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u

namespace GLCFoundations.EndpointPath
open PathExtension SimplicialModule AlexanderWhitney PathPrism
variable {k : Type u} [Field k] (B : CochainComplex (ModuleCat.{u} k) ℤ)

abbrev target := Abelian.DoldKan.Γ.obj (ConnectiveFiber.tr.obj B)
abbrev projection : paths B ⟶ target B :=
  Abelian.DoldKan.Γ.map (ConnectiveFiber.projection (𝟙 B))

private abbrev universal := run (incl (target B))

private def adjoint := (normalizationAdjunction k).homEquiv (free k (based (target B)))
  (ConnectiveFiber.tr.obj B) |>.symm (linear (last (target B)))

private def retarget {D E : ChainComplex (ModuleCat.{u} k) ℕ} {a b a' b' : D ⟶ E}
    (h : Homotopy a b) (ha : a = a') (hb : b = b') : Homotopy a' b' where
  hom := h.hom
  zero := h.zero
  comm i := by rw [← ha, ← hb]; exact h.comm i

private def null : Homotopy (adjoint B ≫ ConnectiveFiber.tr.map (𝟙 B)) 0 := by
  have h := (prism (universal B)).compRight
    ((normalizationAdjunction k).counit.app (ConnectiveFiber.tr.obj B))
  refine retarget h ?_ ?_
  · rw [universal, run_eval, ConnectiveFiber.tr.map_id, Category.comp_id]
    rfl
  · rw [universal, run_eval, first, linear_zero, zero_comp]

private def reverseLinear : free k (based (target B)) ⟶ paths B :=
  (normalizationAdjunction k).homEquiv _ _ (ConnectiveFiber.lift (𝟙 B) (adjoint B) (null B))

private theorem reverseLinear_projection :
    reverseLinear B ≫ projection B = linear (last (target B)) := by
  rw [reverseLinear, projection, ← Adjunction.homEquiv_naturality_right,
    ConnectiveFiber.lift_projection, adjoint, Equiv.apply_symm_apply]

private def back : based (target B) ⟶ space B :=
  generators k _ ≫ underlyingMap (reverseLinear B)

private theorem back_projection : back B ≫ underlyingMap (projection B) = last (target B) := by
  rw [back, Category.assoc]
  change generators k _ ≫ underlyingMap (reverseLinear B ≫ projection B) = _
  rw [reverseLinear_projection, generators_linear]

variable {S T : SSet.{u}} {X Y : SimplicialObject (ModuleCat.{u} k)}

theorem pre_base (a : S ⟶ T) : a ≫ base Y T = base Y S := by
  apply based_ext
  rw [Category.assoc, run_pre, run_base, run_base]
  rfl

theorem diff_map (a b : S ⟶ underlying X) (p : X ⟶ Y) :
    diff X a b ≫ underlyingMap p =
      diff Y (a ≫ underlyingMap p) (b ≫ underlyingMap p) := by
  apply NatTrans.ext
  funext j x
  exact map_sub (p.app j).hom _ _

theorem diff_cancel (a b : S ⟶ underlying X) : diff X a (diff X a b) = b := by
  apply NatTrans.ext
  funext j x
  exact sub_sub_cancel (a.app j x : X.obj j) (b.app j x)

/-- Center the lift at the constant zero path. -/
def inverse : based (target B) ⟶ space B :=
  diff (paths B) (back B) (base (target B) _ ≫ back B)

theorem inverse_projection :
    inverse B ≫ underlyingMap (projection B) = last (target B) := by
  rw [inverse, diff_map, Category.assoc, back_projection, base_last, diff_zero]

theorem inverse_base : base (target B) S ≫ inverse B = zeroOn (paths B) S := by
  rw [inverse, pre_diff, ← Category.assoc, pre_base, diff_self]

open ConnectiveFiber HomologicalComplex AlgebraicTopology TruncatedHom in
private theorem back_eq {S : SSet.{u}} (v : S ⟶ based (target B)) (w : S ⟶ space B)
    (hp : w ≫ underlyingMap (projection B) = v ≫ last (target B))
    (hs : ∀ n (x : S _⦋n⦌), ∑ i : Fin (n+1), (-1 : ℤ)^i.val •
        (project (target B) (n+1) ≫ ((normalizationAdjunction k).counit.app
          (tr.obj B)).f (n+1) ≫ read B (n+1)).hom
          ((run (v ≫ incl _)).app _ (S.σ i x, step i)) =
      (read B (n+1)).hom ((slot B n).hom (w.app _ x))) :
    v ≫ back B = w := by
  let U : free k S ⟶ free k (based (target B)) :=
    CategoryTheory.whiskerRight v (ModuleCat.free k)
  have he : U ≫ reverseLinear B = linear w := by
    apply ((normalizationAdjunction k).homEquiv _ (ConnectiveFiber.fiber (𝟙 B))).symm.injective
    apply ConnectiveFiber.ext (𝟙 B)
    · rw [← Adjunction.homEquiv_naturality_right_symm,
        ← Adjunction.homEquiv_naturality_right_symm]
      congr 1
      change (U ≫ reverseLinear B) ≫ projection B = linear w ≫ projection B
      rw [Category.assoc, reverseLinear_projection]
      apply NatTrans.ext
      funext j
      apply ModuleCat.free_hom_ext
      intro x
      change ModuleCat.freeDesc (M := (target B).obj j) ((last _).app j)
        ((ModuleCat.free k).map (v.app j) (ModuleCat.freeMk x)) =
        (projection B).app j (ModuleCat.freeDesc (M := (paths B).obj j) (w.app j) (ModuleCat.freeMk x))
      rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
      exact congrArg (fun a => a.app j x) hp.symm
    intro n
    apply (cancel_mono (read B (n+1))).mp
    rw [Adjunction.homEquiv_naturality_left_symm, reverseLinear, Equiv.symm_apply_apply,
      Adjunction.homEquiv_symm_apply, comp_f, Category.assoc _ _ (ConnectiveFiber.path _ _), lift_path, comp_f]
    have ep := prism_formula (universal B) v n
      (((normalizationAdjunction k).counit.app (tr.obj B)).f (n+1) ≫ read B (n+1))
      ((linear w).app (op ⦋n⦌) ≫ slot B n ≫ read B (n+1)) (by
        intro x
        specialize hs n x
        rw [run_pre] at hs
        change _ = (read B (n+1)).hom ((slot B n).hom (ModuleCat.freeDesc
          (M := (paths B) _⦋n⦌) (w.app _) (ModuleCat.freeMk x)))
        rw [ModuleCat.freeDesc_apply]
        exact hs)
    change (((normalizedMooreComplex _).map U).f n ≫
      (prism (universal B)).hom n (n+1) ≫
        ((normalizationAdjunction k).counit.app (tr.obj B)).f (n+1)) ≫ _ = _
    rw [Category.assoc, Category.assoc, ep, slot, Category.assoc (project _ _), ← Category.assoc ((linear w).app _),
      project_naturality, Category.assoc, ← Category.assoc, includeN_project, Category.id_comp]
    simp only [Category.assoc]
  apply NatTrans.ext
  funext j x
  have hz := congrArg (fun a => (a.app j).hom (ModuleCat.freeMk x)) he
  change (reverseLinear B).app j ((ModuleCat.free k).map (v.app j) (ModuleCat.freeMk x)) =
    ModuleCat.freeDesc (M := (paths B).obj j) (w.app j) (ModuleCat.freeMk x) at hz
  rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply] at hz
  exact hz

open ConnectiveFiber HomologicalComplex AlgebraicTopology TruncatedHom in
theorem inverse_eq {S : SSet.{u}} (v : S ⟶ based (target B)) (w : S ⟶ space B)
    (hp : w ≫ underlyingMap (projection B) = v ≫ last (target B))
    (hs : ∀ n (x : S _⦋n⦌), ∑ i : Fin (n+1), (-1 : ℤ)^i.val •
        (project (target B) (n+1) ≫ ((normalizationAdjunction k).counit.app
          (tr.obj B)).f (n+1) ≫ read B (n+1)).hom
          ((run (v ≫ incl _)).app _ (S.σ i x, step i)) =
      (read B (n+1)).hom ((slot B n).hom (w.app _ x))) :
    v ≫ inverse B = w := by
  have hz : base (target B) S ≫ back B = zeroOn (paths B) S := by
    apply back_eq
    · rw [base_last]
      apply NatTrans.ext
      funext j x
      exact map_zero ((projection B).app j).hom
    intro n x
    rw [run_base]
    simp only [zeroOn, map_zero, smul_zero, Finset.sum_const_zero]
  rw [inverse, pre_diff, ← Category.assoc v (base _ _), pre_base, hz, diff_zero]
  exact back_eq B v w hp hs

/-- A homotopy between maps over a common base, constant downstairs. -/
structure OverHomotopy {X Y : SSet.{u}} (p : X ⟶ Y) (g : X ⟶ X) where
  hom : X ⊗ I ⟶ X
  start : endpoint X 0 ≫ hom = g
  finish : endpoint X 1 ≫ hom = 𝟙 X
  over : hom ≫ p = hold X ≫ p

abbrev forward := EndpointPath.compare _ B (projection B)

def leftHomotopy : OverHomotopy (underlyingMap (projection B)) (forward B ≫ inverse B) where
  hom := diff (paths B) (hold _) (diff (paths B) (contraction B)
    (contraction B ≫ forward B ≫ inverse B))
  start := by
    rw [pre_diff, pre_diff, ← Category.assoc _ (contraction B),
      contraction_start, Category.id_comp]
    exact diff_cancel (𝟙 _) _
  finish := by
    rw [pre_diff, pre_diff, ← Category.assoc _ (contraction B),
      contraction_end, ← Category.assoc _ (forward B), forward, compare_base, inverse_base,
      diff_self, diff_zero]
    rfl
  over := by
    rw [diff_map, diff_map, Category.assoc, Category.assoc, inverse_projection, forward,
      compare_last, diff_self, diff_zero]

/-- Pointwise subtraction of paths, expressed using the actual exponential. -/
def subtract (a b : S ⟶ based Y) : S ⟶ based Y :=
  pack Y (diff Y (run (a ≫ incl Y)) (run (b ≫ incl Y))) (by
    rw [pre_diff, run_eval, run_eval, Category.assoc, Category.assoc, first]
    exact diff_self Y (zeroOn Y S))

theorem subtract_run (a b : S ⟶ based Y) : run (subtract a b ≫ incl Y) =
    diff Y (run (a ≫ incl Y)) (run (b ≫ incl Y)) := by
  rw [subtract, pack_incl, run_transpose]

theorem pre_subtract (g : T ⟶ S) (a b : S ⟶ based Y) :
    g ≫ subtract a b = subtract (g ≫ a) (g ≫ b) := by
  apply based_ext
  rw [Category.assoc, run_pre, subtract_run, pre_diff, subtract_run,
    Category.assoc, Category.assoc, run_pre g, run_pre g]

theorem subtract_last (a b : S ⟶ based Y) :
    subtract a b ≫ last Y = diff Y (a ≫ last Y) (b ≫ last Y) := by
  rw [subtract, pack_last, pre_diff, run_eval, run_eval, Category.assoc, Category.assoc]

theorem subtract_cancel (a b : S ⟶ based Y) : subtract a (subtract a b) = b := by
  apply based_ext
  rw [subtract_run, subtract_run, diff_cancel]

theorem subtract_self (a : S ⟶ based Y) : subtract a a = base Y S := by
  apply based_ext
  rw [subtract_run, diff_self, run_base]

theorem subtract_base (a : S ⟶ based Y) : subtract a (base Y S) = a := by
  apply based_ext
  rw [subtract_run, run_base, diff_zero]

private def meet {j : SimplexCategoryᵒᵖ} (t s : I.{u}.obj j) : I.{u}.obj j :=
  SSet.stdSimplex.objMk (t.down.toOrderHom ⊓ s.down.toOrderHom)

private def clip (S : SSet.{u}) : (S ⊗ I) ⊗ I ⟶ S ⊗ I where
  app _ x := (x.1.1, meet x.1.2 x.2)
  naturality _ _ _ := rfl

private theorem clip_start :
    endpoint (S ⊗ I) 0 ≫ clip S = hold S ≫ endpoint S 0 := by
  apply NatTrans.ext
  funext j x
  apply Prod.ext
  · rfl
  apply ULift.ext
  change (_ : j.unop ⟶ ⦋1⦌) = _
  ext i
  change (min (x.2.down.toOrderHom i) (0 : Fin 2)).val = 0
  rw [min_eq_right (by simp)]
  rfl

private theorem clip_zero :
    (endpoint S 0 ▷ I) ≫ clip S = hold S ≫ endpoint S 0 := by
  apply NatTrans.ext
  funext j x
  apply Prod.ext
  · rfl
  apply ULift.ext
  change (_ : j.unop ⟶ ⦋1⦌) = _
  ext i
  change (min (0 : Fin 2) (x.2.down.toOrderHom i)).val = 0
  rw [min_eq_left (by simp)]
  rfl

private theorem clip_one :
    (endpoint S 1 ▷ I) ≫ clip S = 𝟙 (S ⊗ I) := by
  apply NatTrans.ext
  funext j x
  apply Prod.ext
  · rfl
  apply ULift.ext
  change (_ : j.unop ⟶ ⦋1⦌) = _
  ext i
  change (min (1 : Fin 2) (x.2.down.toOrderHom i)).val = _
  rw [min_eq_right (by omega)]
  rfl

/-- The standard based path space expands from zero to the identity
by restricting each path to the minimum of its two time coordinates. -/
def expand (Y : SimplicialObject (ModuleCat.{u} k)) : based Y ⊗ I ⟶ based Y :=
  pack Y (clip _ ≫ run (incl Y)) (by
    rw [← Category.assoc, clip_start, Category.assoc, run_eval, first]
    rfl)

theorem expand_zero : endpoint (based Y) 0 ≫ expand Y = base Y (based Y) := by
  apply based_ext
  rw [Category.assoc, run_pre, expand, pack_incl, run_transpose, ← Category.assoc, clip_zero,
    Category.assoc, run_eval, first, run_base]
  rfl

theorem expand_one : endpoint (based Y) 1 ≫ expand Y = 𝟙 _ := by
  apply based_ext
  rw [Category.assoc, run_pre, expand, pack_incl, run_transpose, ← Category.assoc, clip_one,
    Category.id_comp, Category.id_comp]

def rightHomotopy : OverHomotopy (last (target B)) (inverse B ≫ forward B) where
  hom := subtract (hold _ ≫ inverse B ≫ forward B)
    (subtract (expand _ ≫ inverse B ≫ forward B) (expand _))
  start := by
    rw [pre_subtract, pre_subtract, ← Category.assoc _ (expand _), expand_zero,
      ← Category.assoc (base _ _) (inverse B), inverse_base, forward, compare_base, subtract_self,
      subtract_base]
    rfl
  finish := by
    rw [pre_subtract, pre_subtract, ← Category.assoc _ (expand _), expand_one, Category.id_comp]
    exact subtract_cancel (inverse B ≫ forward B) (𝟙 _)
  over := by
    simp only [subtract_last, Category.assoc, forward, compare_last, inverse_projection,
      diff_self, diff_zero]


/-- A fiberwise homotopy pulls back along any cartesian square. -/
def OverHomotopy.baseChange {A P X Y : SSet.{u}} {a : A ⟶ X} {b : A ⟶ P}
    {f : X ⟶ Y} {p : P ⟶ Y} {g : P ⟶ P} (h : OverHomotopy p g)
    (sq : IsPullback a b f p) (e : A ⟶ A) (ha : e ≫ a = a) (hb : e ≫ b = b ≫ g) :
    OverHomotopy a e where
  hom := sq.lift (hold A ≫ a) ((b ▷ I) ≫ h.hom) (by
    rw [Category.assoc, sq.w, Category.assoc, h.over]
    rfl)
  start := by
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, ha]
      rfl
    · rw [Category.assoc, sq.lift_snd, hb, ← Category.assoc,
        show endpoint A 0 ≫ (b ▷ I) = b ≫ endpoint P 0 from rfl, Category.assoc, h.start]
  finish := by
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, Category.id_comp]
      rfl
    · rw [Category.assoc, sq.lift_snd, Category.id_comp, ← Category.assoc,
        show endpoint A 1 ≫ (b ▷ I) = b ≫ endpoint P 1 from rfl, Category.assoc, h.finish,
        Category.comp_id]
  over := sq.lift_fst _ _ _

end GLCFoundations.EndpointPath
