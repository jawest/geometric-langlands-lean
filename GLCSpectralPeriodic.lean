import GLCSpectralPeriodCone

/-!
# Inverting the degree-two operation on resolved maps

The degree-zero fractions form the direct limit of [P,X[2n]] under
right composition with the degree-two resolution map. Use the explicit
quotient of the disjoint union by each successive transition. All Hom
sets here are modulo dg homotopy and compute ordinary localized maps.
-/

open CategoryTheory DualNumber
namespace GLCSpectral
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable (k : Type u) [Field k]

variable {k} {X Y Z : DG k}

abbrev evenProbe (X : DG k) (n : ℕ) := Quotient (resolvedRelation (evenObj n X))

def advanceRep {n : ℕ} (f : resolved k ⟶ evenObj n X) :
    resolved k ⟶ evenObj (n+1 : ℕ) X :=
  ⟨f.val.comp (step k), by
    refine ⟨?_,?_,?_⟩
    · intro j x hx
      change f.val (step k x) ∈ X.M.gr (j+2*((n+1 : ℕ) : ℤ))
      rw [show j+2*((n+1 : ℕ) : ℤ) = j+2+2*n by omega]
      exact f.property.1 _ _ (step_degree k hx)
    · intro x
      change f.val (step k ((ε : k[ε]) • x)) = X.M.act (f.val (step k x))
      rw [step_scalar]
      exact f.property.2.1 _
    · intro x
      change f.val (step k ((ε : k[ε]) • step k x)) = X.M.diff (f.val (step k x))
      rw [step_scalar]
      exact f.property.2.2 _⟩

def advance (X : DG k) (n : ℕ) : evenProbe X n → evenProbe X (n+1) :=
  Quotient.map (advanceRep (n := n) (X := X)) (by
    intro f g h
    obtain ⟨t,hd,ha,he⟩ := (ht_iff f g).mp h
    apply (ht_iff _ _).mpr
    refine ⟨t.comp (step k),?_,?_,?_⟩
    · intro j x hx
      change t (step k x) ∈ X.M.gr (j-1+2*((n+1 : ℕ) : ℤ))
      rw [show j-1+2*((n+1 : ℕ) : ℤ) = j+2-1+2*n by omega]
      exact hd _ _ (step_degree k hx)
    · intro x
      rw [LinearMap.comp_apply,step_scalar]
      exact ha _
    · intro x
      have eq : step k (d k x) = d k (step k x) := step_scalar k ε (step k x)
      rw [LinearMap.comp_apply,LinearMap.comp_apply,eq]
      exact he _)

def probeMap (w : X ⟶ Y) (n : ℕ) : evenProbe X n → evenProbe Y n :=
  (resolvedHom k).map ((evenFunctor k n).map w)

theorem advance_natural (w : X ⟶ Y) (n : ℕ) (a : evenProbe X n) :
    probeMap w (n+1) (advance X n a) = advance Y n (probeMap w n a) := by
  induction a using Quotient.inductionOn
  rfl

inductive fractionRel (X : DG k) : (Σ n, evenProbe X n) → (Σ n, evenProbe X n) → Prop
  | next (n : ℕ) (a : evenProbe X n) : fractionRel X ⟨n,a⟩ ⟨n+1,advance X n a⟩

def fractions (X : DG k) := Quot (fractionRel X)

def fraction (X : DG k) (n : ℕ) (a : evenProbe X n) : fractions X := Quot.mk _ ⟨n,a⟩

theorem fraction_next (X : DG k) (n : ℕ) (a : evenProbe X n) :
    fraction X n a = fraction X (n+1) (advance X n a) :=
  Quot.sound (fractionRel.next n a)

def fractionLift {T : Type u} (g : ∀ n, evenProbe X n → T)
    (h : ∀ n a, g n a = g (n+1) (advance X n a)) : fractions X → T :=
  Quot.lift (fun a => g a.1 a.2) (by rintro _ _ ⟨n,a⟩; exact h n a)

theorem fraction_ext {T : Type u} (g h : fractions X → T)
    (e : ∀ n a, g (fraction X n a) = h (fraction X n a)) : g = h := by
  funext x
  induction x using Quot.inductionOn with
  | _ x => exact e x.1 x.2

def fractionMap (w : X ⟶ Y) : fractions X → fractions Y :=
  fractionLift (fun n a => fraction Y n (probeMap w n a)) (by
    intro n a
    dsimp only
    rw [advance_natural]
    exact fraction_next _ _ _)

theorem fractionMap_apply (w : X ⟶ Y) (n : ℕ) (a : evenProbe X n) :
    fractionMap w (fraction X n a) = fraction Y n (probeMap w n a) := rfl

def periodic (K : Type u) [Field K] : DG K ⥤ Type u where
  obj := fractions
  map := fractionMap
  map_id _ := by
    apply fraction_ext
    intro n a
    induction a using Quotient.inductionOn
    rfl
  map_comp _ _ := by
    apply fraction_ext
    intro n a
    induction a using Quotient.inductionOn
    rfl

theorem periodic_bijective (w : X ⟶ Y) (h : ∀ n, Function.Bijective (probeMap w n)) :
    Function.Bijective (fractionMap w) := by
  let e (n : ℕ) := Equiv.ofBijective _ (h n)
  have eq (n : ℕ) (a : evenProbe Y n) :
      (e (n+1)).symm (advance Y n a) = advance X n ((e n).symm a) := by
    apply (e (n+1)).injective
    rw [Equiv.apply_symm_apply]
    exact ((advance_natural w n ((e n).symm a)).trans
      (congrArg (advance Y n) ((e n).apply_symm_apply a))).symm
  let g := fractionLift (X := Y) (fun n a => fraction X n ((e n).symm a)) (by
    intro n a
    dsimp only
    rw [eq]
    exact fraction_next _ _ _)
  have left : g ∘ fractionMap w = id := by
    apply fraction_ext
    intro n a
    exact congrArg (fraction X n) ((e n).symm_apply_apply a)
  have right : fractionMap w ∘ g = id := by
    apply fraction_ext
    intro n a
    exact congrArg (fraction Y n) ((e n).apply_symm_apply a)
  exact ⟨Function.LeftInverse.injective (g := g) (congrFun left),
    Function.RightInverse.surjective (g := g) (congrFun right)⟩

theorem periodic_inverts (K : Type u) [Field K] : (qis K).IsInvertedBy (periodic K) := by
  intro A B w hw
  apply (isIso_iff_bijective _).mpr
  exact periodic_bijective w (fun n =>
    (isIso_iff_bijective _).mp (resolved_inverts K _ (even_qis n _ hw)))

end
end GLCSpectral
