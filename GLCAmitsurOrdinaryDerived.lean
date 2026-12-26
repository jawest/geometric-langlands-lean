import GLCAmitsurOrdinaryMap
import GLCBoundedDerived

/-! Compare the ordinary vertex classes with morphisms of the derived
category. A representative determines the value uniquely. -/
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

def baseClass (f : E.val ⟶ F.val) : arrows (source A) E F :=
  (source A).hZeroClass (x := E) (y := F) (cochainCycleOfHom A f)

def encode (f : E.val ⟶ F.val) : W B E F := lift B E F (baseClass E F f)

theorem base_onto : Function.Surjective (baseClass E F) := by
  intro a
  obtain ⟨x,rfl⟩ := Quotient.exists_rep (s := (source A).boundarySetoid E F) a
  let g := cochainHomOfCycle A (F := E.val) (G := F.val) x
  refine ⟨g,congrArg (fun y : (source A).CyclesZero E F => (source A).hZeroClass y)
    (show cochainCycleOfHom A g = x from Subtype.ext ?_)⟩
  exact ofHom_cochainHomOfCycle A (F := E.val) (G := F.val) x

theorem base_comp (f : E.val ⟶ F.val) (g : F.val ⟶ G.val) :
    baseClass E G (f ≫ g) = baseClass E F f ≫ baseClass F G g := by
  let x : (source A).CyclesZero E F := cochainCycleOfHom A f
  let y : (source A).CyclesZero F G := cochainCycleOfHom A g
  apply congrArg (fun z : (source A).CyclesZero E G => (source A).hZeroClass z)
    (show cochainCycleOfHom A (f ≫ g) = (source A).cycleComp x y from Subtype.ext ?_)
  exact Cochain.ofHom_comp f g

omit [Module.FaithfullyFlat A B] in
theorem encode_comp (f : E.val ⟶ F.val) (g : F.val ⟶ G.val) :
    encode B E G (f ≫ g) = encode B E F f ≫ encode B F G g := by
  rw [encode,base_comp]
  exact (strictDG A B).hZero.map_comp _ _

omit [Module.FaithfullyFlat A B] in
theorem encode_id : encode B E E (𝟙 E.val) = 𝟙 ((model A B).hZeroObj E.val) :=
  (strictDG A B).hZero.map_id ((source A).hZeroObj E)

include b p
theorem encode_onto : Function.Surjective (encode B E F) :=
  (lift_bijective B E F b p).surjective.comp (base_onto E F)

theorem encode_eq (f g : E.val ⟶ F.val) :
    encode B E F f = encode B E F g ↔ Q.map f = Q.map g := by
  rw [encode,encode,(lift_bijective B E F b p).injective.eq_iff,
    GLCBoundedProjective.detected b p]
  exact cochainHZeroClass_eq_iff_homotopy A f g

def derived : W B E F ≃ (Q.obj E.val ⟶ Q.obj F.val) where
  toFun x := Q.map ((encode_onto B E F b p x).choose)
  invFun y := encode B E F ((GLCBoundedProjective.represented b p y).choose)
  left_inv x := by
    let f := (encode_onto B E F b p x).choose
    exact ((encode_eq B E F b p _ f).mpr
      (GLCBoundedProjective.represented b p (Q.map f)).choose_spec).trans
        (encode_onto B E F b p x).choose_spec
  right_inv y := ((encode_eq B E F b p _ _).mp
    (encode_onto B E F b p _).choose_spec).trans (GLCBoundedProjective.represented b p y).choose_spec

theorem derived_encode (f : E.val ⟶ F.val) :
    derived B E F b p (encode B E F f) = Q.map f :=
  (encode_eq B E F b p _ f).mp (encode_onto B E F b p _).choose_spec

theorem derived_id :
    derived B E E b p (𝟙 _) = 𝟙 (Q.obj E.val) := by
  rw [← encode_id,derived_encode,Q.map_id]

include c q in
theorem derived_comp (x : W B E F) (y : W B F G) :
    derived B E G b p (x ≫ y) = derived B E F b p x ≫ derived B F G c q y := by
  obtain ⟨f,rfl⟩ := encode_onto B E F b p x
  obtain ⟨g,rfl⟩ := encode_onto B F G c q y
  rw [← encode_comp,derived_encode,derived_encode,derived_encode,Q.map_comp]

include c q in
theorem derived_vertices (x : V (model A B) E.val F.val) (y : V (model A B) F.val G.val) :
    derived B E G b p (component (model A B) E.val G.val
      (multiply (model A B) E.val F.val G.val y x)) =
    derived B E F b p (component (model A B) E.val F.val x) ≫
      derived B F G c q (component (model A B) F.val G.val y) := by
  rw [component_mul,derived_comp B E F G b p c q]

end GLCAmitsurOrdinary
