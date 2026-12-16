import GLCOperatorRingSheaf

/-!
# Filtered anti-isomorphism of twisted operator sheaves

Formal transpose on each chart determines the map at every order. The
target ring is opposite, and the target twist is the complementary one.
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
variable (z w : ℤ) (hw : w = -z-2) (U V : (model k).Opens)

private theorem exists_reverse (h : w = -z-2) :
    ∃ F : Operators k z U → Operators k w U, ∀ n s,
      F (embed k z U n s) = embed k w U n (twistedTranspose k z U w h n s) := by
  apply fromLevels k z U (fun n s => embed k w U n (twistedTranspose k z U w h n s))
  intro i j h' s
  rw [twistedTranspose_raise, embed_raise]

def reverseOp (h : w = -z-2) : Operators k z U → Operators k w U :=
  (exists_reverse k z w U h).choose

theorem reverseOp_embed (n : ℕ) (s : TwistedSections k z U n) :
    reverseOp k z w U hw (embed k z U n s) =
      embed k w U n (twistedTranspose k z U w hw n s) :=
  (exists_reverse k z w U hw).choose_spec n s

theorem reverseOp_twice (hz : z = -w-2) (x : Operators k z U) :
    reverseOp k w z U hz (reverseOp k z w U hw x) = x := by
  obtain ⟨n,s,rfl⟩ := bounded k z U x
  rw [reverseOp_embed, reverseOp_embed]
  exact congrArg (embed k z U n) (transposeTo_twice k z U w hw hz s)

theorem reverseOp_filtration (x : Operators k z U) (n : ℕ) :
    reverseOp k z w U hw x ∈ filtration k w U n ↔ x ∈ filtration k z U n := by
  constructor
  · rintro ⟨s,h⟩
    rw [← reverseOp_twice k z w hw U (by omega) x, ← h]
    exact ⟨_, (reverseOp_embed k w z _ U n s).symm⟩
  · rintro ⟨s,rfl⟩
    exact ⟨_, (reverseOp_embed k z w hw U n s).symm⟩

theorem reverseOp_mul (x y : Operators k z U) :
    reverseOp k z w U hw (x*y) = reverseOp k z w U hw y * reverseOp k z w U hw x := by
  obtain ⟨i,s,rfl⟩ := bounded k z U x
  obtain ⟨j,t,rfl⟩ := bounded k z U y
  rw [← embed_compose, reverseOp_embed, twistedTranspose_compose, embed_raise, embed_compose,
    reverseOp_embed, reverseOp_embed]

theorem reverseOp_add (x y : Operators k z U) :
    reverseOp k z w U hw (x+y) = reverseOp k z w U hw x + reverseOp k z w U hw y := by
  obtain ⟨n,s,t,rfl,rfl⟩ := commonBound k z U x y
  rw [← map_add, reverseOp_embed, map_add, map_add, reverseOp_embed, reverseOp_embed]

theorem reverseOp_res (f : V ⟶ U) (x : Operators k z U) :
    reverseOp k z w V hw (restrictOp k z U V f x) =
      restrictOp k w U V f (reverseOp k z w U hw x) := by
  obtain ⟨n,s,rfl⟩ := bounded k z U x
  rw [restrictOp_embed, reverseOp_embed, twistedTranspose_res, reverseOp_embed, restrictOp_embed]

def antiEquiv (h : w = -z-2) : Operators k z U ≃+* (Operators k w U)ᵐᵒᵖ where
  toFun x := MulOpposite.op (reverseOp k z w U h x)
  invFun y := reverseOp k w z U (by clear hw; omega) y.unop
  left_inv := reverseOp_twice k z w h U (by clear hw; omega)
  right_inv y := congrArg MulOpposite.op (reverseOp_twice k w z (by clear hw; omega) U h y.unop)
  map_mul' x y := congrArg MulOpposite.op (reverseOp_mul k z w h U x y)
  map_add' x y := congrArg MulOpposite.op (reverseOp_add k z w h U x y)

def oppositeRings : RingCat.{u} ⥤ RingCat.{u} where
  obj R := RingCat.of Rᵐᵒᵖ
  map f := RingCat.ofHom (RingHom.op f.hom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

def antiNatIso (h : w = -z-2) :
    ringPresheaf k z ≅ ringPresheaf k w ⋙ oppositeRings :=
  NatIso.ofComponents (fun A => (antiEquiv k z w A.unop h).toRingCatIso) (by
    intro A B f
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg MulOpposite.op (reverseOp_res k z w h A.unop B.unop f.unop x))

def oppositeSheaf : TopCat.Sheaf RingCat.{u} (model k).carrier :=
  ⟨ringPresheaf k w ⋙ oppositeRings, TopCat.Presheaf.isSheaf_of_iso
    (antiNatIso k (-w-2) w (by ring)) (ringPresheaf_isSheaf k _)⟩

/-- Formal transpose as an isomorphism of sheaves of rings to the opposite. -/
def antiIso (h : w = -z-2) : ringSheaf k z ≅ oppositeSheaf k w where
  hom := ⟨(antiNatIso k z w h).hom⟩
  inv := ⟨(antiNatIso k z w h).inv⟩
  hom_inv_id := CategoryTheory.Sheaf.Hom.ext (antiNatIso k z w h).hom_inv_id
  inv_hom_id := CategoryTheory.Sheaf.Hom.ext (antiNatIso k z w h).inv_hom_id

theorem antiIso_embed (n : ℕ) (s : TwistedSections k z U n) :
    (antiIso k z w hw).hom.val.app (op U) (embed k z U n s) =
      MulOpposite.op (embed k w U n (twistedTranspose k z U w hw n s)) :=
  congrArg MulOpposite.op (reverseOp_embed k z w hw U n s)

end
end GLCOperatorSheaf
