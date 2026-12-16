import GLCAffineCartierForget

/-!
# Detect a horizontal square by the two projections

For each chart, every section lifts on its image open. Thus equality
after projecting the differential square tests the entire chart map.
-/

open CategoryTheory Opposite AlgebraicGeometry
open GLCSchemeModulePullback GLCSchemeModuleComposition
namespace GLCAffineCartier.Descent
open Geometry Regular
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

section
variable {X Z : Scheme.{u}} (j : X ⟶ Z) [IsOpenImmersion j]
  {M N : X.Modules} {F G F' G' : Z.Modules}
  (D : ∀ U, Sec F U →+ Sec G U) (E : ∀ U, Sec F' U →+ Sec G' U)
  (f : F ⟶ F') (g : G ⟶ G')

def Commutes : Prop := ∀ U (x : Sec F U),
    g.val.app (op U) (D U x) = E U (f.val.app (op U) x)

def After (b : G' ⟶ (push j).obj N) : Prop := ∀ U (x : Sec F U),
    b.val.app (op U) (g.val.app (op U) (D U x)) =
      b.val.app (op U) (E U (f.val.app (op U) x))

theorem after_iff (a : F ⟶ (push j).obj M) (b : G ⟶ (push j).obj M)
    (a' : F' ⟶ (push j).obj N) (b' : G' ⟶ (push j).obj N)
    (L : SectionOp M) (T : SectionOp N) (u : M ⟶ N)
    (surj : ∀ U : Z.Opens, U ≤ j.opensRange → Function.Bijective (a.val.app (op U)))
    (hd : ∀ U x, b.val.app (op U) (D U x) = (L.direct j).app U (a.val.app (op U) x))
    (he : ∀ U x, b'.val.app (op U) (E U x) = (T.direct j).app U (a'.val.app (op U) x))
    (hf : f ≫ a' = a ≫ (push j).map u) (hg : g ≫ b' = b ≫ (push j).map u) :
    After j D E f g b' ↔ Horizontal L T u := by
  have aux (U : Z.Opens) (x : Sec F U) :
      b'.val.app (op U) (g.val.app (op U) (D U x)) =
        b'.val.app (op U) (E U (f.val.app (op U) x)) ↔
      u.val.app (op (j ⁻¹ᵁ U)) (L.app _ (a.val.app (op U) x)) =
        T.app _ (u.val.app (op (j ⁻¹ᵁ U)) (a.val.app (op U) x)) := by
    have hh : a'.val.app (op U) (f.val.app (op U) x) =
        u.val.app (op (j ⁻¹ᵁ U)) (a.val.app (op U) x) :=
      congrArg (fun t : F ⟶ (push j).obj N => t.val.app (op U) x) hf
    have hk : b'.val.app (op U) (g.val.app (op U) (D U x)) =
        u.val.app (op (j ⁻¹ᵁ U)) (b.val.app (op U) (D U x)) :=
      congrArg (fun t : G ⟶ (push j).obj N => t.val.app (op U) (D U x)) hg
    rw [hk, hd, he, hh]
    rfl
  constructor
  · intro h V
    have ht (U : Z.Opens) (hu : U ≤ j.opensRange) (x : Sec M (j ⁻¹ᵁ U)) :
        u.val.app (op _) (L.app _ x) = T.app _ (u.val.app (op _) x) := by
      obtain ⟨s, rfl⟩ := (surj U hu).2 x
      exact (aux U s).mp (h U s)
    have t := ht (j ''ᵁ V) ((j.image_le_image_of_le le_top).trans
      (j.image_top_eq_opensRange).le)
    rw [j.preimage_image_eq] at t
    exact t
  · exact fun h U x => (aux U x).mpr (h _ _)

end

section
variable {W X Y Z : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
  {M : X.Modules} {N : Y.Modules} {D : W.Modules}
  (h : IsPullback p q i j) (a : (pull p).obj M ≅ D) (b : (pull q).obj N ≅ D)

theorem section_ext (U : Z.Opens) {x y : Sec (glue h a b) U}
    (hl : (left h a b).val.app (op U) x = (left h a b).val.app (op U) y)
    (hr : (right h a b).val.app (op U) x = (right h a b).val.app (op U) y) : x = y :=
  ((sections_iff h a b U _ _).mpr (compatible h a b U y)).unique ⟨hl, hr⟩ ⟨rfl, rfl⟩

end
end
end GLCAffineCartier.Descent
