import GLCAffineCartierFlatFrames

/-! Recover a connection on a chart-affine sheaf. Each chart operator
is p-flat on all opens. The additional test is a single chain rule for
the Laurent transition recovered by the module-sheaf construction. -/

open CategoryTheory AlgebraicGeometry Opposite GLCSchemeModulePullback
open GLC1.ProjectiveLine.TwoChart (model Side chartMap)
namespace GLCAffineCartier.Recovery
open Punctured TwoChart Geometry Regular Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

private theorem cancel_frame {Z : Scheme.{u}} {F G J : Z.Modules}
    {A : SectionOp F} {B : SectionOp G} {D : SectionOp J}
    (f : F ⟶ G) (g : G ≅ J) (a : F ⟶ J) (h : f ≫ g.hom = a)
    (ha : Horizontal A D a) (hg : Horizontal D B g.inv) : Horizontal A B f := by
  have s := horizontal_comp ha hg
  rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id] at s
  exact s

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p] {M : (model k).Modules}
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity

def Compatible (C D : Chart (diffOpen k p))
    (a : (pull j₀).obj M ≅ chartSheaf (forgetChart C))
    (b : (pull j₁).obj M ≅ chartSheaf (forgetChart D)) : Prop :=
  Chain C D (assembled_frames (forgetChart C) (forgetChart D) a b).choose

variable (L : FlatChart k p ((pull (chartMap k Side.zero)).obj M))
  (R : FlatChart k p ((pull (chartMap k Side.infinity)).obj M))

def Realizes (P : Connections k p) (e : M ≅ sheaf (forgetPair P)) : Prop :=
  Horizontal L.D (zeroConnection P).D ((pull j₀).map e.hom) ∧
    Horizontal R.D (infinityConnection P).D ((pull j₁).map e.hom)

theorem connection_recovery (C D : Chart (diffOpen k p))
    (a : (pull j₀).obj M ≅ chartSheaf (forgetChart C))
    (b : (pull j₁).obj M ≅ chartSheaf (forgetChart D))
    (ha : Horizontal L.D (chartAction C) a.hom)
    (hb : Horizontal R.D (chartAction D) b.hom) (hc : Compatible C D a b) :
    ∃ (P : Connections k p) (e : M ≅ sheaf (forgetPair P)), Realizes L R P e := by
  let q := assembled_frames (forgetChart C) (forgetChart D) a b
  let P := flatPair C D q.choose hc
  obtain ⟨e, h₀, h₁⟩ := q.choose_spec
  refine ⟨P, e, ?_, ?_⟩
  · exact cancel_frame _ (recoverZero (forgetPair P)) a.hom h₀ ha (recover_zero P).2
  · exact cancel_frame _ (recoverInfinity (forgetPair P)) b.hom h₁ hb (recover_infinity P).2

end
end GLCAffineCartier.Recovery
