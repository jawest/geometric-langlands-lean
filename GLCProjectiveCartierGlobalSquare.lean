import GLCProjectiveCartierDirectGlue

/-! Pushforward along a commuting square, with all transports explicit.
The last lemma pastes the two squares at an overlap boundary. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Global
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open TwoChart Direct Polynomial

variable {S T U : Scheme.{u}}

def move {f g : S ⟶ T} (e : f = g) (M : S.Modules) :
    (push f).obj M ≅ (push g).obj M := by
  subst g
  exact Iso.refl _

theorem move_top {f g : S ⟶ T} (e : f = g) (M : S.Modules) (x : M.val.obj (op ⊤)) :
    (move e M).hom.val.app (op ⊤) x = x := by
  subst g
  rfl

private theorem move_app {f g : S ⟶ T} (e : f = g) {M N : S.Modules} (a : M ⟶ N)
    (U : T.Opens) (x : Sec M (f ⁻¹ᵁ U)) :
    HEq (a.val.app (op (g ⁻¹ᵁ U)) ((move e M).hom.val.app (op U) x))
      (a.val.app (op (f ⁻¹ᵁ U)) x) := by
  subst g
  rfl

private theorem move_value {f g : S ⟶ T} (e : f = g) (M : S.Modules)
    (U : T.Opens) (x : Sec M (f ⁻¹ᵁ U)) :
    HEq ((move e M).hom.val.app (op U) x) x := by
  subst g
  rfl

variable {i : T ⟶ U} {j : S ⟶ T} {l : S ⟶ U} {a : T ⟶ T} {b : S ⟶ S} {F : U ⟶ U}

def swap (e : i ≫ F = a ≫ i) (M : T.Modules) :
    (push F).obj ((push i).obj M) ≅ (push i).obj ((push a).obj M) :=
  move e M

theorem swap_top (e : i ≫ F = a ≫ i) (M : T.Modules) (x : M.val.obj (op ⊤)) :
    (swap e M).hom.val.app (op ⊤) x = x :=
  move_top e M x

def via (e : i ≫ F = a ≫ i) {M N : T.Modules} (u : (push a).obj M ≅ N) :
    (push F).obj ((push i).obj M) ≅ (push i).obj N :=
  swap e M ≪≫ (push i).mapIso u

theorem paste (w : j ≫ i = l) (e : i ≫ F = a ≫ i) (q : j ≫ a = b ≫ j)
    (r : l ≫ F = b ≫ l) {M N : T.Modules} {D E : S.Modules}
    (u : (push a).obj M ≅ N) (v : (push b).obj D ≅ E)
    (f : M ⟶ (push j).obj D) (g : N ⟶ (push j).obj E)
    (h : u.hom ≫ g = (push a).map f ≫ (swap q D).hom ≫ (push j).map v.hom) :
    (push F).map (bring i j l w f) ≫ (via r v).hom = (via e u).hom ≫ bring i j l w g := by
  subst l
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨V⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y := (move e M).hom.val.app (op V) x
  refine Eq.trans ?_ (congrArg (fun t : (push a).obj M ⟶ (push j).obj E =>
    t.val.app (op (i ⁻¹ᵁ V)) y) h.symm)
  exact congrArg (v.hom.val.app (op (j ⁻¹ᵁ (i ⁻¹ᵁ V)))) (eq_of_heq
    ((move_value r D V (f.val.app (op (i ⁻¹ᵁ (F ⁻¹ᵁ V))) x)).trans
      ((move_value q D (i ⁻¹ᵁ V) (f.val.app (op (a ⁻¹ᵁ (i ⁻¹ᵁ V))) y)).trans
        (move_app e f V x)).symm))

end
end GLC1.ProjectiveLine.Cartier.Global
