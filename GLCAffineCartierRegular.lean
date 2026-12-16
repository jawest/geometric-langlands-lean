import GLCAffineCartierCovariance
import GLCAffineCartierFrames

/-!
# Regular chart connections and their morphisms

On all opens of the polynomial chart the Leibniz rule uses the derivative
of regular functions obtained by localization. A module map is horizontal
exactly when its tilde morphism intertwines these section operators.
-/

open CategoryTheory Opposite AlgebraicGeometry ModuleCat Polynomial
open GLCAffineTildeHomUnique GLCAffineTildeFunctor
namespace GLCAffineCartier.Regular
open Punctured TwoChart Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

section
variable {Y : Scheme.{u}} {F G H : Y.Modules}

theorem horizontal_comp {D : SectionOp F} {E : SectionOp G} {T : SectionOp H}
    {f : F ⟶ G} {g : G ⟶ H} (s : Horizontal D E f) (t : Horizontal E T g) :
    Horizontal D T (f ≫ g) := fun U x =>
  (congrArg (g.val.app (op U)) (s U x)).trans (t U _)

theorem iso_cancel (e : F ≅ G) (U : Y.Opens) (x : Sec F U) :
    e.inv.val.app (op U) (e.hom.val.app (op U) x) = x :=
  congrArg (fun f : F ⟶ F => f.val.app (op U) x) e.hom_inv_id

def transport (e : F ≅ G) (D : SectionOp G) : SectionOp F where
  app U := (e.inv.val.app (op U)).hom.toAddMonoidHom.comp
    ((D.app U).comp (e.hom.val.app (op U)).hom.toAddMonoidHom)
  res := by
    intro U V i x
    change e.inv.val.app (op V) (D.app V (e.hom.val.app (op V) (F.val.map i.op x))) = _
    rw [PresheafOfModules.naturality_apply, D.res, PresheafOfModules.naturality_apply]
    rfl

theorem transport_hom (e : F ≅ G) (D : SectionOp G) :
    Horizontal (transport e D) D e.hom :=
  fun U x => iso_cancel e.symm U (D.app U (e.hom.val.app (op U) x))

theorem transport_inv (e : F ≅ G) (D : SectionOp G) :
    Horizontal D (transport e D) e.inv := by
  intro U x
  change _ = e.inv.val.app (op U) (D.app U (e.hom.val.app (op U) (e.inv.val.app (op U) x)))
  rw [show e.hom.val.app (op U) (e.inv.val.app (op U) x) = x from iso_cancel e.symm U x]

end

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
local notation "A" => Spec (CommRingCat.of k[X])

structure FlatChart (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p]
    (F : (Spec (.of k[X])).Modules) where
  D : SectionOp F
  leibniz : Leibniz (scalar k p) D
  nil : ∀ U (x : Sec F U), (D.app U)^[p] x = 0

def liftChart {F G : (Spec (.of k[X])).Modules} (e : F ≅ G) (L : FlatChart k p G) :
    FlatChart k p F where
  D := transport e L.D
  leibniz := by
    intro U a x
    apply (ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation.{u} (A).ringCatSheaf (op U)).mapIso e).hom).1
    change e.hom.val.app (op U) ((transport e L.D).app U _) =
      e.hom.val.app (op U) (_ + _)
    rw [transport_hom, map_add]
    have lin (b : Γ(A, U)) (z : Sec F U) : e.hom.val.app (op U) (b • z) =
        b • e.hom.val.app (op U) z := (e.hom.val.app (op U)).hom.map_smul _ _
    rw [lin, lin, lin, transport_hom, L.leibniz]
  nil := by
    intro U x
    have h : Function.Semiconj (e.hom.val.app (op U)) ((transport e L.D).app U) (L.D.app U) :=
      transport_hom e L.D U
    have hh := h.iterate_right p x
    rw [L.nil] at hh
    exact (iso_cancel e U _).symm.trans
      ((congrArg (e.inv.val.app (op U)) hh).trans (map_zero (e.inv.val.app (op U)).hom))

def regularChart (P : Differential k p) :
    FlatChart k p (tilde ((underlyingFunctor k p).obj P)) where
  D := action _ (affine P)
  leibniz := action_leibniz _ _ _ P.conn.leibniz
  nil := action_nil _ _ P.nil

theorem tilde_horizontal_iff (P Q : Differential k p) (f : P.carrier →ₗ[k[X]] Q.carrier) :
    let a := ModuleCat.ofHom (X := (underlyingFunctor k p).obj P)
      (Y := (underlyingFunctor k p).obj Q) f
    Horizontal (regularChart P).D (regularChart Q).D ((tildeFunctor k[X]).map a) ↔
      Function.Semiconj f P.conn.op Q.conn.op := by
  intro a
  let M := (underlyingFunctor k p).obj P
  let N := (underlyingFunctor k p).obj Q
  let g : tilde M ⟶ tilde N := (tildeFunctor k[X]).map a
  have hn (x : M) : g.val.app (op ⊤) (numerator M ⊤ x) = numerator N ⊤ (a x) :=
    GLCAffineTildeMap.onSections_const a.hom ⊤ x 1 (fun _ _ => Submonoid.one_mem _)
  change Horizontal (action M (affine P)) (action N (affine Q)) g ↔ _
  constructor
  · intro h x
    have e := h ⊤ (numerator M ⊤ x)
    rw [action_numerator, hn, hn, action_numerator] at e
    exact numerator_injective N e
  · intro h
    apply numerator_test M _ _ _ (action_power M (affine P)) (action_power N (affine Q))
    intro x
    rw [action_numerator, hn, hn, action_numerator]
    exact congrArg (numerator N ⊤) (h x)

end
end GLCAffineCartier.Regular
