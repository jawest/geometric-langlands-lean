import GLCAffineCartierFlatArrows

/-!
# The signed equation on the original module sheaf

The target of the transported operator represents tensor by the signed
canonical line, using the recovered source isomorphism in the second
variable. Tensoring a base map is characterized by its action on pure
pairs. The horizontal equation is independent of both recoveries.
-/

open CategoryTheory AlgebraicGeometry Opposite GLCSchemeModulePullback
open GLC1.ProjectiveLine.TwoChart (model Side chartMap)
namespace GLCAffineCartier.Recovery
open Regular Geometry Descent Signed TwoChart Forms
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000

theorem tensor_second {Z : Scheme.{u}} {K M S T : Z.Modules}
    (e : M ≅ S) (b : Bilinear K S T) (h : IsTensor b) : IsTensor (onSecond b e.hom) := by
  intro G c
  obtain ⟨f, hf, uniq⟩ := h G (onSecond c e.inv)
  refine ⟨f, ?_, ?_⟩
  · intro U w x
    exact (hf U w (e.hom.val.app (op U) x)).trans (congrArg (c.app U w) (iso_cancel e U x))
  · intro g hg
    apply uniq
    intro U w x
    have hx := hg U w (e.inv.val.app (op U) x)
    change g.val.app (op U) (b.app U w (e.hom.val.app (op U) (e.inv.val.app (op U) x))) = _ at hx
    rw [show e.hom.val.app (op U) (e.inv.val.app (op U) x) = x from iso_cancel e.symm U x] at hx
    exact hx

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
  {M N : (model k).Modules} {P Q : Connections k p}
  (e : M ≅ sheaf (forgetPair P)) (d : N ≅ sheaf (forgetPair Q))
local notation "Z" => model k
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity

def recoveredOperator : OperatorSheaf (model k) :=
  rebase (A := (realizeConnections k p).obj P) e

def recoveredPairing : Bilinear (Signed.canonical k) M (forms P) := onSecond (pairing P) e.hom

theorem recovered_tensor : IsTensor (recoveredPairing (P := P) e) :=
  tensor_second e _ (pairing_tensor P)

theorem recovered_symbol (U : (Z).Opens) (a : Γ(Z, U)) (x : Sec M U) :
    (recoveredPairing (P := P) e).app U ((signedD k p).app U a) x =
      (recoveredOperator (P := P) e).op U (a • x) -
        a • (recoveredOperator (P := P) e).op U x := by
  change (pairing P).app U _ (e.hom.val.app (op U) x) =
    nabla P U (e.hom.val.app (op U) (a • x)) - a • nabla P U (e.hom.val.app (op U) x)
  rw [pairing_symbol, show e.hom.val.app (op U) (a • x) = a • e.hom.val.app (op U) x from
    (e.hom.val.app (op U)).hom.map_smul _ _]

def recoveredMap (f : M ⟶ N) : forms P ⟶ forms Q :=
  tensorMap (P := P) (Q := Q) (e.inv ≫ f ≫ d.hom)

theorem recovered_map (f : M ⟶ N) (U : (Z).Opens) (w : Sec (Signed.canonical k) U) (x : Sec M U) :
    (recoveredMap (P := P) (Q := Q) e d f).val.app (op U)
      ((recoveredPairing (P := P) e).app U w x) =
    (recoveredPairing (P := Q) d).app U w (f.val.app (op U) x) := by
  exact (tensor_apply (P := P) (Q := Q) (e.inv ≫ f ≫ d.hom) U w (e.hom.val.app (op U) x)).trans
    (congrArg (fun y => (pairing Q).app U w (d.hom.val.app (op U) (f.val.app (op U) y)))
      (iso_cancel e U x))

variable {L : FlatChart k p ((pull (chartMap k Side.zero)).obj M)}
  {R : FlatChart k p ((pull (chartMap k Side.infinity)).obj M)}
  {L' : FlatChart k p ((pull (chartMap k Side.zero)).obj N)}
  {R' : FlatChart k p ((pull (chartMap k Side.infinity)).obj N)}

theorem recovered_horizontal (he : Realizes L R P e) (hd : Realizes L' R' Q d) (f : M ⟶ N) :
    Commutes (recoveredOperator (P := P) e).op (recoveredOperator (P := Q) d).op f
      (recoveredMap (P := P) (Q := Q) e d f) ↔
      Horizontal L.D L'.D ((pull j₀).map f) ∧ Horizontal R.D R'.D ((pull j₁).map f) :=
  (commutes_rebase (A := (realizeConnections k p).obj P) (B := (realizeConnections k p).obj Q)
    e d f (recoveredMap (P := P) (Q := Q) e d f)).trans (recovered_charts e d he hd f)

end
end GLCAffineCartier.Recovery
