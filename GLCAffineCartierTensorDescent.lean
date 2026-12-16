import GLCAffineCartierTensorArrow

/-!
# Tensoring an arbitrary matching map

The Leibniz symbols intertwine even when the connections do not.
Projecting to each chart reduces their comparison to linearity of the
chart map over the derivative of the restricted scalar.
-/

open CategoryTheory AlgebraicGeometry Opposite GLCSchemeModulePullback
open GLC1.ProjectiveLine.TwoChart (model Side chartMap)
namespace GLCAffineCartier.Signed
open TwoChart Geometry Regular Forms Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] [NeZero p]
local notation "Z" => model k
section
variable (j : line k ⟶ model k) {M N : (line k).Modules} {F G F' G' : (model k).Modules}

private theorem chart_symbol (D : ∀ U, Sec F U →+ Sec G U)
    (a : F ⟶ (push j).obj M) (b : G ⟶ (push j).obj M) (L : FlatChart k p M)
    (hd : ∀ U x, b.val.app (op U) (D U x) = L.D.app (j ⁻¹ᵁ U) (a.val.app (op U) x))
    (U : (Z).Opens) (r : Γ(Z, U)) (x : Sec F U) :
    b.val.app (op U) (D U (r • x) - r • D U x) =
      derive (scalar k p) (j ⁻¹ᵁ U) (j.app U r) • (show Sec M (j ⁻¹ᵁ U) from a.val.app (op U) x) := by
  have ha : a.val.app (op U) (r • x) = r • a.val.app (op U) x := (a.val.app (op U)).hom.map_smul _ _
  have hb : b.val.app (op U) (r • D U x) = r • b.val.app (op U) (D U x) :=
    (b.val.app (op U)).hom.map_smul _ _
  rw [map_sub, hb, hd, hd, ha]
  let y : Sec M (j ⁻¹ᵁ U) := a.val.app (op U) x
  change L.D.app _ (j.app U r • y) - j.app U r • L.D.app _ y = _
  rw [L.leibniz, add_sub_cancel_right]

private theorem natural_symbol (D : ∀ U, Sec F U →+ Sec G U) (E : ∀ U, Sec F' U →+ Sec G' U)
    (f : F ⟶ F') (g : G ⟶ G')
    (a : F ⟶ (push j).obj M) (b : G ⟶ (push j).obj M)
    (a' : F' ⟶ (push j).obj N) (b' : G' ⟶ (push j).obj N)
    (L : FlatChart k p M) (T : FlatChart k p N) (u : M ⟶ N)
    (hd : ∀ U x, b.val.app (op U) (D U x) = L.D.app (j ⁻¹ᵁ U) (a.val.app (op U) x))
    (he : ∀ U x, b'.val.app (op U) (E U x) = T.D.app (j ⁻¹ᵁ U) (a'.val.app (op U) x))
    (hf : f ≫ a' = a ≫ (push j).map u) (hg : g ≫ b' = b ≫ (push j).map u)
    (U : (Z).Opens) (r : Γ(Z, U)) (x : Sec F U) :
    b'.val.app (op U) (g.val.app (op U) (D U (r • x) - r • D U x)) =
      b'.val.app (op U) (E U (r • f.val.app (op U) x) - r • E U (f.val.app (op U) x)) := by
  have hh : a'.val.app (op U) (f.val.app (op U) x) =
      u.val.app (op (j ⁻¹ᵁ U)) (a.val.app (op U) x) :=
    congrArg (fun t : F ⟶ (push j).obj N => t.val.app (op U) x) hf
  have hk (y : Sec G U) : b'.val.app (op U) (g.val.app (op U) y) =
      u.val.app (op (j ⁻¹ᵁ U)) (b.val.app (op U) y) :=
    congrArg (fun t : G ⟶ (push j).obj N => t.val.app (op U) y) hg
  rw [hk, chart_symbol j D a b L hd, chart_symbol j E a' b' T he, hh]
  exact (u.val.app (op (j ⁻¹ᵁ U))).hom.map_smul _ _

end

variable {P Q : Connections k p} (f : forgetPair P ⟶ forgetPair Q)
local notation "O" => ordinary k
local notation "T" => formFrame k
local notation "M" => sheaf (forgetPair P)
local notation "A" => forgetPair P
local notation "B" => forgetPair Q

theorem symbol_natural (U : (Z).Opens) (r : Γ(Z, U)) (x : Sec M U) :
    (descend T f).val.app (op U) (symbol P U r x) =
      symbol Q U r ((descend O f).val.app (op U) x) := by
  apply Descent.section_ext (intersection k) ((T).iso B) (infinityFrame B) U
  · exact natural_symbol (chartMap k Side.zero) (nabla P) (nabla Q) (descend O f) (descend T f)
      (fst O A) (fst T A) (fst O B) (fst T B) (regularChart P.zero.affine)
      (regularChart Q.zero.affine) (chartArrow f.zero) (nabla_zero P) (nabla_zero Q)
      (descend_fst O f) (descend_fst T f) U r x
  · exact natural_symbol (chartMap k Side.infinity) (nabla P) (nabla Q) (descend O f) (descend T f)
      (snd O A) (snd T A) (snd O B) (snd T B) (regularChart P.infinity.affine)
      (regularChart Q.infinity.affine) (chartArrow f.infinity) (nabla_infinity P) (nabla_infinity Q)
      (descend_snd O f) (descend_snd T f) U r x

theorem tensor_descend :
    tensorMap (P := P) (Q := Q) (descend O f) = descend T f := by
  apply tensor_unique
  intro U w x
  apply (atlas k).detect (N := forms Q) (U := U)
  intro V i hv
  rw [← PresheafOfModules.naturality_apply, (pairing P).res, (pairing Q).res,
    ← PresheafOfModules.naturality_apply]
  obtain ⟨a, b, hb⟩ := signed_generator p V hv ((canonical k).val.map i.op w)
  rw [← hb, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    pairing_symbol, pairing_symbol]
  exact congrArg (fun z : Sec (forms Q) V => a • z)
    (symbol_natural (P := P) (Q := Q) f V b _)

end
end GLCAffineCartier.Signed
