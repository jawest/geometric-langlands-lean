import GLCAmitsurProdMap
import GLCMappingSimplicialAssoc

/-! Field case. Associativity holds on all simplices. The two unit
actions equal the comparison idempotent. Its homotopy to the identity
is stationary on the embedded dg mapping object. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open GLCAmitsurRoof GLCAmitsurLong GLCFoundations
open GLCFoundations.AlexanderWhitney
open GLCAmitsurDG hiding project
open scoped TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 590000
set_option synthInstance.maxHeartbeats 230000
namespace GLCAmitsurProd

open GLCFoundations.SimplicialModule (underlying)
open GLCDKFree (value endAt forgetMap)
variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]
variable (E F G H : ZCh k) [E.IsStrictlyGE 0] [F.IsStrictlyGE 0]
  [G.IsStrictlyGE 0] [H.IsStrictlyGE 0]
variable (ε : B →ₗ[k] k) (hε : ε 1 = 1) {n : ℕ}

abbrev inject (E F : ZCh k) [F.IsStrictlyGE 0] (B : Type u) [CommRing B] [Algebra k B]
    {n : ℕ} (x : (dg E F) _⦋n⦌) := ((embed E F B).app (op ⦋n⦌)).hom x

abbrev extract (x : (simplicialWord E F B) _⦋n⦌) :=
  ((GLCAmitsurDG.project E F ε).app (op ⦋n⦌)).hom x

include hε in
theorem extract_inject (x : (dg E F) _⦋n⦌) :
    extract E F ε (inject E F B x) = x :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app
    (split E F ε hε) (op ⦋n⦌))) x

def mul (g : (simplicialWord F G B) _⦋n⦌) (f : (simplicialWord E F B) _⦋n⦌) :=
  ((compose E F G ε).app (op ⦋n⦌)).hom (g ⊗ₜ[k] f)

theorem formula (g : (simplicialWord F G B) _⦋n⦌) (f : (simplicialWord E F B) _⦋n⦌) :
    mul E F G ε g f =
      inject E G B (composeSimplex k E F G (extract F G ε g) (extract E F ε f)) := rfl

include hε in
theorem assoc (h : (simplicialWord G H B) _⦋n⦌) (g : (simplicialWord F G B) _⦋n⦌)
    (f : (simplicialWord E F B) _⦋n⦌) :
    mul E F H ε (mul F G H ε h g) f = mul E G H ε h (mul E F G ε g f) := by
  simp only [formula,extract_inject _ _ ε hε,composeSimplex_assoc]

def unit (E : ZCh k) [E.IsStrictlyGE 0] (B : Type u) [CommRing B] [Algebra k B] :
    pointwiseUnit k ⟶ simplicialWord E E B := simplicialId k E ≫ embed E E B

def leftAction : simplicialWord E F B ⟶ simplicialWord E F B :=
  (pointwiseLeft _).inv ≫ pointwiseMap _ _ (unit F B) (𝟙 _) ≫ compose E F F ε

def rightAction : simplicialWord E F B ⟶ simplicialWord E F B :=
  (pointwiseRight _).inv ≫ pointwiseMap _ _ (𝟙 _) (unit E B) ≫ compose E E F ε

abbrev residual := GLCAmitsurDG.project E F ε ≫ embed E F B

include hε in
theorem left : leftAction E F ε = residual E F ε := by
  apply NatTrans.ext
  funext t
  let n := t.unop.len
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (simplicialWord E F B) _⦋n⦌ at x
  let a := ((simplicialId k F).app (op ⦋n⦌)).hom (1:k)
  change mul E F F ε (inject F F B a) x = inject E F B (extract E F ε x)
  rw [formula,extract_inject _ _ ε hε]
  congr 1
  have d := congrArg (fun v => (ModuleCat.Hom.hom v) ((1:k) ⊗ₜ[k] extract E F ε x))
    (NatTrans.congr_app (simplicialComp_leftId k E F) (op ⦋n⦌))
  exact d.trans (one_smul k (extract E F ε x))

include hε in
theorem right : rightAction E F ε = residual E F ε := by
  apply NatTrans.ext
  funext t
  let n := t.unop.len
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (simplicialWord E F B) _⦋n⦌ at x
  let a := ((simplicialId k E).app (op ⦋n⦌)).hom (1:k)
  change mul E E F ε x (inject E E B a) = inject E F B (extract E F ε x)
  rw [formula,extract_inject _ _ ε hε]
  congr 1
  have d := congrArg (fun v => (ModuleCat.Hom.hom v) (extract E F ε x ⊗ₜ[k] (1:k)))
    (NatTrans.congr_app (simplicialComp_rightId k E F) (op ⦋n⦌))
  exact d.trans (one_smul k (extract E F ε x))

include hε in
theorem units :
    ∃ C : underlying (simplicialWord E F B) ⊗ Δ[1] ⟶ underlying (simplicialWord E F B),
      endAt _ 0 ≫ C = 𝟙 _ ∧ endAt _ 1 ≫ C = forgetMap (leftAction E F ε) ∧
      endAt _ 1 ≫ C = forgetMap (rightAction E F ε) ∧
      ∀ t (x : (dg E F).obj t) s, value C t ((embed E F B).app t x) s = (embed E F B).app t x := by
  obtain ⟨_,C,a,b,c⟩ := deformation E F ε hε
  rw [left E F ε hε,right E F ε hε]
  exact ⟨C,a,b,b,c⟩

end GLCAmitsurProd
