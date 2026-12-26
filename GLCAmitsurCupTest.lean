import GLCAmitsurCupDG
import GLCAmitsurProdTest
import GLCAmitsurGaussian

/-! The odd pair on the Gaussian cover. The earlier cochain is
supported away from [0]. Composition before projection sees it and
the first horizontal differential tests the sign at a nonempty cut. -/
open CategoryTheory Simplicial
namespace GLCAmitsurCupTest
open GLCAmitsurCup GLCAmitsurProd
open GLCAmitsurWord
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}

open Word
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y Z U : Complex A}



abbrev a : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const _ _ 1
abbrev b : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
abbrev edge := cons a (nil _)

theorem read_cup (p : Bool) (q : ℤ) (y : Maps B Y Z) (x : Maps B X Y) (i) :
    readRows (cup p q y x) i = cuts p y q (readRows x i) :=
  (cuts_pull p q y (x i) (unitAt B X i)).symm

variable (B) (x : strictPart X Y (-1)) (y : strictPart Y Z (-1))

theorem odd_pair :
    readRows (cup true (-1) (liftV B y.val) (hidden B x).val) ⦋1⦌ ⦋1⦌ (nil _) =
      post (unitAt B Z ⦋1⦌) (dot (-1) x.val y.val) := by
  rw [read_cup,cuts]
  have u : readRows (hidden B x).val = omitZero B x.val := read_extend _
  rw [u]
  change dot (-1) (post (unitAt B Y ⦋1⦌) x.val) _ = _
  rw [← dot_pre,liftV_nil,dot_post]

theorem rising :
    readRows (mapD true (hidden B x).val) ⦋0⦌ ⦋1⦌ edge = post (unitAt B Y ⦋1⦌) x.val := by
  have u : readRows (hidden B x).val = omitZero B x.val := read_extend _
  rw [mapD,u,read_extend]
  have v : omitZero B x.val ⦋0⦌ = 0 := if_pos rfl
  have w : omitZero B x.val ⦋1⦌ = atVertices B x.val ⦋1⦌ := if_neg (by decide)
  simp only [GLCAmitsurWord.total,hor,edge,Pi.add_apply,Pi.sub_apply,front,v,w,
    atVertices,signed,rest_zero,Pi.zero_apply,map_zero,sub_zero,add_zero]

theorem crossed :
    readRows (cup true 0 (liftV B y.val) (mapD true (hidden B x).val)) ⦋0⦌ ⦋1⦌ edge =
      -post (unitAt B Z ⦋1⦌) (dot (-1) x.val y.val) := by
  rw [read_cup,edge,cuts,liftV_cons,dot_zero,zero_add,cuts,prefixRow]
  change -dot (-1) (readRows (mapD true (hidden B x).val) ⦋0⦌ ⦋1⦌ edge) _ = _
  rw [rising,← dot_pre,liftV_nil,dot_post]

variable {B} (ε : B →ₗ[A] A)

def readOne (v : Entries X (stage B Z ⦋1⦌)) : Entries X Z :=
  post (leaveLin ε Z) (post ((diagramOf B Z).map b) v)

theorem readOne_unit (hε : ε 1 = 1) (v : Entries X Z) :
    readOne ε (post (unitAt B Z ⦋1⦌) v) = v := by
  have h : post ((diagramOf B Z).map b) (post (unitAt B Z ⦋1⦌) v) =
      post (unitAt B Z ⦋0⦌) v := by
    funext m n
    change (v m n ≫ gen B Z ⦋1⦌ n) ≫ ((diagramOf B Z).map b).f n = v m n ≫ gen B Z ⦋0⦌ n
    rw [Category.assoc,gen_op]
  rw [readOne,h]
  exact base_vertex ε hε v

theorem loses :
    transferred ε (-1) (liftV B y.val) (hidden B x).val = 0 := by
  have h : baseL ε (readRows (hidden B x).val) = 0 := congrArg Subtype.val (lost ε x)
  rw [transferred,h,zero_dot]
  exact map_zero (extendL.comp (vertexL B))

open GLCAmitsurProdTest GLCAmitsurDG GLCAmitsurRoof
open GLCAmitsurGaussian (coeff coeff_one)
abbrev C := GLCAmitsurGaussian.B
abbrev first := hidden C (matrix f)
abbrev second := into C (-1) (matrix g)
abbrev nativePair := convolution C (portion E) (portion F) (portion G) (-1) (-1) second first
abbrev mixed := convolution C (portion E) (portion F) (portion G) (-1) 0 second
  (productStep C (portion E) (portion F) (-1) first)

def scalar (v : Entries (portion E) (portion G)) : ℚ :=
  (e₁.inv ≫ v 2 0 ≫ t.hom).hom (1 : ℚ)

theorem positive : scalar (dot (-1) (matrix f).val (matrix g).val) = 1 := by
  change (e₁.inv ≫ ((matrix f).val 2 1 ≫ (matrix g).val 1 0) ≫ t.hom).hom (1 : ℚ) = 1
  rw [entry f 2 1 (by decide),entry g 1 0 (by decide)]
  change (e₁.inv ≫ (f.v 2 1 (by decide) ≫ g.v 1 0 (by decide)) ≫ t.hom).hom (1 : ℚ) = 1
  rw [hf,hg]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

theorem visible :
    scalar (readOne coeff (readRows nativePair.val ⦋1⦌ ⦋1⦌ (nil _))) = 1 := by
  change scalar (readOne coeff (readRows (cup true (-1) (liftV C (matrix g).val)
    (hidden C (matrix f)).val) ⦋1⦌ ⦋1⦌ (nil _))) = 1
  rw [odd_pair,readOne_unit coeff coeff_one,positive]

theorem sign :
    scalar (readOne coeff (readRows mixed.val ⦋0⦌ ⦋1⦌ edge)) = -1 := by
  change scalar (readOne coeff (readRows (cup true 0 (liftV C (matrix g).val)
    (mapD true (hidden C (matrix f)).val)) ⦋0⦌ ⦋1⦌ edge)) = -1
  rw [crossed]
  have e (v : Entries (portion E) (stage C (portion G) ⦋1⦌)) :
      readOne coeff (-v) = -readOne coeff v := by simp [readOne]
  rw [e,readOne_unit coeff coeff_one]
  have u (v : Entries (portion E) (portion G)) : scalar (-v) = -scalar v := by
    simp [scalar,Preadditive.neg_comp,Preadditive.comp_neg]
  rw [u,positive]

theorem mismatch : nativePair.val ≠ transferred coeff (-1) second.val first.val := by
  have h : transferred coeff (-1) second.val first.val = 0 := loses (matrix f) (matrix g) coeff
  intro bad
  have t := visible
  rw [bad,h] at t
  change scalar (readOne coeff (pre _ (0 : Entries _ _))) = 1 at t
  rw [map_zero,readOne,map_zero,map_zero] at t
  simp [scalar] at t

theorem actual_slot (c) (m n : ℕ) :
    ((tensorActions C (portion E)).act ⦋0⦌ c).f m ≫ mixed.val ⦋0⦌ ⦋1⦌ edge m n =
      mixed.val ⦋0⦌ ⦋1⦌ edge m n ≫
        ((tensorActions C (portion G)).act ⦋1⦌ (changeOf ℚ C a c)).f n := by
  have h := mixed.property.1 ⦋0⦌ ⦋1⦌ edge
  rw [edge,comp,comp,Category.comp_id] at h
  exact (along_iff _ _ _ _).mp h c m n

end
end GLCAmitsurCupTest
