import GLCOperatorTransposeSheaf

/-!
# The ring of twisted operators of finite order on a projective open

Take the union inside the product of the two actual chart endomorphism rings.
An order bound is a property of a pair, not part of its data.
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
open GLCPrincipal

def affOne (A : Domain k) : Sections k A 0 :=
  (operator k A 0).symm ⟨1, by simpa using mult_order_zero k (Functions k A) 1⟩

theorem operator_affOne (A : Domain k) : (operator k A 0 (affOne k A)).val = 1 := by
  rw [affOne, LinearEquiv.apply_symm_apply]

theorem affOne_res (A B : Domain k) (f : B ⟶ A) :
    sectionRes k A B f (affOne k A) = affOne k B := by
  apply (operator k B 0).injective
  apply Subtype.ext
  rw [operator_res, operator_affOne]
  have e : forgetBound k _ (operator k A 0 (affOne k A)) = 1 :=
    Subtype.ext (operator_affOne k A)
  change (transition k _ (equation k A) _ (equation k B) (res k A B f)
    (forgetBound k _ (operator k A 0 (affOne k A)))).val = 1
  rw [e,map_one]
  rfl

private theorem boundary_one {W Z : Scheme.{u}} (p q : W ⟶ line k)
    [IsOpenImmersion p] [IsOpenImmersion q] (j : line k ⟶ Z)
    (ι : W ⟶ Z) (h : p ≫ j = ι)
    (t : (pull p).obj (level k 0) ⟶ (pull q).obj (level k 0))
    (ht : ∀ (V : W.Opens) (x : PullSections k p V 0), chartOp k p V x = 1 →
      chartOp k q V (t.val.app (op V) x) = 1) (U : Z.Opens) :
    chartOp k q (ι ⁻¹ᵁ U) ((boundary j p ι h _ _ t).val.app (op U) (affOne k _)) = 1 := by
  subst ι
  apply ht _ (toPull k p (j ⁻¹ᵁ U) (affOne k _))
  rw [chartOp, toPull_read, affOne_res, operator_affOne]

local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity
local notation "p₀" => projection k Side.zero
local notation "p₁" => projection k Side.infinity
local notation "ι₀" => Equalizer.inclusion k

variable (z : ℤ) (U : (model k).Opens)

theorem agrees_one : agrees k z U (affOne k _) (affOne k _) := by
  unfold agrees zeroBoundary infinityBoundary
  apply chartOp_injective k p₀ (ι₀ ⁻¹ᵁ U) 0
  rw [boundary_one k p₀ p₀ j₀ ι₀ rfl (𝟙 _) (fun _ _ h => h),
    boundary_one k p₁ p₀ j₁ ι₀ _ (twistedIso k z 0).hom]
  intro V x hx
  rw [chartOp_twisted, hx, map_one, mul_one, ← map_mul, chartScalar_inv k _ _ _ _ (power_inv k z),
    map_one]

def twistedOne : TwistedSections k z U 0 := (match_unique k z U (agrees_one k z U)).choose

abbrev ChartPair := Op k (Functions k (j₀ ⁻¹ᵁ U)) × Op k (Functions k (j₁ ⁻¹ᵁ U))

def readPair (n : ℕ) : TwistedSections k z U n →+ ChartPair k U where
  toFun s := ((operator k _ n (atZero k z U s)).val, (operator k _ n (atInfinity k z U s)).val)
  map_zero' := by
    have hz : atZero k z U (0 : TwistedSections k z U n) = 0 :=
      map_zero ((zeroProjection k n (twistedIso k z n)).val.app (op U)).hom
    have hi : atInfinity k z U (0 : TwistedSections k z U n) = 0 :=
      map_zero ((infinityProjection k n (twistedIso k z n)).val.app (op U)).hom
    rw [hz,hi,map_zero,map_zero]; rfl
  map_add' s t := by
    have hz : atZero k z U (s+t) = atZero k z U s + atZero k z U t :=
      map_add ((zeroProjection k n (twistedIso k z n)).val.app (op U)).hom s t
    have hi : atInfinity k z U (s+t) = atInfinity k z U s + atInfinity k z U t :=
      map_add ((infinityProjection k n (twistedIso k z n)).val.app (op U)).hom s t
    rw [hz,hi,map_add,map_add]; rfl

theorem readPair_injective (n : ℕ) : Function.Injective (readPair k z U n) := by
  intro s t h
  apply twisted_ext
  · exact (operator k _ n).injective (Subtype.ext (congrArg Prod.fst h))
  · exact (operator k _ n).injective (Subtype.ext (congrArg Prod.snd h))

theorem readPair_raise {i j : ℕ} (h : i ≤ j) (s : TwistedSections k z U i) :
    readPair k z U j ((twistedInclusion k z h).val.app (op U) s) = readPair k z U i s := by
  simp only [readPair, AddMonoidHom.coe_mk, ZeroHom.coe_mk, atZero_raise, atInfinity_raise,
    operator_raise]

theorem readPair_one : readPair k z U 0 (twistedOne k z U) = 1 := by
  have h := (match_unique k z U (agrees_one k z U)).choose_spec.1
  simp only [readPair, AddMonoidHom.coe_mk, ZeroHom.coe_mk, twistedOne, h.1, h.2, operator_affOne]
  rfl

theorem readPair_compose {i j : ℕ} (s : TwistedSections k z U i) (t : TwistedSections k z U j) :
    readPair k z U (i+j) (twistedCompose k z U s t) = readPair k z U i s * readPair k z U j t := by
  simp only [readPair, AddMonoidHom.coe_mk, ZeroHom.coe_mk, twistedCompose_zero,
    twistedCompose_infinity, operator_compose]
  rfl

/-- The union of the bounded pieces in the chart rings, with ordinary composition. -/
def finitePairs : Subring (ChartPair k U) where
  carrier := {x | ∃ n s, readPair k z U n s = x}
  one_mem' := ⟨0, _, readPair_one k z U⟩
  zero_mem' := ⟨0, _, map_zero _⟩
  neg_mem' := by
    rintro _ ⟨n,s,rfl⟩
    exact ⟨n, _, map_neg _ s⟩
  add_mem' := by
    rintro _ _ ⟨n,s,rfl⟩ ⟨m,t,rfl⟩
    refine ⟨max n m, (twistedInclusion k z (le_max_left n m)).val.app (op U) s +
      (twistedInclusion k z (le_max_right n m)).val.app (op U) t, ?_⟩
    rw [map_add, readPair_raise, readPair_raise]
  mul_mem' := by
    rintro _ _ ⟨n,s,rfl⟩ ⟨m,t,rfl⟩
    exact ⟨n+m, _, readPair_compose k z U s t⟩

abbrev Operators := ↥(finitePairs k z U)

def embed (n : ℕ) : TwistedSections k z U n →+ Operators k z U where
  toFun s := ⟨readPair k z U n s, n, s, rfl⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' s t := Subtype.ext (map_add _ s t)

theorem embed_injective (n : ℕ) : Function.Injective (embed k z U n) :=
  fun _ _ h => readPair_injective k z U n (congrArg Subtype.val h)

theorem embed_raise {i j : ℕ} (h : i ≤ j) (s : TwistedSections k z U i) :
    embed k z U j ((twistedInclusion k z h).val.app (op U) s) = embed k z U i s :=
  Subtype.ext (readPair_raise k z U h s)

theorem embed_one : embed k z U 0 (twistedOne k z U) = 1 := Subtype.ext (readPair_one k z U)

theorem embed_compose {i j : ℕ} (s : TwistedSections k z U i) (t : TwistedSections k z U j) :
    embed k z U (i+j) (twistedCompose k z U s t) = embed k z U i s * embed k z U j t :=
  Subtype.ext (readPair_compose k z U s t)

theorem bounded (x : Operators k z U) : ∃ n s, embed k z U n s = x := by
  obtain ⟨n,s,h⟩ := x.property
  exact ⟨n,s,Subtype.ext h⟩

/-- The order filtration consists of additive subgroups. -/
def filtration (n : ℕ) := (embed k z U n).range

theorem filtration_mono : Monotone (filtration k z U) := by
  rintro i j h _ ⟨s,rfl⟩
  exact ⟨_, embed_raise k z U h s⟩

theorem filtration_mul {i j : ℕ} {x y : Operators k z U}
    (hx : x ∈ filtration k z U i) (hy : y ∈ filtration k z U j) :
    x * y ∈ filtration k z U (i+j) := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  exact ⟨_, embed_compose k z U s t⟩

theorem filtration_one : (1 : Operators k z U) ∈ filtration k z U 0 :=
  ⟨_, embed_one k z U⟩

theorem commonBound (x y : Operators k z U) :
    ∃ n s t, embed k z U n s = x ∧ embed k z U n t = y := by
  obtain ⟨i,s,rfl⟩ := bounded k z U x
  obtain ⟨j,t,rfl⟩ := bounded k z U y
  exact ⟨max i j, _, _, embed_raise k z U (le_max_left i j) s,
    embed_raise k z U (le_max_right i j) t⟩

/-- Compatible maps on all the filtration levels define a map from the union. -/
theorem fromLevels {T : Type u} (f : ∀ n, TwistedSections k z U n → T)
    (hf : ∀ i j (h : i ≤ j) s, f j ((twistedInclusion k z h).val.app (op U) s) = f i s) :
    ∃ F : Operators k z U → T, ∀ n s, F (embed k z U n s) = f n s := by
  choose b r hr using bounded k z U
  refine ⟨fun x => f (b x) (r x), ?_⟩
  intro n s
  let x := embed k z U n s
  change f (b x) (r x) = f n s
  rw [← hf _ _ (le_max_left (b x) n), ← hf n _ (le_max_right (b x) n)]
  apply congrArg
  apply embed_injective
  rw [embed_raise, embed_raise, hr]

end
end GLCOperatorSheaf
