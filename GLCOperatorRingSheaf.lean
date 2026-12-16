import GLCOperatorUnion

/-!
# Locally finite-order twisted operators on the two-chart projective line

The two principal chart preimages give quasi-compactness of every open.
We use it to prove the sheaf condition for the explicit filtered union.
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

variable (z : ℤ) (U V : (model k).Opens)

/-- Underlying sheaf of abelian groups at each finite level. -/
def piece (n : ℕ) : TopCat.Sheaf AddCommGrp.{u} (model k).carrier :=
  ⟨(twistedLevel k z n).val.presheaf, (twistedLevel k z n).isSheaf⟩

theorem twistedOne_res (f : V ⟶ U) :
    (twistedLevel k z 0).val.map f.op (twistedOne k z U) = twistedOne k z V := by
  have hu := (match_unique k z U (agrees_one k z U)).choose_spec.1
  have hv := (match_unique k z V (agrees_one k z V)).choose_spec.1
  unfold twistedOne
  apply twisted_ext k z V (n := 0)
  · rw [atZero_res,hu.1,hv.1,affOne_res]
  · rw [atInfinity_res,hu.2,hv.2,affOne_res]

variable (f : V ⟶ U)

private theorem exists_res :
    ∃ F : Operators k z U → Operators k z V, ∀ n s,
      F (embed k z U n s) = embed k z V n ((twistedLevel k z n).val.map f.op s) := by
  apply fromLevels k z U (fun n s => embed k z V n ((twistedLevel k z n).val.map f.op s))
  intro i j h s
  rw [← PresheafOfModules.naturality_apply (twistedInclusion k z h).val f.op s, embed_raise]

/-- Restriction of twisted operators preserves composition and the identity. -/
def restrictOp : Operators k z U →+* Operators k z V where
  toFun := (exists_res k z U V f).choose
  map_zero' := by
    rw [← map_zero (embed k z U 0), (exists_res k z U V f).choose_spec,
      map_zero, map_zero]
  map_one' := by
    rw [← embed_one k z U, (exists_res k z U V f).choose_spec, twistedOne_res, embed_one]
  map_add' x y := by
    obtain ⟨n,s,t,rfl,rfl⟩ := commonBound k z U x y
    rw [← map_add, (exists_res k z U V f).choose_spec, (exists_res k z U V f).choose_spec,
      (exists_res k z U V f).choose_spec, map_add, map_add]
  map_mul' x y := by
    obtain ⟨i,s,rfl⟩ := bounded k z U x
    obtain ⟨j,t,rfl⟩ := bounded k z U y
    rw [← embed_compose, (exists_res k z U V f).choose_spec, (exists_res k z U V f).choose_spec,
      (exists_res k z U V f).choose_spec, twistedCompose_res, embed_compose]

theorem restrictOp_embed (n : ℕ) (s : TwistedSections k z U n) :
    restrictOp k z U V f (embed k z U n s) =
      embed k z V n ((twistedLevel k z n).val.map f.op s) :=
  (exists_res k z U V f).choose_spec n s

def ringPresheaf : TopCat.Presheaf RingCat.{u} (model k).carrier where
  obj U := RingCat.of (Operators k z U.unop)
  map f := RingCat.ofHom (restrictOp k z _ _ f.unop)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨n,s,rfl⟩ := bounded k z U.unop x
    change restrictOp k z _ _ _ _ = embed k z U.unop n s
    rw [restrictOp_embed]
    apply congrArg
    change (piece k z n).val.map (𝟙 U) s = s
    rw [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  map_comp {U V W} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨n,s,rfl⟩ := bounded k z U.unop x
    change restrictOp k z _ _ _ _ = restrictOp k z _ _ g.unop (restrictOp k z _ _ f.unop _)
    rw [restrictOp_embed, restrictOp_embed, restrictOp_embed]
    apply congrArg
    change (piece k z n).val.map (f ≫ g) s = (piece k z n).val.map g ((piece k z n).val.map f s)
    rw [Functor.map_comp, ConcreteCategory.comp_apply]

omit [CharZero k] in
theorem compact_projective_open : IsCompact U.1 := by
  let j := chartMap k
  have hc (i : Side.{u}) : IsCompact ((j i).base '' (j i ⁻¹ᵁ U).1) := by
    apply IsCompact.image _ (j i).base.hom.continuous
    obtain ⟨g,h⟩ := exists_basic k (j i ⁻¹ᵁ U)
    exact h ▸ PrimeSpectrum.isCompact_basicOpen g
  have he : U.1 = ((j Side.zero).base '' (j Side.zero ⁻¹ᵁ U).1) ∪
      ((j Side.infinity).base '' (j Side.infinity ⁻¹ᵁ U).1) := by
    refine Set.Subset.antisymm ?_ (Set.union_subset (Set.image_preimage_subset _ _)
      (Set.image_preimage_subset _ _))
    intro x hx
    obtain ⟨i,y,rfl⟩ := chartMap_cover k x
    cases i
    · exact Or.inl ⟨y,hx,rfl⟩
    · exact Or.inr ⟨y,hx,rfl⟩
  exact he.symm ▸ (hc Side.zero).union (hc Side.infinity)

open TopologicalSpace
section
variable {X : TopCat.{u}} (F : TopCat.Presheaf RingCat.{u} X)
  (G : ℕ → TopCat.Sheaf AddCommGrp.{u} X)
  (e : ∀ (U : Opens X) n, (G n).val.obj (op U) → F.obj (op U))
  (he : ∀ U n, Function.Injective (e U n))
  (hn : ∀ (U V : Opens X) (f : V ⟶ U) n x,
    F.map f.op (e U n x) = e V n ((G n).val.map f.op x))
  (hb : ∀ U (x : F.obj (op U)), ∃ n, ∀ m ≥ n, ∃ s, e U m s = x)

include he hn hb in
private theorem unionSeparated {ι : Type u} (A : ι → Opens X) (U : Opens X) (i : ∀ a, A a ⟶ U)
    (hc : U ≤ iSup A) (s t : F.obj (op U))
    (h : ∀ a, F.map (i a).op s = F.map (i a).op t) : s = t := by
  obtain ⟨n,h₁⟩ := hb U s
  obtain ⟨m,h₂⟩ := hb U t
  obtain ⟨x,rfl⟩ := h₁ _ (le_max_left n m)
  obtain ⟨y,rfl⟩ := h₂ _ (le_max_right n m)
  apply congrArg
  apply (G (max n m)).eq_of_locally_eq' A U i hc
  intro a
  apply he
  rw [← hn, ← hn, h]

include he hn hb in
/-- On a space with quasi-compact opens, local finite order has a uniform
bound. A finite subcover suffices to glue, and separatedness recovers the
remaining equations on the original cover. -/
private theorem unionSheaf (qc : ∀ U : Opens X, IsCompact U.1) : F.IsSheaf := by
  classical
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F).mpr
  intro ι A s hs
  obtain ⟨t,ht⟩ := (qc (iSup A)).elim_finite_subcover (fun i => (A i).1)
    (fun i => (A i).2) (fun _ hx => Set.mem_iUnion.mpr (Opens.mem_iSup.mp hx))
  let B : t → Opens X := fun i => A i
  have hc : iSup A ≤ iSup B := by
    intro x hx
    obtain ⟨i,h⟩ := Set.mem_iUnion.mp (ht hx)
    obtain ⟨hi,hx'⟩ := Set.mem_iUnion.mp h
    exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩, hx'⟩
  choose b h using fun i => hb (A i) (s i)
  let n := t.sup b
  choose r hr using fun i : t => h i n (Finset.le_sup i.property)
  have hr' (i : t) : e (B i) n (r i) = s i := hr i
  have hm : TopCat.Presheaf.IsCompatible (G n).val B r := by
    intro i j
    apply he
    rw [← hn, ← hn, hr', hr']
    exact hs i j
  obtain ⟨x,hx,_⟩ := (G n).existsUnique_gluing' B (iSup A) (fun i => Opens.leSupr A i) hc r hm
  let y := e (iSup A) n x
  have hy (i : t) : F.map (Opens.leSupr A i).op y = s i := by
    unfold y
    rw [hn, hx i, hr]
  have H : F.IsGluing A s y := by
    intro i
    let C := fun j : t => A i ⊓ B j
    have hc' : A i ≤ iSup C := by
      intro p hp
      obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (hc (le_iSup A i hp))
      exact Opens.mem_iSup.mpr ⟨j,hp,hj⟩
    apply unionSeparated F G e he hn hb C _ (fun j => Opens.infLELeft (A i) (B j)) hc'
    intro j
    refine Eq.trans ?_ (hs i j).symm
    rw [← hy j, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← F.map_comp, ← F.map_comp]
    rfl
  refine ⟨y,H,fun z hz => unionSeparated F G e he hn hb A _ (Opens.leSupr A) le_rfl _ _ ?_⟩
  intro i
  exact (hz i).trans (H i).symm

end

theorem ringPresheaf_isSheaf : (ringPresheaf k z).IsSheaf := by
  refine unionSheaf (ringPresheaf k z) (piece k z) (fun U n => embed k z U n)
    (embed_injective k z) (restrictOp_embed k z) ?_ (compact_projective_open k)
  intro A x
  obtain ⟨n,s,rfl⟩ := bounded k z A x
  exact ⟨n,fun m h => ⟨_,embed_raise k z A h s⟩⟩

/-- The sheaf of rings of locally finite-order operators in twist z. -/
def ringSheaf : TopCat.Sheaf RingCat.{u} (model k).carrier :=
  ⟨ringPresheaf k z,ringPresheaf_isSheaf k z⟩

end
end GLCOperatorSheaf
