import GLCJetOpenPull
import GLCJetPunctureCover
import GLCJetPunctureMaps

/-! The two principal charts of the punctured cone and their scheme intersection. -/
namespace GLCJet.LineSlTwo.Gr.Moment.Puncture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400

theorem restrict_pullback {W X Y Z Z' : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (i : Z ⟶ Z') [Mono i]
    (h : IsPullback p q (f ≫ i) (g ≫ i)) : IsPullback p q f g := by
  have w : p ≫ f = q ≫ g := by rw [← cancel_mono i,Category.assoc,Category.assoc,h.w]
  have hw (s : PullbackCone f g) : s.fst ≫ f ≫ i = s.snd ≫ g ≫ i := by
    rw [← Category.assoc,← Category.assoc,s.condition]
  refine ⟨⟨w⟩,⟨PullbackCone.IsLimit.mk w (fun s => h.lift _ _ (hw s))
    (fun s => h.lift_fst _ _ _) (fun s => h.lift_snd _ _ _) ?_⟩⟩
  intro s m hm hn
  exact h.hom_ext (hm.trans (h.lift_fst _ _ _).symm) (hn.trans (h.lift_snd _ _ _).symm)

variable (k : Type u) [Field k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "A" => Localization.Away (eC k * fC k)
local notation "B" => Localization.Away (x k * t k)
local notation "V" => Localization.Away (t k)
local notation "sp" D:max => Spec (CommRingCat.of D)

def awayVertex : (sp S).Opens := PrimeSpectrum.basicOpen (eC k) ⊔ PrimeSpectrum.basicOpen (fC k)

theorem awayVertex_set :
    (awayVertex k).carrier = (PrimeSpectrum.zeroLocus (vertex k : Set S))ᶜ :=
  (punctured k).symm

abbrev coneScheme : Scheme.{u} := (awayVertex k).toScheme

theorem basic_sub (b : Bool) :
    Set.range (basicIn (pivot k b)).base ⊆ Set.range (awayVertex k).ι.base := by
  rw [Scheme.Opens.range_ι,basic_range]
  intro a ha
  cases b
  · exact Or.inl ha
  · exact Or.inr ha

def coneLeg (b : Bool) :
    sp (Localization.Away (pivot k b)) ⟶ coneScheme k :=
  IsOpenImmersion.lift _ _ (basic_sub k b)

theorem leg_fac (b : Bool) :
    coneLeg k b ≫ (awayVertex k).ι = basicIn (pivot k b) :=
  IsOpenImmersion.lift_fac _ _ _

instance coneLeg_open (b : Bool) : IsOpenImmersion (coneLeg k b) := by
  unfold coneLeg
  infer_instance

theorem cone_covers (z : coneScheme k) : ∃ b, z ∈ Set.range (coneLeg k b).base := by
  have h : (awayVertex k).ι.base z ∈ Set.range (awayVertex k).ι.base := ⟨z,rfl⟩
  rw [Scheme.Opens.range_ι] at h
  have aux (b : Bool) (hb : (awayVertex k).ι.base z ∈ PrimeSpectrum.basicOpen (pivot k b)) :
      z ∈ Set.range (coneLeg k b).base := by
    have h' : (awayVertex k).ι.base z ∈ Set.range (basicIn (pivot k b)).base := by
      rw [basic_range]; exact hb
    rw [← leg_fac,Scheme.comp_base,TopCat.coe_comp,Set.range_comp] at h'
    exact (awayVertex k).ι.isOpenEmbedding.injective.mem_set_image.mp h'
  rcases h with hl | hr
  · exact ⟨false,aux false hl⟩
  · exact ⟨true,aux true hr⟩

abbrev coneEdge (b : Bool) := Spec.map (CommRingCat.ofHom (coneRes k b))

theorem cone_square : IsPullback (coneEdge k false) (coneEdge k true)
    (coneLeg k false) (coneLeg k true) := by
  apply restrict_pullback (awayVertex k).ι
  rw [leg_fac,leg_fac]
  exact basic_pullback (eC k) (fC k) (coneRes k false) (coneRes k true)
    (cone_on k false) (cone_on k true)

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture
