import GLCEnvelopePoset
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ApexCut
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly
open FiniteSubcomplex
open FiniteSubcomplex.Poset (shape)
variable {J : Type u} {X Y : SSet.{u+1}} (s : Finset J)
/-- The full upper interval, parametrized without duplicating the letters of s. -/
abbrev Outside := {i : J // i ∉ s}

def add : Finset (Outside s) →o Finset J where
  toFun t := s ∪ t.map (Function.Embedding.subtype _)
  monotone' := fun _ _ h => Finset.union_subset_union (Finset.Subset.refl _) (Finset.map_subset_map.mpr h)

def remove : Finset J →o Finset (Outside s) :=
  ⟨Finset.subtype (· ∉ s), Finset.subtype_mono⟩

theorem close (a : Finset J) : add s (remove s a) = s ∪ a := by
  change s ∪ (a.subtype (· ∉ s)).map (Function.Embedding.subtype _) = _
  ext i
  rw [Finset.subtype_map,Finset.mem_union,Finset.mem_filter,Finset.mem_union]
  tauto

theorem back (a : Finset (Outside s)) : remove s (add s a) = a := by
  ext i
  change i ∈ (s ∪ a.map (Function.Embedding.subtype _)).subtype (· ∉ s) ↔ _
  rw [Finset.mem_subtype,Finset.mem_union,or_iff_right i.property]
  exact Finset.mem_map' (Function.Embedding.subtype _) (a:=i)

theorem contains (a : Finset (Outside s)) : s ≤ add s a :=
  Finset.subset_union_left

theorem image (a : Finset J) : (∃ t, add s t = a) ↔ s ≤ a :=
  ⟨fun ⟨_,e⟩ => e ▸ contains s _,fun h => ⟨remove s a,(close s a).trans (Finset.union_eq_right.mpr h)⟩⟩

theorem reflects (a b : Finset (Outside s)) : add s a ≤ add s b ↔ a ≤ b := by
  refine ⟨fun h => ?_,fun h => (add s).monotone h⟩
  simpa only [back] using (remove s).monotone h

abbrev inclusion := Envelope.index (add s)

def closure : Envelope.Closure (inclusion s) :=
  Envelope.reflective (add s) (remove s) (fun a => by rw [close];exact Finset.subset_union_right) (back s)

variable (d : shape (Finset J) ⟶ X)
abbrev tail := inclusion s ≫ d
abbrev drop : under d ⟶ under (tail s d) := Cocones.restrict (inclusion s) rfl

variable [SSet.Quasicategory X]

theorem covers : Covers (drop s d) := Envelope.covers (closure s) rfl

theorem relative {P Q : SSet.{u+1}} (i : P ⟶ Q) [Mono i] :
    HasLiftingProperty i (drop s d) :=
  FieldStages.Weights.Telescope.Ordinal.right_lifting (covers s d) i

theorem outgoing (x y : ConeData d 0) :
    Covers (Maps.act (drop s d) x y) := (covers s d).right x y

theorem final_iff (x : ConeData d 0) :
    IsColimitVertex d x ↔ IsColimitVertex (tail s d) ((drop s d).app _ x) :=
  Envelope.initial_iff (closure s) rfl x

theorem realize (z : ConeData (tail s d) 0) (h : IsColimitVertex _ z) :
    ∃ x : ConeData d 0, (drop s d).app _ x = z ∧ x.tip = z.tip ∧ IsColimitVertex d x := by
  obtain ⟨x,rfl⟩ := (covers s d).point z
  exact ⟨x,rfl,rfl,(final_iff s d x).mpr h⟩

omit [SSet.Quasicategory X] in
theorem mapped_iff [SSet.Quasicategory Y] (p : X ⟶ Y) (x : ConeData d 0) :
    IsColimitVertex _ (Spaces.applyCone p x) ↔
    IsColimitVertex _ (Spaces.applyCone p ((drop s d).app _ x)) :=
  final_iff s (d ≫ p) _

theorem transfer [SSet.Quasicategory Y] (p : X ⟶ Y)
    (h : ∀ z : ConeData (tail s d) 0, IsColimitVertex _ z →
      IsColimitVertex _ (Spaces.applyCone p z))
    (x : ConeData d 0) (e : IsColimitVertex _ x) :
    IsColimitVertex _ (Spaces.applyCone p x) :=
  (mapped_iff s d p x).mpr (h _ ((final_iff s d x).mp e))

end GLCFoundations.ApexCut
