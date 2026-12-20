import GLCLiftWindowSolve
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
universe u
namespace GLCFoundations.LiftWindow
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open CommaFinal (act)
open ApexNet (start start_zero start_face fill)
open Cylinder (Cell)
variable {P S : SSet.{u+1}} {J : Type u} [PartialOrder J] {t s : SimplexCategoryᵒᵖ} {n m : ℕ}

variable {d : shape J ⟶ S} {p : P ⟶ shape J} {x : Local d p}
namespace Draft
variable (a : Draft x)

/-- A new degeneracy starts in exactly the window of its generator. -/
theorem back (c : Cell a.dom n) (θ : t.unop ⟶ ⦋n⦌) (h : c.atMap θ ∉ a.dom.obj t) :
    first p (c.atMap θ) ≤ first p c.x := by
  obtain ⟨r,hr,_⟩ := Cylinder.Cell.section_at ((c.fresh θ).mp h) 0
  have q := step p r.op (c.atMap θ)
  rw [Cell.atMap,← FunctorToTypes.map_comp_apply,← op_comp,hr,op_id,
    FunctorToTypes.map_id_apply] at q
  exact q

theorem add (c : Cell a.dom n) :
    ∃ b : Draft x, a ≤ b ∧ c.x ∈ b.dom.obj _ := by
  obtain ⟨w,ew,hw⟩ := a.solve c
  let A := Cylinder.Part.enlarge c
  have cover (t) (z : A.obj t) (h : z.val ∉ a.dom.obj t) :
      ∃ θ : t.unop ⟶ ⦋n⦌, c.atMap θ = z.val := z.property.resolve_left h
  have back' (t) (z : A.obj t) (h : z.val ∉ a.dom.obj t) :
      first p z.val ≤ first p c.x := by
    obtain ⟨θ,e⟩ := cover t z h
    rw [← e] at h ⊢
    exact a.back c θ h
  let f (t) (z : A.obj t) i (l : i ≤ first p z.val) :=
    if h : z.val ∈ a.dom.obj t then a.val _ h i l
    else (U d i).map (cover t z h).choose.op ((cut d (l.trans (back' t z h))).app _ w)
  have old (t) (z : A.obj t) (h : z.val ∈ a.dom.obj t) i l :
      f t z i l = a.val _ h i l := dif_pos h
  have cell (t) (z : A.obj t) (θ) (e : c.atMap θ = z.val) i l (k : i ≤ first p c.x) :
      f t z i l = (U d i).map θ.op ((cut d k).app _ w) := by
    obtain ⟨z,hz⟩ := z
    change c.atMap θ = z at e
    subst z
    unfold f
    split
    next h =>
      exact (a.lower _ h k (step p θ.op c.x)).symm.trans
        ((congrArg ((cut d k).app _) (hw θ h)).trans
          (FunctorToTypes.naturality _ _ (cut d k) θ.op w))
    next h =>
      have q := (cover t ⟨_,hz⟩ h).choose_spec
      exact congrArg (fun g : t.unop ⟶ ⦋n⦌ => (U d i).map g.op ((cut d k).app _ w))
        (c.unique h q.symm).symm
  refine ⟨⟨A,fun {t} z h => f t ⟨z,h⟩,?_,?_,?_⟩,
    ⟨fun _ _ e => .inl e,fun t z e => old t ⟨z,.inl e⟩ e⟩,
    .inr ⟨𝟙 _,by rw [Cell.atMap,op_id,FunctorToTypes.map_id_apply]⟩⟩
  all_goals dsimp only
  · intro t z h i j e l
    by_cases hz : z ∈ a.dom.obj t
    · rw [old t ⟨z,h⟩ hz,old t ⟨z,h⟩ hz]
      exact a.lower _ _ _ _
    obtain ⟨θ,r⟩ := cover t ⟨z,h⟩ hz
    have k := l.trans (back' t ⟨z,h⟩ hz)
    rw [cell _ _ _ r j l k,cell _ _ _ r i _ (e.trans k),FunctorToTypes.naturality]
    rfl
  · intro t s φ z h i l
    let y : A.obj s := ⟨_,A.map φ h⟩
    by_cases hz : z ∈ a.dom.obj t
    · rw [old t ⟨z,h⟩ hz,old _ y (a.dom.map φ hz)]
      exact a.nat _ _ _ _ _
    obtain ⟨θ,e⟩ := cover t ⟨z,h⟩ hz
    have r : c.atMap (φ.unop ≫ θ) = y.val := (c.restrict θ φ).symm.trans (congrArg (P.map φ) e)
    have k := l.trans (back' t ⟨z,h⟩ hz)
    rw [cell _ _ _ e i l k,cell _ _ _ r i _ k,op_comp,FunctorToTypes.map_comp_apply]
    rfl
  intro z h i l
  by_cases hz : z ∈ a.dom.obj _
  · rw [old _ ⟨z,h⟩ hz]
    exact a.base _ _ _ _
  obtain ⟨θ,e⟩ := cover _ ⟨z,h⟩ hz
  have k := l.trans (back' _ ⟨z,h⟩ hz)
  have r : θ = SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 := by
    obtain ⟨j,hj⟩ := (c.fresh θ).mp (fun q => hz ((show c.atMap θ = z from e) ▸ q)) 0
    ext t : 3
    rw [Subsingleton.elim (α := Fin 1) t j]
    exact hj
  rw [cell _ _ _ e i l k,r,← FunctorToTypes.naturality]
  change (cut d k).app _ (start w) = _
  rw [ew]
  change (cut d (k.trans (first_start p c.x).ge)).app _ (x.atW (start c.x)) = _
  apply x.at_eq
  change c.atMap θ = z at e
  rw [← e,r]
  rfl


theorem upper (c : Set (Draft x)) (ht : IsChain (· ≤ ·) c) :
    ∃ b : Draft x, ∀ a ∈ c, a ≤ b := by
  let A : P.Subcomplex := {
    obj t z := ∃ a ∈ c, z ∈ a.dom.obj t
    map φ _ h := by obtain ⟨a,ha,h⟩ := h; exact ⟨a,ha,a.dom.map φ h⟩ }
  have eq (v w : Draft x) (hv : v ∈ c) (hw : w ∈ c)
      (t) z (e : z ∈ v.dom.obj t) (f : z ∈ w.dom.obj t) i l :
      v.val z e i l = w.val z f i l := by
    by_cases q : v = w
    · subst w; rfl
    rcases ht hv hw q with ⟨_,h⟩|⟨_,h⟩
    · exact (h t z e i l).symm
    exact h t z f i l
  let pick {t} z (h : z ∈ A.obj t) := h.choose.val z h.choose_spec.2
  have spec {t} z (h : z ∈ A.obj t) (v : Draft x) (hv : v ∈ c) (e : z ∈ v.dom.obj t) i l :
      pick z h i l = v.val z e i l := eq _ _ h.choose_spec.1 hv _ _ _ _ i l
  refine ⟨⟨A,@pick,fun z h => h.choose.lower z h.choose_spec.2,
    ?_,fun z h => h.choose.base z h.choose_spec.2⟩,?_⟩
  · intro t s φ z h i l
    exact (spec _ _ _ h.choose_spec.1 (h.choose.dom.map φ h.choose_spec.2) _ _).trans
      (h.choose.nat _ _ _ i l)
  intro v hv
  exact ⟨fun _ _ h => ⟨v,hv,h⟩,fun _ _ h => spec _ _ v hv h⟩

/-- Extend over the whole parameter shape, fixing all old mixed cells.
Taking p to be projection from a product allows additional parameters. -/
theorem extend (a : Draft x) :
    ∃ b : Draft x, a ≤ b ∧ ∀ t z, z ∈ b.dom.obj t := by
  obtain ⟨v,le,m⟩ := zorn_le_nonempty₀ (Set.univ : Set (Draft x))
    (fun c _ ht _ _ => by obtain ⟨v,hv⟩ := upper c ht; exact ⟨v,trivial,hv⟩) a trivial
  refine ⟨v,le,?_⟩
  by_contra! g
  have bad : ∃ n : ℕ, ∃ z : P _⦋n⦌, z ∉ v.dom.obj _ := by
    obtain ⟨t,z,e⟩ := g
    exact ⟨t.unop.len,z,e⟩
  obtain ⟨z,hz⟩ := Nat.find_spec bad
  let c : Cell v.dom (Nat.find bad) := ⟨z,hz,fun lt y => by
    by_contra d
    exact Nat.find_min bad lt ⟨y,d⟩⟩
  obtain ⟨w,vw,ew⟩ := v.add c
  exact hz ((m.2 (Set.mem_univ w) vw).choose _ ew)



theorem complete : ∃ g : P ⟶ S, ∀ t z (h : z ∈ a.dom.obj t),
    g.app t z = (a.val z h _ le_rfl).tip := by
  obtain ⟨b,le,h⟩ := a.extend
  let g : P ⟶ S := {
    app t z := (b.val z (h t z) _ le_rfl).tip
    naturality := by
      intro t s θ
      funext z
      exact (congrArg ConeData.tip (b.lower _ (h s _) (step p θ z) le_rfl)).trans
        (congrArg ConeData.tip (b.nat θ z _ _ le_rfl)) }
  exact ⟨g,fun t z e => congrArg ConeData.tip (le.choose_spec t z e _ le_rfl)⟩

end Draft

end GLCFoundations.LiftWindow
