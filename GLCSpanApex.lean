import GLCSpanStrip

/-! # Extending the constant source triangle by cubical data -/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {F G Z P T : C} {f : F ⟶ G} {g : F ⟶ Z}

open EndpointPath

abbrev flat (n : ℕ) := shift (shift (collapse (n+1)))
abbrev flatten (c : Side f P 0) (n : ℕ) := (SimplicialNerve C).map (flat n).op c.val
variable {i j : V.{u} n}

theorem flat_long (p : (paths (src (n+1)) (node i)).obj t) :
    ((SimplicialThickening.functor (act (flat n))).map _ _).app t p =
      route (i := first 0) 0 (direct t) (bit p) := by
  apply flags_ext
  intro r
  ext y
  rw [route_mem,bit_iff]
  change (y ∈ act (flat n) '' (p.obj r).I) ↔ _
  constructor
  · rintro ⟨x,h,rfl⟩
    rcases split4 x with rfl|rfl|⟨j,rfl⟩|rfl
    · exact .inl rfl
    · exact .inr (.inl ⟨h,rfl⟩)
    · exact .inr (.inr ⟨first 0,Set.mem_univ _,rfl⟩)
    exact .inr (.inr ⟨first 0,Set.mem_univ _,rfl⟩)
  rintro (rfl|⟨h,rfl⟩|⟨⟨j⟩,_,rfl⟩)
  · exact ⟨_,(p.obj r).left,rfl⟩
  · exact ⟨_,h,rfl⟩
  fin_cases j
  exact ⟨_,(p.obj r).right,rfl⟩

theorem flat_short (p : (paths (mid (n+1)) (node i)).obj t) :
    ((SimplicialThickening.functor (act (flat n))).map _ _).app t p =
      route (i := first 0) 1 (direct t) (clock t 0) := by
  apply flags_ext
  intro r
  ext y
  rw [route_mem]
  change (y ∈ act (flat n) '' (p.obj r).I) ↔ _
  constructor
  · rintro ⟨x,h,rfl⟩
    rcases split4 x with rfl|rfl|⟨j,rfl⟩|rfl
    · exact (not_le_of_gt (src_mid _) ((p.obj r).left_le _ h)).elim
    · exact .inl rfl
    · exact .inr (.inr ⟨first 0,Set.mem_univ _,rfl⟩)
    exact .inr (.inr ⟨first 0,Set.mem_univ _,rfl⟩)
  rintro (rfl|⟨_,rfl⟩|⟨⟨j⟩,_,rfl⟩)
  · exact ⟨_,(p.obj r).left,rfl⟩
  · exact ⟨_,(p.obj r).left,rfl⟩
  fin_cases j
  exact ⟨_,(p.obj r).right,rfl⟩

theorem flat_same (p : (paths (node i) (node j)).obj t) :
    ((SimplicialThickening.functor (act (flat n))).map _ _).app t p =
      unit (pt (tag (first 0))) t := by
  apply flags_ext
  intro r
  ext y
  change (y ∈ act (flat n) '' (p.obj r).I) ↔ y = tag (first 0)
  constructor
  · rintro ⟨x,h,rfl⟩
    exact le_antisymm ((act (flat n)).monotone ((p.obj r).le_right _ h))
      ((act (flat n)).monotone ((p.obj r).left_le _ h))
  rintro rfl
  exact ⟨_,(p.obj r).left,rfl⟩

structure Panel (c : Side f P 0) (A : Box.{u} n ⟶ sHom P T) where
  armMap : Box.{u} n ⟶ sHom G T
  movie : Box.{u} n ⊗ I ⟶ sHom F T
  finish : ∀ {t} (a : (Box.{u} n).obj t), movie.app t (a,clock t 1) =
    (sHomComp F G T).app t ((eHomEquiv SSet f).app t PUnit.unit,armMap.app t a)
  short : ∀ {t} (a : (Box.{u} n).obj t) {i}, Through a i →
    armMap.app t a = (sHomComp G P T).app t ((arm c (first 0)).app t (direct t),A.app t a)
  long : ∀ {t} (a : (Box.{u} n).obj t) {i}, Through a i → ∀ b : I.{u}.obj t,
    movie.app t (a,b) = (sHomComp F P T).app t ((track c (first 0)).app t (direct t,b),A.app t a)

namespace Panel
variable {c : Side f P 0} {A : Box.{u} n ⟶ sHom P T} (w : Panel c A)

private def cases3' (M : V.{u} (n+2) → Sort*) (p : M (src n)) (q : M (mid n))
    (r : ∀ i : V.{u} n, M (liftPt i)) (x : V.{u} (n+2)) : M x :=
  Fin.cases (motive := fun z => M (ULift.up z)) p
    (Fin.cases (motive := fun z => M (ULift.up z.succ)) q (fun z => r (ULift.up z))) x.down

private theorem cases3_lift (M : V.{u} (n+2) → Sort*) (p : M (src n)) (q : M (mid n))
    (r : ∀ i : V.{u} n, M (liftPt i)) (x : V.{u} n) :
    cases3' M p q r (liftPt x) = r x := by
  change cases3' M p q r (ULift.up x.down.succ.succ) = _
  unfold cases3'
  rw [Fin.cases_succ,Fin.cases_succ]

abbrev srcE (c : Side f P 0) (n : ℕ) : (flatten c n).obj (pt (src (n+1))) = F := at_src c
abbrev midE (c : Side f P 0) (n : ℕ) : (flatten c n).obj (pt (mid (n+1))) = G := at_mid c
abbrev nodeE (c : Side f P 0) (i : V.{u} n) : (flatten c n).obj (pt (node i)) = P :=
  at_tag c (first 0)

def entries (x : V.{u} (n+2)) : leg x ⟶ sHom ((flatten c n).obj (pt (old x))) T :=
  cases3' (fun x => leg x ⟶ sHom ((flatten c n).obj (pt (old x))) T)
    { app := fun t p => move (srcE c n).symm rfl (w.movie.app t (strip p,bit p))
      naturality := by
        intro t s θ
        funext p
        exact (congrArg (move (srcE c n).symm rfl)
          (congrFun (w.movie.naturality θ) (strip p,bit p))).trans (move_map _ _ _ _) }
    { app := fun t p => move (midE c n).symm rfl (w.armMap.app t (strip p))
      naturality := by
        intro t s θ
        funext p
        exact (congrArg (move (midE c n).symm rfl)
          (congrFun (w.armMap.naturality θ) (strip p))).trans (move_map _ _ _ _) }
    (fun i => {
      app := fun t p => move (nodeE c i).symm rfl (A.app t (strip p))
      naturality := by
        intro t s θ
        funext p
        exact (congrArg (move (nodeE c i).symm rfl)
          (congrFun (A.naturality θ) (strip p))).trans (move_map _ _ _ _) }) x

theorem at_node (p : (leg (liftPt i)).obj t) :
    (w.entries (liftPt i)).app t p = move (nodeE c i).symm rfl (A.app t (strip p)) := by
  rw [entries,cases3_lift]

theorem at_first (p : (leg (src.{u} n)).obj t) :
    (w.entries (src n)).app t p = move (srcE c n).symm rfl (w.movie.app t (strip p,bit p)) := rfl

theorem at_second (p : (leg (mid.{u} n)).obj t) :
    (w.entries (mid n)).app t p = move (midE c n).symm rfl (w.armMap.app t (strip p)) := rfl

private theorem moved {X Y U V : C} (e : X = U) (h : Y = V)
    (a : (sHom X Y).obj t) (b : (sHom V T).obj t) (z : (sHom U T).obj t)
    (k : z = (sHomComp U V T).app t (move e h a,b)) :
    move e.symm rfl z = (sHomComp X Y T).app t (a,move h.symm rfl b) := by
  subst U V
  exact k

def apex (ha : Coherent A) : Apex (flatten c n) T where
  val := w.entries
  comp := by
    intro x y t p q h
    obtain rfl|rfl|⟨j,rfl⟩ := split3 y
    · exact (not_lt_of_ge (Fin.zero_le x.down) h).elim
    · obtain rfl|rfl|⟨i,rfl⟩ := split3 x
      · rw [at_first,at_second]
        apply moved (srcE c n) (midE c n)
        erw [(strip_stem p q).1,(strip_stem p q).2, w.finish,stem_unique (n := n+1) p]
        exact congrArg (fun b => (sHomComp F G T).app t (b,w.armMap.app t (strip q)))
          ((on_base (t := t) c).symm.trans (congrArg (fun a => move (at_src c) (at_mid c)
            ((c.val.map _ _).app t a)) (stem_unique (n := 0)
              (((SimplicialThickening.functor (act (flat n))).map _ _).app t (stem (n+1) t))).symm))
      · exact (lt_irrefl _ h).elim
      exact (not_lt_of_ge (Fin.succ_le_succ_iff.mpr (Fin.zero_le _)) h).elim
    obtain ⟨e,u,v⟩ := strip_join p q
    have eq := ha _ _ _ e u v
    rw [at_node]
    obtain rfl|rfl|⟨i,rfl⟩ := split3 x
    · rw [at_first]
      apply moved (srcE c n) (nodeE c j)
      erw [bit_join,w.long _ e,eq]
      exact congrArg (fun a => (sHomComp F P T).app t (move (srcE c n) (nodeE c j)
        ((c.val.map _ _).app t a),A.app t (strip q))) (flat_long p).symm
    · rw [at_second]
      apply moved (midE c n) (nodeE c j)
      erw [w.short _ e,eq]
      exact congrArg (fun a => (sHomComp G P T).app t (move (midE c n) (nodeE c j)
        ((c.val.map _ _).app t a),A.app t (strip q))) (flat_short p).symm
    rw [at_node]
    apply moved (nodeE c i) (nodeE c j)
    erw [eq]
    have he : move (nodeE c i) (nodeE c j) (((flatten c n).map _ _).app t p) = unit P t := by
      refine (congrArg (fun a => move (nodeE c i) (nodeE c j)
        ((c.val.map _ _).app t a)) (flat_same p)).trans ?_
      have e' := congrFun (NatTrans.congr_app (c.val.map_id (pt (tag (first 0)))) t) PUnit.unit
      exact (congrArg (move (nodeE c i) (nodeE c j)) e').trans (move_unit _)
    erw [he]
    exact (congrFun (NatTrans.congr_app (e_id_comp SSet P T) t) _).symm

end Panel
end GLCFoundations.CoherentNerve.Span.Under
