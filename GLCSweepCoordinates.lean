import GLCSweepLast
/-! # At the final time, each homogeneous coordinate is the diagonal family -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q l r : ℕ}
variable (c : (fiber T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}
open Right.Prism
variable {x y : V.{u} m}
variable (a : (cross i j) _⦋m⦌) (τ : Prism.Time n) (b : (Right.leg x) _⦋l⦌)

variable (w : atStage X d i)
abbrev weightFlag : (BK.flag X w.val) _⦋m⦌ :=
  ((BK.weight _).map (BK.toAtom X (op (atStage X d i)) w)).app (op ⦋m⦌) (descent X d a)

theorem chain_flag : chain X w.val (weightFlag X d a w) = res X d (lastBase a) := by
  apply ComposableArrows.ext _ (fun _ _ => Subsingleton.elim _ _)
  intro r
  change atStage X d (cuts (a.obj r.rev.rev)).1 = atStage X d (cuts (a.obj r)).1
  rw [Fin.rev_rev]

abbrev tipCell := (fiber T X).map (firstTip a).op c

theorem center_value :
    (BK.part T X (op (atStage X d i)) w).app (op ⦋l⦌)
      (read T X c d (sweep a (SimplexCategory.const _ _ 1) b)) =
    ((diagonalFamily T X (tipCell T X c a) w.val (weightFlag X d a w)).maps x).app (op ⦋l⦌) b := by
  let f := lastBase a
  let g := firstTip a
  let e := weightFlag X d a w
  have h : mixedCell T X (tipCell T X c a) w.val e =
      (ambient k).map (both f g).op (cell T X c d) := by
    change cell T X ((fiber T X).map g.op c) (chain X w.val (weightFlag X d a w)) = _
    rw [chain_flag]
    exact cell_map T X c d f g
  have u : node X w.val e x = atStage X d (act f x) := by
    unfold node e
    rw [chain_flag]; rfl
  let kx := arrow X d (frontPath a x (op ⦋l⦌))
  have hmem : w.val ∈ atStage X d (act f x) := leOfHom kx w.property
  have t := transfer T X w.val (both f g) h (moveL f g x) (moveR f g (Span.flip x))
    u (elt X w.val e x).property hmem (atLeft T X _ _ _ x) (atRight T X _ _ _ x)
    (src T X c d _) (dst T X c d _) (mirror b)
  rw [last_sweep,read_base T X c d _ _ kx,read_tail]
  exact (congrFun (NatTrans.congr_app (BK.part_map T X kx.op w) (op ⦋l⦌))
    (read T X c d (center a b))).trans t.symm

theorem part_value :
    (BK.part T X (op (atStage X d i)) w).app (op ⦋m⦌)
      (value T X c d (SimplexCategory.const _ _ 1) a) =
    raw T X (tipCell T X c a) w.val (weightFlag X d a w) := by
  let f := MappingFiber.restrict k T (leg (Outgoing.cell X) (atStage X d i) w)
  symm
  refine push_integration (A := M T X (atStage X d i)) (B := piece T X w.val) f
    (sampled T X c d a (SimplexCategory.const _ _ 1))
    (diagonalFamily T X (tipCell T X c a) w.val (weightFlag X d a w)) ?_
  intro x s b
  exact (center_value T X c d a (l := s.unop.len) b w).symm

theorem part_end :
    (BK.part T X (op (atStage X d i)) w).app (op ⦋m⦌)
      (readEnd T X (toEnd T X c) d a) =
    raw T X (tipCell T X c a) w.val (weightFlag X d a w) := by
  rw [read_part,get_toEnd]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (NatTrans.congr_app (signed_inverse (piece T X w.val)) (op ⦋m⦌)))
    (raw T X (tipCell T X c a) w.val (weightFlag X d a w))

end GLCFoundations.FieldStages.Weights.Sweep
