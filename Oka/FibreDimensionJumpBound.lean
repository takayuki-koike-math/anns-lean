module

public import Oka.FibreDimensionJumpRestriction
public import Oka.AnalyticSpaceBaseCanonical

/-! A proper map from a space of dimension at most n + q has q-th fibre jump locus of dimension at most n. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

theorem jump_bound (h : IsProperMap f.base) (b : Bounded X.A univ (n+q)) :
    Bounded Y.A (jump f q) n := by
  intro y hy
  obtain ⟨U,_,p,H⟩ := Y.atlas y ⊤ trivial
  let i := OpenPart.inclusion (X := Y) U
  let sq := FibreProduct.canonical f i
  let g := pullback.snd f i
  have o := OpenPart.immersion (X := Y) U
  have m := o.stable sq
  have l : IsProperMap g.base := BaseChange.pullback_proper f i h
  have u : IsProperMap (fun x : (univ : Set (pullback f i : AnalyticSpace).carrier) => g.base x.val) :=
    l.comp isClosed_univ.isClosedEmbedding_subtypeVal.isProperMap
  have v := stein_jump_bound (f := g) H (analytic_univ _) u (open_bound_of m b)
  rw [jump_univ,open_jump sq o] at v
  let z : OpenPart.space U := (⟨y,p⟩ : U)
  exact (open_preimage i o (jump_analytic h q) z).symm.le.trans (v z hy)

theorem jumpOn_bound (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (b : Bounded X.A E (n+q)) :
    Bounded Y.A (jumpOn f E q) n := by
  rw [← equations_locus a] at b h ⊢
  rw [jumpOn_locus]
  apply jump_bound h
  have v := bounded_closed (equations a) (analytic_univ X.A) (n+q)
  rw [inter_univ] at v
  exact v.mpr b

theorem image_bound (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (b : Bounded X.A E n) :
    Bounded Y.A (f.base '' E) n := by
  rw [← jumpOn_zero]
  exact jumpOn_bound a h b

theorem higher_bound {M : SheafOfModules.{0} X.R} (h : ProperSupport f.base M)
    (m : Coherent X.R M) (b : Bounded X.A (moduleSupport M) (n+q)) :
    Bounded Y.A (moduleSupport ((image f q).obj M)) n :=
  (jumpOn_bound (support_analytic_thickening X.T X.atlas m) h b).subset
    (support_bound h m q)
end Oka.Grauert.AnalyticSpace.FibreDimension
