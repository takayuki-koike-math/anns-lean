module

public import Oka.AnalyticSpaceSteinAllFibres
public import Oka.SteinFactorReduction
public import Oka.SteinFactorUniqueness

/-! A compact complex space has precisely the scalars as global functions iff its underlying space is connected and no nonzero global function vanishes on its reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan


namespace SteinProjection
variable {W X Y Z : AnalyticSpace} (g : X ⟶ pt) (h : IsProperMap g.base)

theorem fibre_total (z : pt) : Fiber g.base z = univ :=
  Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _

include h
theorem point_connected : SteinProjection g ↔
    ConnectedSpace X ∧ Function.Injective (X.T.map ⊤) := by
  rw [point_iff g h]
  constructor
  · intro a
    have c := ((point_iff g h).mpr a).connected star
    rw [fibre_total] at c
    refine ⟨connectedSpace_iff_univ.mpr c,?_⟩
    intro r s e
    obtain ⟨r,rfl⟩ := a.2 r
    obtain ⟨s,rfl⟩ := a.2 s
    rw [reduce_constant,reduce_constant] at e
    obtain ⟨x,_⟩ := c.nonempty
    exact congrArg X.scalars ((X.atlas.ev_scalars r ⟨x,trivial⟩).symm.trans
      ((congrArg (X.A.ev ⟨x,trivial⟩) e).trans (X.atlas.ev_scalars s ⟨x,trivial⟩)))
  rintro ⟨c,d⟩
  let x := Classical.arbitrary X
  refine ⟨fun a b e => (X.residue_scalar x a).symm.trans
    ((congrArg (fun t => X.residue x (StalkRing.global X.R x t)) e).trans
      (X.residue_scalar x b)),fun s => ?_⟩
  let t := X.T.map ⊤ s
  refine ⟨X.A.val t x, d ?_⟩
  rw [reduce_constant]
  apply X.A.ext
  intro y
  have e : SteinFactor.point g.base x = SteinFactor.point g.base y.val :=
    SteinFactor.component_of_same (j := g.base) (k := 𝟙 _) (Category.comp_id _)
      (fun z => by rw [fibre_total]; exact isConnected_univ) (Subsingleton.elim _ _)
  exact (X.atlas.ev_scalars _ y).trans
    (SteinFactor.constant_on_components X.atlas pt.atlas g.hol h x y.val e t)
end SteinProjection
end Oka.Grauert.AnalyticSpace
