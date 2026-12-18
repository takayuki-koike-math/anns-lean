module

public import Oka.AnalyticSpaceBaseSquare
public import Oka.EvaluatedConnected

/-! Topological fibres of an analytic pullback are homeomorphic, and finiteness is stable under every base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)

def fibreHomeomorph (z : Z) :
    Fiber g.base z ≃ₜ Fiber f.base (k.base z) := by
  let i := BaseSquare.onFibre (commutes sq.w) z
  let b := Equiv.ofBijective i (bijective sq z)
  refine ⟨b,i.hom.continuous,?_⟩
  have d : (fun t : Fiber g.base z => (j.base t,g.base t)) ∘ b.symm =
      fun t => (t.val,z) := by
    funext t
    exact Prod.ext (congrArg Subtype.val (b.apply_symm_apply t)) (b.symm t).property
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  apply (embedding sq).continuous_iff.mpr
  change Continuous ((fun t : Fiber g.base z => (j.base t,g.base t)) ∘ b.symm)
  rw [d]
  exact continuous_subtypeVal.prodMk continuous_const

include sq

theorem connected_fibre (z : Z) (h : IsConnected (Fiber f.base (k.base z))) :
    IsConnected (Fiber g.base z) := by
  let _ := isConnected_iff_connectedSpace.mp h
  let b := (fibreHomeomorph sq z).symm
  have e : range (Subtype.val ∘ b) = Fiber g.base z := by
    rw [Set.range_comp,b.surjective.range_eq,Set.image_univ,Subtype.range_val]
  exact e ▸ isConnected_range (continuous_subtypeVal.comp b.continuous)

theorem finite_fibre (z : Z) (h : (Fiber f.base (k.base z)).Finite) :
    (Fiber g.base z).Finite := by
  let _ := h.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective _ (bijective sq z).injective)

theorem finite_over (h : IsProperMap f.base) (e : FiniteOver f.base) : FiniteOver g.base where
  finite z := finite_fibre sq z (e.finite _)
  closed _ _ := Evaluated.shrink (proper sq h).isClosedMap
end BaseChange
end Oka.Grauert.AnalyticSpace
