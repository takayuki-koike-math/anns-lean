module

public import ANNS.ChapterIII.BettiHodgeDiamond

/-! # ANNS III.2.127. Hodge star gives an injection into the complementary bidegree -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open ANNS.AlgebraicTopology
open scoped ContinuousMap

variable [T2Space X] [CompactSpace X]

theorem unstar_harmonic (hg : g.Kahler) {v : P.MixedForm ⊤}
    (ht : P.ofDegree p q v.val) (hv : box g u.metric ⊤ v = 0) :
    box g u.metric ⊤ (unstarE g P ⊤ v) = 0 := by
  apply (anti_kernel g u.metric _).mpr
  refine ⟨unstar_closed g u hg hv ht,?_⟩
  change starE g P ⊤ (hol u.metric ⊤ (starE g P ⊤ (unstarE g P ⊤ v))) = 0
  rw [inverse_right,(killed_by_all g u hg hv).2.2.1,map_zero]

def reflected (hg : g.Kahler) (p q : ℕ) :
    harmonic g u.metric p q →ₗ[ℂ] harmonic g u.metric (n-q) (n-p) where
  toFun z := by
    let v := P.asMixed ⊤ p q z.val
    let w := unstarE g P ⊤ v
    have ht : P.ofDegree p q v.val := z.val.property.2
    refine ⟨⟨w.val,w.property,unstar_type g ht⟩,(Partners.kernel_iff g u.metric _).mpr ?_⟩
    exact unstar_harmonic g u hg ht ((Partners.kernel_iff g u.metric _).mp z.property)
  map_add' v w := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun w : P.MixedForm ⊤ ↦ w.val)
      (map_add (unstarE g P ⊤) (P.asMixed ⊤ p q v.val) (P.asMixed ⊤ p q w.val))
  map_smul' c v := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun w : P.MixedForm ⊤ ↦ w.val)
      (map_smul (unstarE g P ⊤) c (P.asMixed ⊤ p q v.val))

theorem reflected_injective (hg : g.Kahler) (p q : ℕ) : Injective (reflected g u hg p q) := by
  intro v w e
  apply Subtype.ext
  apply P.asMixed_injective ⊤ p q
  have e' := congrArg (fun z ↦ P.asMixed ⊤ (n-q) (n-p) (Subtype.val z)) e
  change unstarE g P ⊤ (P.asMixed ⊤ p q v.val) = unstarE g P ⊤ (P.asMixed ⊤ p q w.val) at e'
  exact (Function.LeftInverse.injective (inverse_right g)) e'

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
