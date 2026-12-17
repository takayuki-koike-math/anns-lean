module

public import ANNS.ChapterIII.ChernPullback
public import ANNS.ChapterIII.DeRhamNaturality

/-! # ANNS III.2.22. Pulling back the class of the normalized curvature -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (L : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence
attribute [local instance] OrderedCech.has_ext

open Comparison.BaseMap

variable [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
    {B : Atlas Y} {F : Y ⟶ X}

namespace Metric

variable {L} (h : L.Metric) (hF : B.Regular A F)

/-- The pullback takes the class of the actual curvature to the class
for any smooth Hermitian metric on the pulled-back line bundle. -/
theorem proposition_2_22_natural (g : (L.pullObject hF).data.Metric) :
    L.pullDR (L.pullObject hF).data hF ⊤ 2 (h.realClass ⊤) = g.realClass ⊤ := by
  apply (L.pullObject hF).data.deRhamTwo.injective
  refine (L.deRhamTwo_natural _ hF (h.realClass ⊤)).trans ?_
  rw [h.proposition_2_22,g.proposition_2_22,L.realC1_pull hF]

theorem pull_exact (g : (L.pullObject hF).data.Metric) :
    ∃ w : (L.pullObject hF).data.RealForms ⊤ 1,
      (L.pullObject hF).data.realD ⊤ 1 w =
        (show (L.pullObject hF).data.RealForms ⊤ 2 from
          L.pullReal (L.pullObject hF).data hF ⊤ 2 (h.chernReal ⊤)) - g.chernReal ⊤ := by
  let D := (L.pullObject hF).data
  obtain ⟨w,hw⟩ := (D.dr_equal_iff
    (U := ⊤) (k := 1) (L.pullCycle D hF ⊤ 2 (h.chernCocycle ⊤))
    (g.chernCocycle ⊤)).mp (h.proposition_2_22_natural hF g)
  exact ⟨w,congrArg (fun s : D.ClosedReal ⊤ 2 ↦ s.val) hw⟩

end Metric


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
