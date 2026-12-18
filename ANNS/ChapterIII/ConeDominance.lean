module

public import ANNS.ChapterIII.ConeProper
public import ANNS.ChapterIII.OpenGermInjection

/-! # ANNS III.2.68. All local equations on the cone pull back along the double cover -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

open AnalyticGeometry.Cartier AnalyticGeometry.Cartier.Pullback AnalyticGeometry.Cartier.Puncture

theorem stalk_inj (w : H 2) : Function.Injective (sharp coverMap w) :=
  sharp_injective space reduced (example_2_31_i Node.A.manifold)
    (Components.manifold_reduced Node.A.manifold) opens w

theorem domain (p : X.space) : IsDomain (LocalRing X p) := by
  obtain ⟨w,rfl⟩ := onto p
  let := ((corollary_2_5 Node.A.manifold).2 w).2.1
  exact Function.Injective.isDomain (sharp coverMap w) (stalk_inj w)

theorem full : Full coverMap := by
  intro w
  let := ((corollary_2_5 Node.A.manifold).2 w).2.1
  let := domain (π w)
  exact Preserves.of_injective (stalk_inj w)

theorem plane_dimension (w : H 2) : localDim P w = 2 :=
  (Dimension.smooth ((Node.A.pure_iff.mpr (plain_pure 2)) w)).trans (by norm_num)

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
