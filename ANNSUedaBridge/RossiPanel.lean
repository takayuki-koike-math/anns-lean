module

public import ANNSUedaBridge.RossiSolution
public import ANNSUedaBridge.RossiLevel
public import ANNSUedaBridge.PanelGeneration
public import ANNSUedaBridge.ReducedPicard

/-! # ANNS IV.6.15. Finite detection on a whole space of analytic cocycles -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterIV.SmoothCurve
open AlgebraicGeometry AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion
open scoped Classical Manifold ContDiff
namespace RossiTest
open Functions
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {W U : Opens X} {V : Opens W} {C : Set X}

open OrderedCech OrderedCech.Comparison
open ANNS.ChapterIV.GermCohomology
attribute [local instance] has_ext
variable {I : Type} {D : Panels C}
open Ueda Ueda.Geometry Ueda.Formal
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {J : Type} {Ω : Set X} {A : Cover C J Ω} {n : ℕ}

open Exceptional Contraction Exhaustion Plurisubharmonic.Space
open scoped Center.Layer Line.GlobalJet
variable [T2Space X] [SecondCountableTopology X] (e : SurfaceMatch L) (hr : ReducedAnalyticCurve C)
    (hc : IsCompact C) (r : RossiBasis (example_2_31_i L.manifold) C)
include e hr hc r

/-- A fixed ambient covering admits a single order that detects every class
represented on it. The order can depend on the covering. -/
theorem finite_on (D : Panels C) :
    ∃ n : ℕ,∀ u : D.cycles,D.toJet n u = 0 ↔ D.toGerm u = 0 := by
  let t := example_2_31_i L.manifold
  obtain ⟨W,cw,w,_,n,j⟩ := formula_308 (R:=L.object) t r (U:=D.whole) D.contains
  let A := classicalDefiningCover C hr (Manuscript.surfaceCartanCore_from_anns X).cartier
  refine ⟨n,fun u => ⟨fun g => ?_,fun g => ?_⟩⟩
  · obtain ⟨S,sol⟩ := (D.kernel_iff A hc (Center.no_interior hr) n u).mp g
    exact PatchExtension.exact_of_solution S hc.isClosed w e u cw (open_complex t W) j sol
  change linearRestriction C n (D.toGerm u) = 0
  rw [g,map_zero]

theorem separates (x : (convergent C).HOne) (hx : ∀ n,restriction C n x = 0) : x = 0 := by
  obtain ⟨D,u,hu⟩ := Families.generates_all hc x
  change D.toGerm u = x at hu
  obtain ⟨n,g⟩ := finite_on e hr hc r D
  rw [← hu]
  exact (g u).mp (show restriction C n (D.toGerm u) = 0 by rw [hu]; exact hx n)

theorem kernel_trivial : Kfor C = ⊥ := by
  refine bot_unique fun x hx => ?_
  exact separates e hr hc r x ((mem_Kfor x).mp hx)

theorem formal_principle : Line.FPLB C :=
  (Center.fplb_iff hr hc).mpr (kernel_trivial e hr hc r)

end RossiTest
end
end ANNS.ChapterIV.JetTopology
