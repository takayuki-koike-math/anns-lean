module

public import ANNSUedaBridge.GlobalPrinciple

/-! # ANNS IV.3.2 and IV.3.7, degree zero. The coefficient group is a line exactly in multiples of the Picard order -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open scoped Manifold ContDiff DirectSum ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
open ComplexGeometry.Atlas
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

namespace FunctionsZero
open GlobalSections
open LinearModel (charted manifold compatible dilation)
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  (b : B.Pure 1) (h : P.IsUnitaryFlat)
  (u : P.I → Torus) {a : Edges P.U Torus} (p : Represents P a)
variable [ConnectedSpace X]

theorem coefficient_dimension (n : ℕ) :
    Module.finrank ℂ (Global P u p n) =
      if addOrderOf (line P) ∣ n then 1 else 0 := by
  let _ : CompactSpace B.object.space := inferInstanceAs (CompactSpace X)
  let _ : ConnectedSpace B.object.space := inferInstanceAs (ConnectedSpace X)
  obtain ⟨_,g,v⟩ := FlatLine.via_class (example_2_31_i B.manifold)
    (Components.manifold_reduced B.manifold) (Powers.rank P u p n) (powerFlat P u p n)
  have q : Module.finrank ℂ (Global P u p n) = 1 ↔ addOrderOf (line P) ∣ n :=
    v.trans ((powerZero P u p n).trans Int.natCast_dvd_natCast)
  split
  · exact q.mpr ‹_›
  · exact g.resolve_right (mt q.mp ‹_›)

theorem coefficient_vanishes (n : ℕ) :
    Subsingleton (Global P u p n) ↔ ¬ addOrderOf (line P) ∣ n := by
  let _ := finite P u p n
  rw [← Module.finrank_zero_iff (R:=ℂ),coefficient_dimension]
  split <;> simp [*]

theorem tail_iff :
    (∀ᶠ n in atTop, Subsingleton (Global P u p n)) ↔ ¬ IsOfFinAddOrder (line P) := by
  rw [← addOrderOf_eq_zero_iff]
  refine ⟨fun t => ?_,fun o => ?_⟩
  · by_contra hn
    obtain ⟨N,r⟩ := eventually_atTop.mp t
    have q := r (N * addOrderOf (line P)) (Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero hn))
    exact (coefficient_vanishes P u p _).mp q (dvd_mul_left _ _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [coefficient_vanishes,o,zero_dvd_iff]
    exact hn.ne'

include h in
theorem finite_iff_nontorsion :
    let _ := charted P b
    let _ := manifold P b
    FiniteDimensional ℂ (Along (center V)) ↔ ¬ IsOfFinAddOrder (line P) := by
  let _ := charted P b
  let _ := manifold P b
  obtain ⟨a,p⟩ := represents h
  exact (proposition_3_7_criterion P b h 0 p).trans (tail_iff P 0 p)

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
