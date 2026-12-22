module

public import ANNS.ChapterIII.HermitianTrace
public import ANNS.ChapterIII.HarmonicEnergy
public import ANNS.ChapterI.GreeneTheorem
public import ANNS.ChapterIII.QConvexReduction

/-! # ANNS III.2.154. Strong n-completeness without any Kähler hypothesis -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2730000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.RealModel

open ANNS.GreeneWu ANNS.RiemannianDensity Bundle ComplexGeometry
open scoped Bundle ContDiff Manifold Topology
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} (d : A.Pure n)
open Set ANNS.ChapterII ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Exhaustion
open ANNS.GreeneWu.Beltrami

theorem critical_exhaustion [T2Space X] [SecondCountableTopology X]
    [PreconnectedSpace X] [NoncompactSpace X] (p : 1 ≤ n) :
    ∃ f : X → ℝ, A.RealCOn ∞ f univ ∧ Exhausts f ∧
      (∀ x, 0 ≤ f x) ∧ Direction.Critical d f := by
  let := charted d
  let := real d
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (R n) X
  obtain ⟨g,hg⟩ := hermitian d
  let : RiemannianBundle (V n (X:=X)) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ,R n) ∞ (R n) (V n (X:=X)) := by
    exact ⟨g.inner,g.contMDiff,fun _ _ _ => rfl⟩
  have l : 2 ≤ 2*n := by omega
  obtain ⟨u,hu,he,hh⟩ := scalar_embedding (M:=X) l
  obtain ⟨s,k⟩ := strict_radius (m:=2*n) (by omega) he hh
  refine ⟨radius u,smooth d _ s,proper_exhausts hu,radius_nonneg _,critical d _ s ?_⟩
  exact fun x c => pair_in_frame d x _ (hg x) s c (k x)

variable {S : LocRingSpC} [PreconnectedSpace S.space] [NoncompactSpace S.space]

/-- Apply Greene–Wu to a J-invariant metric.  Torsion and first order terms
are irrelevant at a critical point. A scalar change of exhaustion gives a
positive Levi direction everywhere, also on non-Kähler manifolds. -/
theorem strong_n (m : IsComplexManifold S) (a : m.chart.atlas.Pure n) (p : 1 ≤ n) :
    QComplete (example_2_31_i m) .strong n := by
  let := m.hausdorff
  let := m.countable
  obtain ⟨f,h,e,r,c⟩ := critical_exhaustion a p
  exact Direction.Critical.completion m c h e r

theorem open_surface (m : IsComplexManifold S) (a : m.chart.atlas.Pure 1) :
    QComplete (example_2_31_i m) .strong 1 := strong_n m a le_rfl

end ANNS.ChapterIII.QConvexity.RealModel
