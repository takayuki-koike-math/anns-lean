import ANNS.ChapterIII.SiuAnalyticity

noncomputable section
open CategoryTheory TopologicalSpace Set ANNS.ChapterIII
open ComplexGeometry ComplexTangent Plurisubharmonic LelongNumber
open Atlas Atlas.Potential
open SiuLevels

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n : ℕ}
    {D : Opens (H n)} {u : H n → WithBot ℝ} {c : ℝ}

example (b : A.Pure n) (hn : 0 < n) (T : Global A) (hc : 0 < c) :
    A.AnalyticSubset (level T c) :=
  atlas_analytic b hn T hc

example [NeZero n] (hu : Psh D u)
    (hf : (D : Set (H n)) ⊆ closure {z | u z ≠ ⊥}) (hc : 0 < c) :
    (Atlas.domain D).AnalyticSubset {p : D | c ≤ number u p.val} :=
  euclidean_dense hu hf hc

example [NeZero n] (hu : Psh D u) (x : D)
    (hf : (D : Set (H n)) ⊆ closure {z | u z ≠ ⊥}) (hc : 0 < c) :
    c ≤ number u x ↔ ∀ j : ℕ, x.val ∈ obstructed u c (j+1) :=
  rate_iff D.isOpen hu x.property ⟨D,D.isOpen,x.property,hu,hf⟩ hc

namespace ANNS.ChapterIII.SiuLevels
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexGeometry.AnalyticGeometry Atlas.Potential
open AnalyticGeometry.Integration AnalyticGeometry.Siu
open Reduction Modification Resolution Dimension LocRingSpC
open Source ManifoldExteriorDerivative
open _root_.ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent (Family Terms)
open _root_.ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil (Component)
open scoped ENat Topology Manifold ContDiff Classical ComplexOrder
variable {R : LocRingSpC} 
    {h : IsComplexManifold R} {a : h.chart.atlas.Pure n}
    {C : Centers h a} {K : CompactExhaustion R.space}
    {T : Current h a C K} {S : Global h.chart.atlas}

example (ht : Positive h a C K T) :
    ∃! S : Global h.chart.atlas, Represents h a C K T S ∧ ∀ r : ℝ, 0 < r →
      IsClosed (level S r) ∧ AnalyticSubset R (level S r) ∧
        1 ≤ Codimension.codim R (level S r) :=
  theorem_2_103_loci ht

example (hn : n ≤ 2) (ht : Positive h a C K T) :
    ∃! D, IsDecomposition h a C K T D :=
  surface_decomposition hn ht

example (ht : Positive h a C K T)
    (hsrc : ∀ P : Component R, Nonempty (Source R P.val)) : Result h a C K T :=
  theorem_2_103_sources ht hsrc

end ANNS.ChapterIII.SiuLevels
