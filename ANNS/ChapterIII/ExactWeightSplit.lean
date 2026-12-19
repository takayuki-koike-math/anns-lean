module

public import ANNS.ChapterIII.WeakSumResidualBound
public import ANNS.ChapterIII.ResidualSingleCoefficient

/-! # ANNS III.2.103. Divisorial coefficients of every positive expansion, before any residual condition -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold

variable {h a C K}
    {F G : Family h a C K ((n-1)*2)} {w v : Component R → ℝ}
    {U₀ V₀ W₀ : Current h a C K} {P Q : Component R}
variable {S S' : Global h.chart.atlas} {c : ℝ}

theorem weight_split (hl : LocalPotentials h a C K)
    (hb : PrimeBound h a C K) (hr : SingleRemoval h a C K)
    (hn : 0 < n) (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S)
    (hf : Terms h a C K F) (hw : ∀ P,0 ≤ w P)
    (hv : Positive h a C K V₀) (hs' : Represents h a C K V₀ S')
    (ht : WeakSum F w (U₀ - V₀)) (P : Component R) :
    divisorial h S P = w P + divisorial h S' P := by
  refine le_antisymm ?_ (residual_bound hb hr hn hu hs hf hw hv hs' ht P)
  have hc := hb.below hn hu hs hf hw hv ht
  have he := remove_limit hl hr hn hu hs hf hc ht P
  have hm := hb _ _ hv hs' P _ (hf P) _ (sub_nonneg.mpr (hc P)) he
  exact (sub_le_iff_le_add'.mp hm)

theorem maximal_sum (hl : LocalPotentials h a C K)
    (hr : SingleRemoval h a C K) (hn : 0 < n)
    (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S) (hf : Terms h a C K F) :
    Below F (divisorial h S) U₀ :=
  fun J ↦ (finite_removal hl hr hn hu hs hf (fun _ ↦ le_rfl) J).1

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
