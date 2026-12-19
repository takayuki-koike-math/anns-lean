module

public import ANNS.ChapterIII.PositiveTail
public import ANNS.ChapterIII.SiuAnalyticInputs

/-! # ANNS III.2.103. A bound on a residual coefficient by testing one additional subtraction -/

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

theorem PrimeBound.below (hb : PrimeBound h a C K) (hn : 0 < n)
    (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S)
    (hf : Terms h a C K F) (hw : ∀ P,0 ≤ w P)
    (hv : Positive h a C K V₀) (ht : WeakSum F w (U₀ - V₀)) (P : Component R) :
    w P ≤ divisorial h S P :=
  hb U₀ S hu hs P (F.term P) (hf P) (w P) (hw P) ((ht.below hf hn hw hv).one P)

theorem residual_bound (hb : PrimeBound h a C K) (hr : SingleRemoval h a C K)
    (hn : 0 < n) (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S)
    (hf : Terms h a C K F) (hw : ∀ P,0 ≤ w P)
    (hv : Positive h a C K V₀) (hs' : Represents h a C K V₀ S')
    (ht : WeakSum F w (U₀ - V₀)) (P : Component R) :
    w P + divisorial h S' P ≤ divisorial h S P := by
  have ha := (ht.tail hf hn hw).one P
  have hg := hr _ _ hv hs' P _ (hf P)
  have he := ha.add hg
  apply hb U₀ S hu hs P (F.term P) (hf P) _
    (add_nonneg (hw P) (divisorial_nonneg h a hn S' P))
  rw [Complex.ofReal_add,add_smul (w P : ℂ) (divisorial h S' P : ℂ) (F.term P)]
  rw [sub_right_comm U₀ V₀,sub_add_sub_cancel,sub_sub] at he
  exact he

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
