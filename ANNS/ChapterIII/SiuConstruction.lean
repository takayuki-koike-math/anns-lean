module

public import ANNS.ChapterIII.SiuExpansion

/-! # ANNS III.2.103. Existence and uniqueness by the weak limit of finite removals -/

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


theorem construct (hl : LocalPotentials h a C K) (hb : PrimeBound h a C K)
    (hi : AnalyticInput h a C K) (hr : SingleRemoval h a C K) (hn : 0 < n)
    (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S) (hf : Terms h a C K F) :
    ∃! D,IsDecomposition h a C K U₀ D := by
  have hw := divisorial_nonneg h a hn S
  have hc : (Function.support (divisorial h S)).Countable :=
    (support_divisorial h a hn S).symm ▸ primes_countable h a hn S (hi.levels hn hu hs)
  have hb' := maximal_sum hl hr hn hu hs hf
  obtain ⟨L,hL,-⟩ := hb'.converges hw hc hf
  have hv := hL.residual hb'
  obtain ⟨Z,hz⟩ := hl _ hv
  have ht : WeakSum F (divisorial h S) (U₀ - (U₀ - L)) := by
    rw [sub_sub_cancel]
    exact hL
  have he : Residual h Z n := by
    refine residual_of_zero h a hn (hi.levels hn hv hz) ?_
    intro P
    have hq := residual_bound hb hr hn hu hs hf hw hv hz ht P
    exact le_antisymm (le_of_add_le_add_left (hq.trans_eq (add_zero _).symm))
      (divisorial_nonneg h a hn Z P)
  let D : Decomposition h a C K := (divisorial h S,U₀ - L)
  have hd : IsDecomposition h a C K U₀ D :=
    ⟨hw,⟨F,fun P _ ↦ hf P,ht⟩,hv,⟨Z,hz,he⟩⟩
  exact ⟨D,hd,fun _ hd' ↦ hd'.unique hd hl hb hr hn hu hs hf⟩

variable {D : Decomposition h a C K}

theorem IsDecomposition.absolute (hd : IsDecomposition h a C K U₀ D)
    (hn : 0 < n) (hf : Terms h a C K F) (f : FormTest h a C K) :
    Summable fun P ↦ ‖(D.1 P : ℂ) * F.term P f‖ :=
  ((hd.weak hf).below hf hn hd.nonnegative hd.positive).absolute hd.nonnegative hf f

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
