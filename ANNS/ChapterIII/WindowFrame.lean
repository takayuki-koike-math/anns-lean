module

public import ANNS.ChapterIII.DualCoordinateBound
public import ANNS.ChapterIII.ProbeIntegral

/-! # ANNS III.2.107. The pair of local readings attached to a smooth frame -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

theorem exists_coordRead (c : Cut a) (i : Slot a.val.dim r p q) :
    ∃ T : L2Forms g h p q →L[ℂ] L a.val.dim, ∀ u : Tests P p q,
      T (embed g h p q u) =ᵐ[MeasureTheory.volume] clip a (coordRead c i u) := by
  refine make_readout g h _ c.compact c.within_base (coordRead_fn c i) ?_
  obtain ⟨C,hC,hv⟩ := coordinates_bound g h p q c.compact c.within_base
  obtain ⟨M,hM⟩ := c.toMultiplier.compact.exists_bound_of_continuous
    (scalar_continuous c.toMultiplier.smooth)
  refine ⟨M ^ 2 * C,by positivity,fun u z hz ht ↦ ?_⟩
  change ‖c.toMultiplier.val (a.val.e.symm z) * coord i (coordinatesAt a z u)‖ ^ 2 ≤ _
  rw [norm_mul,mul_pow,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM _) 2)
    (hv u z hz ht i) (sq_nonneg _) (sq_nonneg _)

namespace Window

variable (W : Window a)

def frame (p q : ℕ) :
    Friedrichs.Frame MeasureTheory.volume (Slot a.val.dim r p q)
      (Tests P p q) (L2Forms g h p q) (E := H a.val.dim) where
  test i φ := W.probe φ i
  read i := read g h W.small.compact W.small.within_base (W.small.test i) (W.small.test_supported i)
  dual i := (exists_coordRead g h W.big i).choose

theorem frame_read (i : Slot a.val.dim r p q) (u : Tests P p q) :
    (W.frame g h p q).read i (embed g h p q u) =ᵐ[MeasureTheory.volume]
      clip a (densityRead g h a (W.small.test i) u) :=
  read_ae g h W.small.compact W.small.within_base _ (W.small.test_supported i) u

theorem frame_dual (i : Slot a.val.dim r p q) (u : Tests P p q) :
    (W.frame g h p q).dual i (embed g h p q u) =ᵐ[MeasureTheory.volume]
      clip a (coordRead W.big i u) :=
  (exists_coordRead g h W.big i).choose_spec u

theorem frame_pairs (p q : ℕ) : (W.frame g h p q).pairs (embed g h p q) :=
  pairs_of_dense (embed_dense g h p q)
    (fun i φ u ↦ W.read_probe g h φ (W.small.test i) (W.small.test_supported i) u)

end Window

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
