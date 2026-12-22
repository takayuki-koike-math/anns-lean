module

public import ANNS.ChapterIII.AnalyticIntegration
public import ANNS.ChapterIII.DivisorSupport
public import ANNS.ChapterIII.PureCodimension

/-! # ANNS III.2.98. The dimensions of prime divisors and a family of supported currents -/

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

namespace DivisorCurrent

open Weil (Divisor Component Effective meeting on_compact)
open ManifoldExteriorDerivative
open scoped BoundedContinuousFunction

include a in
theorem prime_dimension (P : Component R) :
    1 ≤ n ∧ ∀ z, localDim (subspace R P.val) z = ((n - 1 : ℕ) : Dimension.Value) := by
  have hs := example_2_31_i h
  have hp := P.property.1
  obtain ⟨x,hx⟩ := P.nonempty
  have hn := (ComplexGeometry.pure_iff h.chart).mpr a
  have he : Nonempty (vanishing R P.val).base := ⟨⟨x,(support_vanishing hp).ge hx⟩⟩
  have hd := (Codimension.pure_iff (k := 1) hs hn _ (theorem_2_163 hs hp).1
    (canonical hs hp).2.1 he).mp (by rw [support_vanishing hp]; exact P.property.2.2)
  exact ⟨hd.1,hd.2.2⟩

structure Family (k : ℕ) where
  term : Component R → StrongDual ℂ (Test h a C K k)
  support : ∀ P,supportedOn h a C K P.val k (term P)

def Terms (F : Family h a C K ((n-1) * 2)) : Prop :=
  ∀ P : Component R, IsIntegral h a C K P.val (n-1) (F.term P)

theorem family_exists_direct :
    ∃ F : Family h a C K ((n-1) * 2),Terms h a C K F := by
  choose T hT _ using fun P : Component R ↦ theorem_2_96_direct h a C K
    P.property.1 (prime_dimension h a P).2 (Nat.sub_le n 1)
  exact ⟨⟨T,fun P ↦ (hT P).support⟩,hT⟩

theorem family_of (e : ∀ P : Component R,Nonempty (Source R P.val)) :
    ∃ F : Family h a C K ((n-1) * 2),Terms h a C K F := by
  choose T hT _ using fun P : Component R ↦ of_source h a C K (e P).some
    P.property.1 (prime_dimension h a P).2 (Nat.sub_le n 1)
  exact ⟨⟨T,fun P ↦ (hT P).support⟩,hT⟩

theorem family_exists (input : DesingularizationInput) :
    ∃ F : Family h a C K ((n-1) * 2),Terms h a C K F :=
  family_of h a C K (fun P ↦ source_of_resolution input (example_2_31_i h) P.property.1)

end DivisorCurrent

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
