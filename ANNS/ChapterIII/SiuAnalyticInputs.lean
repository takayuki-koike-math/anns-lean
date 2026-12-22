module

public import ANNS.ChapterIII.SiuWeightLocality

/-! # ANNS III.2.103. Local potentials, rational loci and two intermediate single-prime properties -/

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

/-- The local-potential existence used in Definition III.2.102 and referred to III.2.118.
`Represents` compares actual tests by (173); a function of point numbers alone does not suffice. -/
def LocalPotentials : Prop :=
  ∀ T : Current h a C K,Positive h a C K T → ∃ S,Represents h a C K T S

/-- Only the positive rational thresholds in [De3, Theorem (2.10)] are needed. -/
def AnalyticInput : Prop :=
  ∀ (T : Current h a C K) (S : Global h.chart.atlas),Positive h a C K T →
    Represents h a C K T S → RationalLevels R (currentNumber S)

/-- The single-component removal assertion in the divisorial argument of
[De3, Lemma (2.17), Theorem (2.18)]. Proved in this development as Siu.removal. -/
def SingleRemoval : Prop :=
  ∀ (T : Current h a C K) (S : Global h.chart.atlas),Positive h a C K T →
    Represents h a C K T S → ∀ (P : Component R) (H : Current h a C K),
      IsIntegral h a C K P.val (n-1) H →
      Positive h a C K (T - (divisorial h S P : ℂ) • H)

/-- Upper bound for one removable coefficient. Proved as Siu.prime_bound from local potentials. -/
def PrimeBound : Prop :=
  ∀ (T : Current h a C K) (S : Global h.chart.atlas),Positive h a C K T →
    Represents h a C K T S → ∀ (P : Component R) (H : Current h a C K),
      IsIntegral h a C K P.val (n-1) H → ∀ t : ℝ,0 ≤ t →
        Positive h a C K (T - (t:ℂ) • H) → t ≤ divisorial h S P

variable {h a C K}
    {F G : Family h a C K ((n-1)*2)} {w v : Component R → ℝ}
    {U₀ V₀ W₀ : Current h a C K} {P Q : Component R}
variable {S S' : Global h.chart.atlas} {c : ℝ}

theorem AnalyticInput.levels (hi : AnalyticInput h a C K) (hn : 0 < n)
    (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S) :
    AnalyticLevels R (currentNumber S) :=
  (rational_iff (example_2_31_i h) (number_nonneg a hn S)).mp (hi U₀ S hu hs)

theorem divisorial_nonneg (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (hn : 0 < n) (S : Global h.chart.atlas) (P : Component R) : 0 ≤ divisorial h S P :=
  weight_nonneg (number_nonneg a hn S) P

theorem support_divisorial (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (hn : 0 < n) (S : Global h.chart.atlas) :
    Function.support (divisorial h S) = primes h S :=
  Set.ext fun P ↦ (divisorial_nonneg h a hn S P).lt_iff_ne'.symm

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
