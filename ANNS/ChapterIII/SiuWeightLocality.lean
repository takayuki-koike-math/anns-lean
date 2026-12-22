module

public import ANNS.ChapterIII.LocalSiuComparison
public import ANNS.ChapterIII.GenericAway
public import ANNS.ChapterIII.PrimeClosedGeneric

/-! # ANNS III.2.103. Generic infima are unchanged by subtraction on a different prime, using only closed levels -/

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

theorem generic_le (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (hn : 0 < n)
    (S : Global h.chart.atlas) (he : Generic R P (fun x ↦ c ≤ currentNumber S x)) :
    c ≤ divisorial h S P := by
  have hs : P.val ⊆ level S c :=
    Generic.closed (P := P) (E := level S c) he (example_2_31_i h) (level_closed a hn S c)
  exact (weight_iff (P := P) (number_nonneg a hn S)).mpr hs

theorem generic_eq (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (hn : 0 < n)
    (S S' : Global h.chart.atlas) (he : Generic R P (fun x ↦ currentNumber S x = currentNumber S' x)) :
    divisorial h S P = divisorial h S' P := by
  apply le_antisymm
  · apply generic_le h a hn
    exact he.mono (fun _ hx e ↦ (weight_le (number_nonneg a hn S) hx).trans_eq e)
  apply generic_le h a hn
  exact he.mono (fun _ hx e ↦ (weight_le (number_nonneg a hn S') hx).trans_eq e.symm)

theorem agrees_sub (U₀ : Current h a C K) (F : Family h a C K ((n-1)*2))
    (P : Component R) (c : ℂ) :
    Agrees h a C K U₀ (U₀ - c • F.term P) ⟨P.valᶜ,P.closed.isOpen_compl⟩ := by
  intro f hf
  have hh := F.support P f (fun _ hx ↦ hf _ (fun he ↦ he hx))
  rw [sub_apply,smul_apply,hh,smul_zero,sub_zero]

theorem Represents.off_prime (hu : Represents h a C K U₀ S)
    (F : Family h a C K ((n-1)*2)) {r : ℂ}
    (hv : Represents h a C K (U₀ - r • F.term P) S')
    (hn : 0 < n) (hne : Q ≠ P) : divisorial h S Q = divisorial h S' Q := by
  apply generic_eq h a hn
  exact (generic_away h hne).mono fun _ _ hx ↦ hu.number_eq hv (agrees_sub U₀ F P r) hx

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
