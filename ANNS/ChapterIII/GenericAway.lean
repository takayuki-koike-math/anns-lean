module

public import ANNS.ChapterIII.GenericOnPrime
public import ANNS.ChapterIII.AnalyticLevelCodimension

/-! # ANNS III.2.103. A generic point on a prime outside any different prime, and invariance of the infimum -/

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

variable {ν μ : R.space → ℝ} {P Q : Component R}

theorem generic_away (h : IsComplexManifold R) (hne : P ≠ Q) :
    Generic R P (fun x ↦ x ∉ Q.val) := by
  have ha : AnalyticSubset R (P.val ∩ Q.val) :=
    Branches.analytic_all.mpr fun x ↦ Branches.germs_inter (example_2_31_i h)
      (Branches.analytic_germ P.property.1 x) (Branches.analytic_germ Q.property.1 x)
  have hs : P.val ∩ Q.val ⊂ P.val :=
    ⟨inter_subset_left,fun e ↦ hne (Principal.prime_eq h (e.trans inter_subset_right))⟩
  exact Generic.of_exception ha hs (fun _ hx hn ↦ hx.2 ⟨hx.1,hn⟩)

theorem weight_congr (h : IsComplexSpace R) (hn : ∀ x,0 ≤ ν x) (hm : ∀ x,0 ≤ μ x)
    (hu : AnalyticLevels R ν) (hv : AnalyticLevels R μ)
    (he : Generic R P (fun x ↦ ν x = μ x)) : weight ν P = weight μ P := by
  obtain ⟨x,_,h₁,h₂,h₃⟩ := ((generic_weight h hn hu P).and
    ((generic_weight h hm hv P).and he)).exists h
  exact h₁.symm.trans (h₃.trans h₂)

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
