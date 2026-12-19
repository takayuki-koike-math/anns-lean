module

public import ANNS.ChapterIII.ClosedPositiveManifold
public import ANNS.ChapterIII.RestrictedRowAction

/-! # ANNS III.2.103. Local potentials for actual global currents using the row actions of (173) -/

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

open Plurisubharmonic Integration.Lelong

structure Displays (T : Current h a C K) (q : R.space)
    (Ω : Opens (H n)) (u : H n → WithBot ℝ) : Prop where
  domain : Ω ≤ Lelong.domain h a q
  potential : PotentialCurrent.Potential Ω u
  action : ∀ (β : H n ≃L[ℂ] ℂ × H (n-1)) (φ : Bidegree.Test Ω)
    (g : FormTest h a C K), Horizontal h a C K q (proj β) φ g →
      T g = 2 * rowAction β (PotentialCurrent.current Ω u) φ

def Represents (T : Current h a C K) (S : Global h.chart.atlas) : Prop :=
  ∃ P : Data h.chart.atlas, P.toGlobal = S ∧
    ∀ x, Displays h a C K T x (region ⟨n,a.coord x⟩ (P.domain x))
      (P.function x ∘ (a.coord x).symm)

variable {h a C K} {q : R.space} {Ω Ω' : Opens (H n)}
    {u v : H n → WithBot ℝ} {U₀ V₀ W₀ : Current h a C K}

theorem Displays.mono (hd : Displays h a C K U₀ q Ω u) (i : Ω' ≤ Ω) :
    Displays h a C K U₀ q Ω' u := by
  refine ⟨i.trans hd.domain,hd.potential.mono i,?_⟩
  intro β φ g hg
  rw [← PotentialCurrent.restrict_current i hd.potential,rowAction_restrict]
  apply hd.action
  rwa [PotentialCurrent.extend_eq i]

theorem Displays.equal (hu : Displays h a C K U₀ q Ω u) (hv : Displays h a C K V₀ q Ω v)
    (he : ∀ (β : H n ≃L[ℂ] ℂ × H (n-1)) (φ : Bidegree.Test Ω)
      (g : FormTest h a C K), Horizontal h a C K q (proj β) φ g → U₀ g = V₀ g) :
    PotentialCurrent.current Ω u = PotentialCurrent.current Ω v := by
  apply rowAction_separates (PotentialCurrent.current_type _ _) (PotentialCurrent.current_type _ _)
  intro β φ
  obtain ⟨g,hg⟩ := horizontal_exists h a C K q (proj β) (split_proj β) φ φ.contDiff
    (φ.tsupport_subset.trans hu.domain) φ.hasCompactSupport
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [← hu.action β φ g hg,← hv.action β φ g hg,he β φ g hg]

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
