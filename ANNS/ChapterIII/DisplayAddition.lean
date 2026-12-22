module

public import ANNS.ChapterIII.LocalSiuPotential
public import ANNS.ChapterIII.PotentialAddition
public import ANNS.ChapterIII.SumLogarithmicRate

/-! # ANNS III.2.103. Add represented currents and compare their point numbers -/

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

open Plurisubharmonic LelongNumber Integration.Lelong

variable {h a C K}
    {F G : Family h a C K ((n-1)*2)} {w v : Component R → ℝ}
    {U₀ V₀ W₀ : Current h a C K} {P Q : Component R}
variable {S S' : Global h.chart.atlas} {c : ℝ}

variable {q : R.space} {Ω : Opens (H n)} {u v w : H n → WithBot ℝ} {z : H n}

theorem Displays.scaled (hd : Displays h a C K U₀ q Ω u) (hc : 0 < c) :
    Displays h a C K ((c:ℂ) • U₀) q Ω (scale c ∘ u) := by
  refine ⟨hd.domain,hd.potential.scaled hc,?_⟩
  intro β φ g hg
  rw [smul_apply,hd.action β φ g hg,PotentialCurrent.current_scaled hd.potential hc,
    rowAction_smul,smul_eq_mul]
  ring

theorem Displays.add (hu : Displays h a C K U₀ q Ω u)
    (hv : Displays h a C K V₀ q Ω v) :
    Displays h a C K (U₀+V₀) q Ω (u+v) := by
  refine ⟨hu.domain,hu.potential.add hv.potential,?_⟩
  intro β φ g hg
  rw [add_apply,hu.action β φ g hg,hv.action β φ g hg,
    PotentialCurrent.current_add hu.potential hv.potential,rowAction,rowAction,rowAction,
    map_add,LinearMap.add_apply,mul_add]

theorem Displays.number (hu : Displays h a C K U₀ q Ω u)
    (hv : Displays h a C K U₀ q Ω v) (hz : z ∈ Ω) :
    LelongNumber.number u z = LelongNumber.number v z := by
  have he := hu.equal hv (fun _ _ _ _ ↦ rfl)
  let T := PotentialCurrent.current Ω u
  have hf : PotentialCurrent.HasPotential T u := ⟨hu.potential,rfl⟩
  have hg : PotentialCurrent.HasPotential T v := ⟨hv.potential,he⟩
  exact (hf.atPoint hz).invariant (hg.atPoint hz)

theorem Displays.lower [NeZero n] (hu : Displays h a C K U₀ q Ω u)
    (hw : Displays h a C K W₀ q Ω w) (hc : 0 < c)
    (hv : Displays h a C K (U₀ - (c:ℂ) • W₀) q Ω v) (hz : z ∈ Ω) :
    c * LelongNumber.number w z ≤ LelongNumber.number u z := by
  have hd := hw.scaled hc
  have hs := hv.add hd
  rw [sub_add_cancel] at hs
  rw [← hs.number hu hz,← LelongNumber.scaled (hw.potential.valid hz) hc]
  exact (le_add_of_nonneg_left (hv.potential.valid hz).nonneg).trans
    (sum_lower (hv.potential.valid hz) (hd.potential.valid hz) (hs.potential.valid hz))

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
