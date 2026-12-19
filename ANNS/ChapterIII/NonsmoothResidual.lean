module

public import ANNS.ChapterIII.IsolatedSystem
public import ANNS.ChapterIII.ResidualLevels
public import ANNS.ChapterIII.NoPrimeAtPoints

/-! # ANNS III.2.104. The residual current on the plane has no continuous coefficients near zero -/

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

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {s : ι → Sections R.space U} {v : ι → R.space → ℂ}


namespace IsolatedPole

open Atlas.Potential Siu
open PlaneCusp
open Restriction.Axes (surface)
open Plurisubharmonic.PotentialCurrent (HasAt SmoothAtCurrent ContinuousAtCurrent)


theorem levels (c : ℝ) (hc : 0 < c) :
    level modelCurrent c = if c ≤ 1 then {origin} else ∅ := by
  ext z
  by_cases hz : z = origin
  · subst z
    by_cases h : c ≤ 1 <;> simp [level,one_origin,h]
  have hn : ¬ c ≤ currentNumber modelCurrent z := by rw [zero_away hz]; exact hc.not_ge
  split <;> simp [level,hz,hn]

theorem residual : Residual Node.A.manifold modelCurrent 2 := by
  intro c hc
  have hf : (level modelCurrent c).Finite := by
    rw [levels c hc]
    split <;> simp
  have ha := finite_analytic (example_2_31_i Node.A.manifold) hf
  exact ⟨ha,residual_dim Node.A.manifold surface ha (level_interior surface (by decide) _ hc)
    (surface_small Node.A.manifold ((Atlas.pure_iff _).mpr (Atlas.plain_pure 2)) hf)⟩

theorem no_divisors (P : Component plane) :
    divisorial Node.A.manifold modelCurrent P = 0 :=
  residual.zero surface (by decide) P

def localForm (b : Chart plane.space) :=
  localCurrent b ⊤ (Plurisubharmonic.scale PotentialCurrent.factor ∘ weight)

theorem on_chart (b : Chart plane.space) (hb : Node.A.manifold.chart.atlas.Admits b) :
    localForm b = Lelong.ddc (Bidegree.regular volume (region b ⊤)
      (Hypersurface.lift (realValue (weight ∘ b.e.symm)))) :=
  ddc_chart valid hb

theorem not_continuous (b : Chart plane.space) (hb : Node.A.manifold.chart.atlas.Admits b)
    (hx : origin ∈ b.e.source) : ¬ ContinuousAtCurrent (localForm b) (b.e origin) := by
  have hd : b.dim = 2 := (dim_eq hb hx).symm.trans (surface origin)
  let _ : NeZero b.dim := ⟨fun e ↦ by omega⟩
  let P := ofFunction (valid.scale PotentialCurrent.factor_pos)
  have ht : PotentialCurrent.HasPotential (localForm b) (P.function origin ∘ b.e.symm) :=
    ⟨(P.valid origin).local hb,rfl⟩
  have he : currentNumber modelCurrent origin = PotentialCurrent.lelong (localForm b) (b.e origin) :=
    P.chart_number origin (x := origin) trivial hb hx
  intro h'
  exact one_ne_zero (one_origin.symm.trans (he.trans
    ((ht.atPoint (mem_coords hx trivial)).zero_of_continuous h')))

theorem not_smooth (b : Chart plane.space) (hb : Node.A.manifold.chart.atlas.Admits b)
    (hx : origin ∈ b.e.source) : ¬ SmoothAtCurrent (localForm b) (b.e origin) :=
  fun hs ↦ not_continuous b hb hx hs.continuous

end IsolatedPole

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
