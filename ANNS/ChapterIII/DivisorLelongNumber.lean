module

public import ANNS.ChapterIII.SectionLelong

/-! # ANNS III.2.102. Lelong numbers of principal divisors using (173) and the actual chart matching of III.2.99 -/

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

variable {hf : Regular f}
    {T₀ : StrongDual ℂ (Source.Test h a C K ((n-1)*2))}

def principal (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (f : Sections R.space ⊤) (hf : Regular f) :=
  Atlas.Potential.ddc (log_valid (h := h) a hf)

theorem log_potential (hf : Regular f) (q : R.space) :
    PotentialCurrent.Potential (domain h a q) (Poles.single ∘ localValue h a q f) := by
  have hg := (regular_section h f).mpr hf
  exact PotentialCurrent.of_dense (log_rep (h := h) (a := a) hg q).2.psh
    (dense_log (h := h) (a := a) (q := q) hg)

theorem Formula.local_potential (ht : Formula h a C K f hf T₀)
    {S : CoeffCurrent (domain h a q)} (hs : Matches h a C K T₀ q S) :
    PotentialCurrent.HasPotential S
      (Plurisubharmonic.scale PotentialCurrent.factor ∘ (Poles.single ∘ localValue h a q f)) := by
  have hp := log_potential (h := h) (a := a) hf q
  have he : realLog (localValue h a q f) = realValue (Poles.single ∘ localValue h a q f) := by
    funext z
    by_cases hz : localValue h a q f z = 0 <;> simp [realLog,realValue,Poles.single,hz]
  refine ⟨hp.scaled PotentialCurrent.factor_pos,?_⟩
  rw [(formula_173 ((regular_section h f).mpr hf) ht.divisor hs).1.symm,
    logDistribution,he,PotentialCurrent.ddc_potential hp]

theorem principal_number [NeZero n] (a : h.chart.atlas.Pure n) (hf : Regular f)
    (x : R.space) :
    Atlas.Potential.currentNumber (principal h a f hf) x =
      ((pointOrder ((Along.Family.ofSection R f).germ x)).toNat : ℝ) := by
  rw [principal,Atlas.Potential.number_ddc a (NeZero.pos n)]
  exact section_number (h := h) a (((regular_section h f).mpr hf) x)

theorem Formula.lelong [NeZero n] (ht : Formula h a C K f hf T₀)
    {S : CoeffCurrent (domain h a q)} (hs : Matches h a C K T₀ q S)
    (hx : x ∈ (a.coord q).source) :
    PotentialCurrent.lelong S (a.coord q x) =
      ((pointOrder ((Along.Family.ofSection R f).germ x)).toNat : ℝ) := by
  have hn := (regular_section h f).mpr hf
  have hL := (log_potential (h := h) (a := a) hf q).valid ((a.coord q).map_source hx)
  have he := section_number (h := h) a (hn x)
  rw [lelong_chart (a.admitted q) hx] at he
  rw [(ht.local_potential hs).lelong_eq ((a.coord q).map_source hx),
    scaled hL PotentialCurrent.factor_pos,PotentialCurrent.factor,
    mul_inv_cancel_left₀ (by positivity)]
  exact he

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
