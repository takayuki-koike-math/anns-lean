module

public import ANNS.ChapterIII.LocalAnalyticLoci

/-! # ANNS III.2.104. Analytic singularities defined by a bounded change of a positive multiple of a local logarithmic weight -/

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


open Siu Branches Atlas.Potential
variable {P : Data h.chart.atlas} {S₀ : Global h.chart.atlas} {r b : ℝ}

structure LogChart (h : IsComplexManifold R) (P : Data h.chart.atlas)
    (x : R.space) (U : Opens R.space) (v : ι → R.space → ℂ) (r : ℝ) : Prop where
  center : x ∈ U
  domain : U ≤ P.domain x
  factor : 0 < r
  bounded : ∃ b : ℝ,∀ y ∈ U,
    P.function x y ≤ Plurisubharmonic.scale r (system v y) + (b : WithBot ℝ) ∧
    Plurisubharmonic.scale r (system v y) ≤ P.function x y + (b : WithBot ℝ)

def AnalyticSingularities (h : IsComplexManifold R) (S₀ : Global h.chart.atlas) : Prop :=
  ∀ x,∃ P : Data h.chart.atlas,P.toGlobal = S₀ ∧ ∃ (U : Opens R.space) (m : ℕ)
    (s : Fin m → Sections R.space U) (v : Fin m → R.space → ℂ) (r : ℝ),
    SystemValues (R := R) s v ∧ LogChart h P x U v r

variable {y : R.space}

theorem LogChart.nonzero (hc : LogChart h P x U v r) (hs : SystemValues (R := R) s v)
    (hy : y ∈ U) : ∃ i,germAt R hy (s i) ≠ 0 := by
  obtain ⟨b,hb⟩ := hc.bounded
  by_contra! hz
  have ht : ∀ᶠ z in 𝓝 y,∀ i,v i z = 0 := by
    apply eventually_all.mpr
    intro i
    have he := (vanishing_germ (A := univ) hy (s i)).mp
      (by rw [hz i]; exact Ideal.zero_mem _)
    filter_upwards [he,U.isOpen.mem_nhds hy] with z he' hu
    exact (hs i ⟨z,hu⟩).symm.trans (he' hu trivial)
  have hd := mem_closure_iff_frequently.mp ((P.valid x).dense (hc.domain hy))
  obtain ⟨z,hz',ht',hu⟩ := (hd.and_eventually (ht.and (U.isOpen.eventually_mem hy))).exists
  have hi := (hb z hu).1
  rw [(system_pole v z).mpr ht', (PotentialCurrent.scale_bottom r _).mpr rfl,
    WithBot.bot_add] at hi
  exact hz' (le_bot_iff.mp hi)

theorem LogChart.current_number [NeZero n] (hc : LogChart h P x U v r)
    (hs : SystemValues (R := R) s v) (a : h.chart.atlas.Pure n) (hy : y ∈ U) :
    currentNumber P.toGlobal y =
      2 * Real.pi * r * ((orderMin (R := R) s hy).toNat : ℝ) := by
  obtain ⟨b,hb⟩ := hc.bounded
  have hm := (U.isOpen.eventually_mem hy).filter_mono
    (nhdsWithin_le_nhds (s := {y}ᶜ))
  have he : h.chart.atlas.lelong (P.function x) y =
      h.chart.atlas.lelong (Plurisubharmonic.scale r ∘ system v) y :=
    lelong_bounded _ (hm.mono fun _ hz ↦ (hb _ hz).1) (hm.mono fun _ hz ↦ (hb _ hz).2)
  have hn := hc.nonzero hs hy
  obtain ⟨V,hv,_,hp⟩ := hs.near (h := h) a hy hn
  have hl := (hp.local (a.admitted y)).valid (mem_coords (a.mem y) hv)
  rw [P.lelong_eq x (hc.domain hy),he,← hs.number (h := h) a hy hn,
    lelong_chart (a.admitted y) (a.mem y),lelong_chart (a.admitted y) (a.mem y),mul_assoc (2 * Real.pi) r]
  exact congrArg (2 * Real.pi * ·) (scaled hl hc.factor)

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
