module

public import ANNS.ChapterIII.BoundedGeneratorDifference
public import ANNS.ChapterIII.GenericSectionOrder
public import ANNS.ChapterIII.SiuWeightLocality

/-! # ANNS III.2.104. The generic order of a finite ideal and the Lelong number of its weight -/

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

open Siu Atlas.Potential
variable {s₀ : ι → Sections R.space ⊤}

def primeMin (s : ι → Sections R.space ⊤) (P : Component R) :=
  ⨅ i,ord R P.val (s i)

omit [Fintype ι] in
theorem prime_ne_top (h : IsComplexManifold R) (P : Component R) (hx : x ∈ P.val)
    (hn : ∃ i,germAt R (U := ⊤) (x := x) trivial (s₀ i) ≠ 0) :
    primeMin (R := R) s₀ P ≠ ⊤ := by
  obtain ⟨i,hi⟩ := hn
  exact ne_of_lt (lt_of_le_of_lt (iInf_le _ i) (lt_top_iff_ne_top.mpr
    (fun he ↦ hi ((exponent_eq_top (hyper h P)).mp he x hx))))

theorem system_generic [NeZero n] (a : h.chart.atlas.Pure n) (P : Component R)
    (hs : SystemValues (R := R) s₀ v) (hn : primeMin (R := R) s₀ P ≠ ⊤) :
    Generic R P (fun y ↦ h.chart.atlas.lelong (system v) y =
      ((primeMin (R := R) s₀ P).toNat : ℝ)) := by
  have hg := Generic.all (fun i ↦ generic_section h P (s₀ i)) h
  apply hg.mono
  intro y _ hy
  have he : orderMin (R := R) (x := y) s₀ trivial = primeMin (R := R) s₀ P :=
    iInf_congr hy
  rw [hs.number (h := h) a (x := y) trivial
    ((min_finite h _).mp (he ▸ hn)),he]

def SystemRegular (s : ι → Sections R.space ⊤) : Prop :=
  ∀ x : R.space,∃ i,germAt R (U := ⊤) (x := x) trivial (s i) ≠ 0

theorem SystemValues.valid (hs : SystemValues (R := R) s₀ v) (a : h.chart.atlas.Pure n)
    (hn : SystemRegular (R := R) s₀) : Atlas.Potential.Valid h.chart.atlas ⊤ (system v) :=
  ⟨hs.psh (h := h) a,fun y hy ↦ hs.closure (h := h) a hy (hn y)⟩

def currentOfSystem (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (hs : SystemValues (R := R) s₀ v) (hn : SystemRegular (R := R) s₀) :=
  Atlas.Potential.ddc (hs.valid (h := h) a hn)

variable [NeZero n]

theorem system_current_number (a : h.chart.atlas.Pure n) (hs : SystemValues (R := R) s₀ v)
    (hn : SystemRegular (R := R) s₀) (x : R.space) :
    currentNumber (currentOfSystem h a hs hn) x =
      ((orderMin (R := R) (x := x) s₀ trivial).toNat : ℝ) := by
  rw [currentOfSystem,number_ddc a (NeZero.pos n)]
  exact hs.number (h := h) a trivial (hn x)

theorem system_current_generic (a : h.chart.atlas.Pure n) (P : Component R)
    (hs : SystemValues (R := R) s₀ v) (hn : SystemRegular (R := R) s₀) :
    Generic R P (fun y ↦ currentNumber (currentOfSystem h a hs hn) y =
      ((primeMin (R := R) s₀ P).toNat : ℝ)) := by
  obtain ⟨x,hx⟩ := P.nonempty
  apply (system_generic (h := h) a P hs (prime_ne_top h P hx (hn x))).mono
  intro y _ hy
  rwa [currentOfSystem,number_ddc a (NeZero.pos n)]

theorem system_divisorial (a : h.chart.atlas.Pure n) (P : Component R)
    (hs : SystemValues (R := R) s₀ v) (hn : SystemRegular (R := R) s₀) :
    Siu.divisorial h (currentOfSystem h a hs hn) P =
      ((primeMin (R := R) s₀ P).toNat : ℝ) := by
  have hg := system_current_generic (h := h) a P hs hn
  obtain ⟨x,hx,he⟩ := hg.exists (example_2_31_i h)
  exact le_antisymm ((weight_le (number_nonneg a (NeZero.pos n) _) hx).trans_eq he)
    (generic_le h a (NeZero.pos n) _ (hg.mono fun _ _ hz ↦ hz.ge))

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
