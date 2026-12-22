module

public import ANNS.ChapterIII.UniformDirPole

/-! # ANNS III.2.176. Existence of the harmonic dipole on a simply connected Riemann surface. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

/-- A simple pole with a globally smooth correction whose real differential lies in
the L² closure of the compactly supported real gradients. -/
structure Dipole (D : Surface A) (p : X) where
  H : X → ℂ
  k : X → ℂ
  Y : D.Hilbert
  source : D.Source p H
  patch : Source.Patch D p H Y univ k
  exactField : Y ∈ D.exactSpace
  pole : Pole A p (H+k)

namespace Dipole

variable (P : Dipole D p)

abbrev map (P : Dipole D p) : X → ℂ := P.H + P.k
abbrev real (P : Dipole D p) (x : X) := (P.map x).re
abbrev imag (P : Dipole D p) (x : X) := (P.map x).im
abbrev correction (P : Dipole D p) (x : X) := (P.k x).re
abbrev principal (P : Dipole D p) (x : X) := (P.H x).re

theorem exists_dipole [T2Space X] [ParacompactSpace X] [SimplyConnectedSpace X]
    (D : Surface A) (p : X) : Nonempty (Dipole D p) := by
  obtain ⟨H,h⟩ := Source.exists_source D p
  obtain ⟨Y,hy⟩ := h.corrector
  obtain ⟨k,hk⟩ := h.globalize hy
  obtain ⟨t⟩ := h.chart_of_patch (hk.atPole trivial) (fun x => hk.regular x trivial)
  exact ⟨⟨H,k,Y,h,hk,hy.exactField,t⟩⟩

theorem agrees : D.grad P.correction =ᵐ[D.μ] ⇑P.Y := by
  simpa only [Measure.restrict_univ] using P.patch.agrees

theorem smooth (x : X) : D.C P.correction x := (P.patch.smooth x trivial).re

theorem regular (hx : x ≠ p) : A.Good P.map x := P.pole.good x hx

theorem real_smooth (hx : x ≠ p) : D.C P.real x := (D.analytic (P.regular hx)).re

theorem imag_smooth (hx : x ≠ p) : D.C P.imag x := (D.analytic (P.regular hx)).im

theorem finite_energy [T2Space X] (hs : IsClosed S) (he : p ∉ S) :
    MemLp (D.grad P.real) 2 (D.μ.restrict S) := by
  have h₀ := mem_off P.source.compact_re (fun x hn => (P.source.smooth x hn).re) hs he
  have h₁ := ((Lp.memLp P.Y).ae_eq P.agrees.symm).restrict S
  apply (h₀.add h₁).ae_eq
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  exact (grad_add (P.source.smooth x (fun h => he (h ▸ hx))).re (P.smooth x)).symm

theorem gradient_relation (hx : x ≠ p) : D.grad P.imag x = -Complex.I * D.grad P.real x :=
  D.cr (P.regular hx)

end Dipole

end Surface

end ANNS.ChapterIII.Uniformization
