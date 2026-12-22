module

public import ANNS.ChapterIII.UniformTwoSheets
public import ANNS.ChapterIII.HermitianVolumeRegularity
public import ANNS.ChapterIII.SerreMetricExistence
public import ANNS.ChapterIII.CurveScalarTransition

/-! # ANNS III.2.176. An auxiliary metric and a countable covering for Dirichlet integrals. -/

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

/-- Auxiliary choices. No extra hypothesis on a second countable Riemann surface. -/
structure Surface (A : Atlas X) where
  b : A.Pure 1
  g : Fundamental.Metric b
  a : ℕ → X
  cover : ∀ x : X,∃ n, x ∈ (chart b (a n)).source

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

abbrev c (D : Surface A) (i : X) := chart D.b i

theorem center (D : Surface A) (x : X) : x ∈ (D.c x).source := TranslationCurve.center D.b x

theorem exists_surface (b : A.Pure 1) [Nonempty X] [T2Space X] [ParacompactSpace X]
    [SigmaCompactSpace X] : ∃ D : Surface A,D.b = b := by
  obtain ⟨a,ha⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x => (chart b x).source) (fun x => (chart b x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, TranslationCurve.center b x⟩)
  exact ⟨⟨b,Tangent.Hermitian.choose b,a,fun x => mem_iUnion.mp (ha (mem_univ x))⟩,rfl⟩

def pick (D : Surface A) (x : X) : ℕ := Nat.find (D.cover x)

abbrev key (D : Surface A) (x : X) := D.a (D.pick x)

theorem chosen (D : Surface A) (x : X) : x ∈ (D.c (D.key x)).source :=
  Nat.find_spec (D.cover x)

variable [MeasurableSpace X] [BorelSpace X]

theorem measurable_pick (D : Surface A) : Measurable D.pick := by
  apply measurable_to_countable'
  intro n
  have he : D.pick ⁻¹' {n} = (D.c (D.a n)).source ∩
      ⋂ k : ℕ, ⋂ (_ : k < n), (D.c (D.a k)).sourceᶜ := by
    ext x
    rw [mem_inter_iff,mem_iInter₂]
    change D.pick x = n ↔ _
    constructor
    · rintro rfl
      exact ⟨D.chosen x,fun k hk => Nat.find_min (D.cover x) hk⟩
    · exact fun h => le_antisymm (Nat.find_min' (D.cover x) h.1)
        (le_of_not_gt fun l => h.2 _ l (D.chosen x))
  rw [he]
  exact (D.c _).open_source.measurableSet.inter (MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => (D.c _).open_source.measurableSet.compl)

variable [SigmaCompactSpace X]

abbrev μ (D : Surface A) : Measure X := HodgeVolume.dV D.g

end Surface

end ANNS.ChapterIII.Uniformization
