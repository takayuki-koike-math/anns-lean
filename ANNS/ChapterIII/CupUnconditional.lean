module

public import ANNS.ChapterIII.CupNormalCompact
public import ANNS.ChapterIII.CupIntegralComparison
public import ANNS.ChapterIII.CupDimensionZero

/-! # ANNS III.2 (202), (203) without a triangulation hypothesis -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext

open ChartedSubdivision LocalChains
variable [T2Space M] [CompactSpace M] {b : A.Pure n}

section
variable [MeasurableSpace M] [BorelSpace M] (g : Fundamental.Metric b)

/-- The top integral on a compact complex manifold is represented by one
charted integer cycle. Neither a triangulation nor a homology generator is
an input. All scalar test forms are allowed. -/
theorem cycle_exists :
    ∃ z : C A (2*n), NoBoundary z ∧ ∀ α : ScalarForm A,
      Hodge.integral g α = valueAt ℂ z ((diagram A).periods (2*n) α) := by
  cases n with
  | zero =>
    let _ := KodairaEmbedding.discrete_of_pure b
    let _ : Finite M := finite_of_compact_of_discrete
    let _ : Fintype M := Fintype.ofFinite M
    let R := PointCells.cells b (Fintype.equivFin M).symm
    exact ⟨R.paired.cycle,R.paired.closed,fun α =>
      (R.fundamental_integral g α).trans (R.paired.eval_period α).symm⟩
  | succ n =>
    exact positive_cycle (p:=2*n+1) g rfl

end

/-- Choose a single normalized integral cycle; it works for every metric. -/
def integralCycle (b : A.Pure n) : IntegralCycle b := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  let t := cycle_exists g
  exact IntegralCycle.ofIntegral g t.choose t.choose_spec.1 t.choose_spec.2

def integralDegree (b : A.Pure n) : Ordinary M (2*n) →ₗ[ℤ] ℤ :=
  (integralCycle b).value

def integralPairing (b : A.Pure n) :
    MultilinearMap (RingHom.id ℤ) (fun _ : Fin n => Picard.Classes A.object) ℤ :=
  (integralCycle b).pairing

theorem integralPairing_ordinary (b : A.Pure n) (L : Fin n → Picard.Classes A.object) :
    integralPairing b L = integralDegree b (classProduct A L) := rfl

theorem integralPairing_perm (b : A.Pure n) (L : Fin n → Picard.Classes A.object)
    (σ : Equiv.Perm (Fin n)) : integralPairing b (L ∘ σ) = integralPairing b L :=
  (integralCycle b).pairing_perm L σ

/-- Compatibility only. The new definition does not use this hypothesis. -/
theorem integralPairing_eq (b : A.Pure n) (ht : Triangulable A (2*n)) :
    integralPairing b = pairing b ht := (integralCycle b).pairing_eq ht

section
variable [MeasurableSpace M] [BorelSpace M] (g : Fundamental.Metric b)

/-- ANNS (203), with no triangulation, atlas refinement or prescribed cycle. -/
theorem formula_203_integral (f : Fin n → Factor A) :
    topNumber g f =
      (integralDegree b (ordinaryProduct fun i => ordinaryC1 (space A) (f i).obj) : ℂ) :=
  (integralCycle b).formula_203 g f

/-- ANNS (202), evaluated on the very same ordinary integral cycle. -/
theorem formula_202_integral {a : A.Pure 2} (G : Fundamental.Metric a) (v w : Factor A) :
    intersection G v.metric w.metric =
      (integralDegree a (ordinaryCup (ordinaryC1 (space A) v.obj)
        (ordinaryC1 (space A) w.obj)) : ℂ) :=
  (integralCycle a).formula_202 G v w

theorem integral_exists_unconditional (f : Fin n → Factor A) :
    ∃! k : ℤ,topNumber g f = (k : ℂ) := (integralCycle b).integral_exists g f

theorem integralPairing_curvature (f : Fin n → Factor A) :
    (integralPairing b (fun i => Line.cl (f i).obj) : ℂ) = topNumber g f :=
  (integralCycle b).pairing_curvature g f

theorem integralPairing_surface {a : A.Pure 2} (G : Fundamental.Metric a) (v w : Factor A) :
    (integralPairing a ![Line.cl v.obj,Line.cl w.obj] : ℂ) = intersection G v.metric w.metric :=
  (integralCycle a).pairing_surface G v w

end
end ANNS.ChapterIII.IntersectionCup
