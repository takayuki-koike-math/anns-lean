module

public import ANNS.ChapterIII.LelongOrder
public import ANNS.ChapterIII.LelongNowhereDense

/-! # ANNS III.2.102. Identification of ν with the maximal-ideal order of any nonzero holomorphic stalk on a manifold -/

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

theorem germ_in_chart (hx : x ∈ (a.coord q).source)
    {s : Sections R.space U} (hy : x ∈ U)
    {u : R.space → ℂ} (hu : ∀ z : U,R.value z s = u z.val) :
    ∃ ha : AnalyticAt ℂ (u ∘ (a.coord q).symm) (a.coord q x),
      pointOrder (Oka.germAt (u ∘ (a.coord q).symm) (a.coord q x) ha) =
        pointOrder (germAt R hy s) := by
  obtain ⟨e,he⟩ := in_chart (h := h) hx
  obtain ⟨ha,hg⟩ := he hy s u hu
  exact ⟨ha,hg ▸ pointOrder_equiv e (germAt R hy s)⟩

theorem stalk_number [NeZero n] (a : h.chart.atlas.Pure n)
    {s : Sections R.space U} (hx : x ∈ U)
    {u : R.space → ℂ} (hu : ∀ z : U,R.value z s = u z.val) (hs : germAt R hx s ≠ 0) :
    h.chart.atlas.lelong (Poles.single ∘ u) x = ((pointOrder (germAt R hx s)).toNat : ℝ) := by
  obtain ⟨ha,he⟩ := germ_in_chart (h := h) (a.mem x) hx hu
  rw [lelong_chart (a.admitted x) (a.mem x)]
  change number (Poles.single ∘ (u ∘ (a.coord x).symm)) (a.coord x x) = _
  have hn := mt (pointOrder_top h).mp hs
  exact number_order ha (he.trans (ENat.natCast_toNat hn).symm)

theorem section_number [NeZero n] (a : h.chart.atlas.Pure n)
    (hf : (Along.Family.ofSection R f).germ x ≠ 0) :
    h.chart.atlas.lelong (Poles.single ∘ value f) x =
      ((pointOrder ((Along.Family.ofSection R f).germ x)).toNat : ℝ) :=
  stalk_number (h := h) a (s := f) (x := x) trivial (fun _ ↦ rfl) hf

theorem log_valid (a : h.chart.atlas.Pure n) (hf : Regular f) :
    Atlas.Potential.Valid h.chart.atlas ⊤ (Poles.single ∘ value f) := by
  have hg := (regular_section h f).mpr hf
  constructor
  · intro x _
    exact (psh_iff (a.admitted x) (a.mem x)).mpr
      ⟨(a.coord x).target,(a.coord x).open_target,(a.coord x).map_source (a.mem x),
        (log_rep (h := h) (a := a) hg x).2.psh⟩
  intro x _
  apply (closure_coords (a := ⟨n,a.coord x⟩) (a.mem x)).mp
  exact dense_log (h := h) (a := a) (q := x) hg ((a.coord x).map_source (a.mem x))

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
