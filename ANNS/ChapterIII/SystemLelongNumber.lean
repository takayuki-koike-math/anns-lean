module

public import ANNS.ChapterIII.SectionSystem

/-! # ANNS III.2.104. The local equalities for u and ddᶜu in all admissible charts -/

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

theorem SystemValues.near (hs : SystemValues (R := R) s v) (a : h.chart.atlas.Pure n)
    (hx : x ∈ U) (hn : ∃ i,germAt R hx (s i) ≠ 0) :
    ∃ V : Opens R.space,x ∈ V ∧ V ≤ U ∧ Atlas.Potential.Valid h.chart.atlas V (system v) := by
  have hp := hs.psh (h := h) a
  exact ⟨⟨(U : Set R.space) ∩ interior (_root_.closure {y | system v y ≠ ⊥}),
      U.isOpen.inter isOpen_interior⟩,
    ⟨hx,hp.closure_inside U.isOpen hx (hs.closure (h := h) a hx hn)⟩,inter_subset_left,
    fun y hy ↦ hp y hy.1,fun _ hy ↦ interior_subset hy.2⟩

variable [NeZero n]

theorem SystemValues.number (hs : SystemValues (R := R) s v) (a : h.chart.atlas.Pure n)
    (hx : x ∈ U) (hn : ∃ i,germAt R hx (s i) ≠ 0) :
    h.chart.atlas.lelong (system v) x = ((orderMin (R := R) s hx).toNat : ℝ) := by
  obtain ⟨hg,he⟩ := hs.chart (h := h) hx (a.mem x)
  let w := fun i ↦ pointOrder (germAt R hx (s i))
  obtain ⟨i,hi⟩ := hn
  obtain ⟨k,hk,j,hj⟩ := min_order (w := w) ⟨i,mt (pointOrder_top h).mp hi⟩
  rw [lelong_chart (a.admitted x) (a.mem x),orderMin,hk,ENat.toNat_natCast]
  exact (system_greatest (g := fun i ↦ v i ∘ (a.coord x).symm) hg
    (fun l ↦ (hk.ge.trans (iInf_le w l)).trans_eq (he l).symm) ((he j).trans hj)).csSup_eq

open Atlas.Potential

theorem remark_2_104 (a : h.chart.atlas.Pure n)
    (hs : SystemValues (R := R) s v) (hx : x ∈ U) (hn : ∃ i,germAt R hx (s i) ≠ 0) :
    h.chart.atlas.lelong (system v) x = ((orderMin (R := R) s hx).toNat : ℝ) ∧
    ∃ V : Opens R.space,x ∈ V ∧ V ≤ U ∧ Atlas.Potential.Valid h.chart.atlas V (system v) ∧
      ∀ b : Chart R.space,h.chart.atlas.Admits b → x ∈ b.e.source →
        PotentialCurrent.lelong
          (Lelong.ddc (Bidegree.regular volume (region b V)
            (Hypersurface.lift (realValue (system v ∘ b.e.symm))))) (b.e x)
              = ((orderMin (R := R) s hx).toNat : ℝ) := by
  have he := hs.number (h := h) a hx hn
  obtain ⟨V,hv,hvu,hp⟩ := hs.near (h := h) a hx hn
  refine ⟨he,V,hv,hvu,hp,?_⟩
  intro b hb hy
  let _ : NeZero b.dim := ⟨fun h0 ↦ NeZero.ne n (((a x).symm.trans (dim_eq hb hy)).trans h0)⟩
  rw [PotentialCurrent.lelong_ddc (hp.local hb) (mem_coords hy hv),← lelong_chart hb hy,he]

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
