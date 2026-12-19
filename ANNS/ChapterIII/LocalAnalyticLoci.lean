module

public import ANNS.ChapterIII.SystemOrderLocus
public import ANNS.ChapterIII.AnalyticDomainGerm

/-! # ANNS III.2.104. Local equations on a smaller chart suffice to determine an analytic germ on the manifold -/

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

theorem analytic_of_region (a : h.chart.atlas.Pure n) (hx : x ∈ U) {E : Set R.space}
    (ha : AnalyticSubset (model (region ⟨n,a.coord x⟩ U))
      {z : region ⟨n,a.coord x⟩ U | (a.coord x).symm z.val ∈ E}) :
    Analytic R x (setGerm R x E) := by
  let e := a.coord x
  let D := region ⟨n,e⟩ U
  let z : domain h a x := ⟨e x,e.map_source (a.mem x)⟩
  let w : D := ⟨e x,mem_coords (a.mem x) hx⟩
  let F (V : Opens (H n)) := {y : V | e.symm y.val ∈ E}
  have ht : Analytic (model D) w (setGerm (model D) w (F D)) := analytic_germ ha w
  have hg : Analytic (model (domain h a x)) z
      (setGerm (model (domain h a x)) z (F (domain h a x))) := by
    rw [Euclidean.analytic_iff] at ht ⊢
    obtain ⟨m,f,hf,he⟩ := ht
    refine ⟨m,f,hf,?_⟩
    filter_upwards [he,D.isOpen.mem_nhds w.property] with p hp hp'
    have hs : p ∈ domain h a x := hp'.1
    exact (Euclidean.image_mem (S := F (domain h a x))
      (⟨p,hs⟩ : domain h a x)).trans
      ((Euclidean.image_mem (S := F D) (⟨p,hp'⟩ : D)).symm.trans hp)
  have he := analytic_at_image (B₀ := E) (param h a x) z hg (fun _ ↦ Iff.rfl)
  have he' : (param h a x).val.base z = x := e.left_inv (a.mem x)
  rwa [he'] at he

omit [Fintype ι] in
theorem local_orderMin (a : h.chart.atlas.Pure n) (hs : SystemValues (R := R) s v)
    (hx : x ∈ U) (k : ℕ) {E : Set R.space}
    (he : ∀ y : U, y.val ∈ E ↔ (k:ℕ∞) ≤ orderMin (R := R) s y.property) :
    Analytic R x (setGerm R x E) := by
  apply analytic_of_region (h := h) a hx
  let D := region ⟨n,a.coord x⟩ U
  let g (i) := v i ∘ (a.coord x).symm
  have hg (i) : AnalyticOnNhd ℂ (g i) D := by
    intro z hz
    exact (in_param (h := h) (a := a) (q := x) (U := U) (⟨z,hz.1⟩ : domain h a x)
      hz.2 (s i) (v i) (hs i)).choose
  let F (i : ι) := {z : D | (k:ℕ∞) ≤ pointOrder (Oka.germAt (g i) z (hg i _ z.property))}
  have ht : {z : D | (a.coord x).symm z.val ∈ E} = ⋂ i,F i := by
    ext z
    let y : U := ⟨(a.coord x).symm z.val,z.property.2⟩
    rw [mem_ofPred_eq,he y,orderMin,le_iInf_iff,mem_iInter]
    refine forall_congr' fun i ↦ ?_
    let t : domain h a x := ⟨z.val,z.property.1⟩
    obtain ⟨_,hh⟩ := in_param (h := h) (a := a) (q := x) (U := U)
      t z.property.2 (s i) (v i) (hs i)
    rw [← pointOrder_equiv ((openStalk (param h a x) t).trans (center t))]
    exact iff_of_eq (congrArg (fun b : HolGerm (H n) ↦ (k:ℕ∞) ≤ pointOrder b) hh)
  rw [ht]
  exact analytic_iInter (example_2_31_i (example_2_3_domain D)) F
    (fun i ↦ chart_order_analytic (hg i) k)

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
