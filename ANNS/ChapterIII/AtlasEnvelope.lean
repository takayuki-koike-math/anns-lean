module

public import ANNS.ChapterIII.PshEnvelopes
public import ANNS.ChapterIII.PshAtlas

/-! # ANNS III.2.86. The regularized envelope in arbitrary charts is the least plurisubharmonic majorant. -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open Plurisubharmonic.Envelope

theorem PshAt.upper (h : A.PshAt u x) : UpperSemicontinuousAt u x := by
  let a := A.chart x
  obtain ⟨D,ho,hx,hp⟩ := h
  intro b hb
  have he : (u ∘ a.e.symm) (a.e x) < b := by rwa [Function.comp_apply,a.e.left_inv (A.mem x)]
  have h' := hp.upper _ hx b he
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hx)] at h'
  filter_upwards [(a.e.continuousAt (A.mem x)).eventually h',a.e.eventually_left_inverse
    (A.mem x)] with y hy hy'
  rwa [Function.comp_apply,hy'] at hy

theorem PshOn.upper (h : A.PshOn u U) : UpperSemicontinuousOn u U :=
  fun y hy ↦ (h y hy).upper.upperSemicontinuousWithinAt U

variable {ι : Type*} [Nonempty ι] {G : ι → X → WithBot ℝ}

theorem envelope_chart (ha : A.Admits a) (ho : IsOpen U) (hb : LocallyBounded U G)
    (hg : ∀ i,A.PshOn (G i) U) :
    Psh (coordsOn a U) (envelope G ∘ a.e.symm) := by
  have hl := hb.preimage (e := a.e.symm) (V := coordsOn a U)
    (fun _ hz ↦ a.e.symm.continuousAt hz.1) (fun _ hz ↦ hz.2)
  apply (Envelope.proposition_2_86 (open_coords a ho) hl
    (fun i ↦ psh_coords ha (hg i))).congr (open_coords a ho)
  exact fun _ hz ↦ Envelope.coord a.e.symm hz.1 (supFamily G)

theorem proposition_2_86 (ho : IsOpen U) (hb : LocallyBounded U G)
    (hg : ∀ i,A.PshOn (G i) U) : A.PshOn (envelope G) U :=
  (psh_cover ho).mpr fun x _ ↦ ⟨_,A.admits_chart x,A.mem x,envelope_chart
    (A.admits_chart x) ho hb hg⟩

theorem least_envelope (ho : IsOpen U) (hb : LocallyBounded U G)
    (hg : ∀ i,A.PshOn (G i) U) :
    A.PshOn (envelope G) U ∧ (∀ i, ∀ x ∈ U,G i x ≤ envelope G x) ∧
      ∀ h,A.PshOn h U → (∀ i, ∀ x ∈ U,G i x ≤ h x) → ∀ x ∈ U,envelope G x ≤ h x := by
  refine ⟨proposition_2_86 ho hb hg,fun i _ hx ↦ hb.le hx i,?_⟩
  intro h hp hm x hx
  exact least (hp _ hx).upper ((ho.eventually_mem hx).mono
    (fun _ hy ↦ ciSup_le fun i ↦ hm i _ hy))

end Atlas

end ANNS.ChapterIII.ComplexGeometry
