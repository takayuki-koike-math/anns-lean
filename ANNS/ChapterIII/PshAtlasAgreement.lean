module

public import ANNS.ChapterIII.PshAtlasPatch

/-! # ANNS III.2.87. Comparison on a manifold with the definitions in III.2.80 and III.2.85. No pure dimension is needed. -/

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

open Plurisubharmonic.Strict AnalyticGeometry.Potentials

variable {l : ℕ∞ω}

theorem oka_psh_at : Space.PshAt A.oka u x ↔ A.PshAt u x := by
  let a := A.chart x
  have ha := A.admits_chart x
  have hx := A.mem x
  constructor
  · intro hu
    obtain ⟨S,ho,hy,g,hg,he⟩ := ha.germ hx ((Space.in_any Space.stable_ps (ha.patch hx)).mp hu)
    obtain ⟨D,hD,hdo,hd⟩ := _root_.mem_nhds_iff.mp (he.and (ho.eventually_mem hy))
    refine ⟨D,hdo,hd,?_⟩
    exact (Psh.mono hg fun _ hz ↦ (hD hz).2).congr hdo (fun _ hz ↦ (hD hz).1.symm)
  rintro ⟨S,ho,hy,hp⟩
  exact ha.germ_back hx ho hy hp

theorem oka_psh : Space.PshOn A.oka u U ↔ A.PshOn u U :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ oka_psh_at

theorem oka_strict_at : Space.StrictPshAt A.oka u x ↔ A.StrictPshAt u x := by
  have ha := A.admits_chart x
  have hx := A.mem x
  constructor
  · intro hu
    obtain ⟨S,_,hy,g,hg,he⟩ := ha.germ hx ((Space.strict_any (ha.patch hx)).mp hu)
    exact StrictAt.congr (hg _ hy) he.symm
  intro hu
  have h : StrictAt (u ∘ (A.chart x).e.symm) ((A.chart x).e x) := hu
  obtain ⟨S,hs,ho,hy⟩ := _root_.mem_nhds_iff.mp h.near
  exact ha.germ_back hx ho hy fun _ hz ↦ hs hz

theorem oka_strict : Space.StrictPshOn A.oka u U ↔ A.StrictPshOn u U :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ oka_strict_at

theorem oka_Ck_at (hr : Space.CkAt A.oka l r x) : A.RealCAt l r x := by
  have ha := A.admits_chart x
  have hx := A.mem x
  obtain ⟨S,ho,hy,g,hg,he⟩ := ha.germ hx
    ((Space.in_any (Space.stable_smooth l) (ha.patch hx)).mp hr)
  exact (ContDiffOn.contDiffAt hg (ho.mem_nhds hy)).congr_of_eventuallyEq he

theorem oka_Ck (ho : IsOpen U) : Space.CkOn A.oka l r U ↔ A.RealCOn l r U := by
  refine ⟨fun h _ hx ↦ oka_Ck_at (h _ hx),?_⟩
  intro h x hx
  exact (A.admits_chart x).germ_back (A.mem x) (open_coords _ ho) (mem_coords (A.mem x) hx)
    (h.chart (A.admits_chart x))

end Atlas

end ANNS.ChapterIII.ComplexGeometry
