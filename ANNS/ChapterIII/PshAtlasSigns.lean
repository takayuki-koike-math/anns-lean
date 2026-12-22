module

public import ANNS.ChapterIII.PshAtlas
public import ANNS.ChapterIII.MeanRigidity

/-! # ANNS III.2.84. Pluriharmonicity is equivalent to plurisubharmonicity of both signs on an arbitrary complex manifold. -/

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

theorem lemma_2_84 (ho : IsOpen U) :
    A.PluriharmonicOn (fun x ↦ (r x : ℂ)) U ↔
      A.PshOn (Plane.ofReal r) U ∧ A.PshOn (Plane.ofReal (-r)) U := by
  constructor
  · intro h
    have hp (x : X) := (Mollifier.lemma_2_84 (f := r ∘ (A.chart x).e.symm)
      (open_coords (A.chart x) ho)).mp (pluri_chart_on (A.admits_chart x) h)
    exact ⟨fun x hx ↦ ⟨_,open_coords _ ho,mem_coords (A.mem x) hx,(hp x).1⟩,
      fun x hx ↦ ⟨_,open_coords _ ho,mem_coords (A.mem x) hx,(hp x).2⟩⟩
  rintro ⟨hp,hm⟩ x hx
  exact (Mollifier.lemma_2_84 (f := r ∘ (A.chart x).e.symm)
    (open_coords (A.chart x) ho)).mpr
    ⟨psh_coords (A.admits_chart x) hp,psh_coords (A.admits_chart x) hm⟩ _
      (mem_coords (A.mem x) hx)

end Atlas

end ANNS.ChapterIII.ComplexGeometry
