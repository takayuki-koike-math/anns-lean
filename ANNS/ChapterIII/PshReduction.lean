module

public import ANNS.ChapterIII.PshPatchTransport

/-! # ANNS III.2.87. Using the reduction and its homeomorphism, with no change to the structure sheaf of the original space. -/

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

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

abbrev base (h : IsComplexSpace R) := ThickModel.functions h

abbrev red (h : IsComplexSpace R) := ReducedFunctions.functions (complex h) (reduced R)

theorem embeddings (h : IsComplexSpace R) : Oka.Grauert.LocalEmbeddings (base h) := by
  intro p
  obtain ⟨W,hp,d,j,hj⟩ := ReducedFunctions.embeddings (complex h) (reduced R) ((topology R).symm p)
  obtain ⟨U,rfl⟩ := (nil R).pre_surjective W
  exact ⟨U,hp,d,j ∘ ThickModel.pointHomeo U,(ThickModel.chart h U).presentation hj⟩

theorem patch_exists (h : IsComplexSpace R) (x : R.space) : Nonempty (Space.Patch (base h) x) :=
  Space.Patch.exists_of (embeddings h) x

theorem on_reduction (h : IsComplexSpace R) {P : Condition E} {v : R.space → E} :
    Extends (base h) P v x ↔ Extends (red h) P (v ∘ topology R) ((topology R).symm x) := by
  constructor
  · rintro ⟨a,ha⟩
    exact Space.transport (x := (topology R).symm x) (topology R) a ((nil R).pre a.base) a.mem
      (ThickModel.pointHomeo a.base).symm (reverse_chart (ThickModel.chart h a.base))
      (fun _ ↦ rfl) ha
  rintro ⟨⟨W,hx,d,j,hj⟩,ha⟩
  obtain ⟨U,rfl⟩ := (nil R).pre_surjective W
  let a : Space.Patch (red h) ((topology R).symm x) := ⟨_,hx,d,j,hj⟩
  exact Space.transport (x := x) (topology R).symm a U hx (ThickModel.pointHomeo U)
    (ThickModel.chart h U) (fun _ ↦ rfl) (v := v ∘ topology R) ha

theorem on_reduction_set (h : IsComplexSpace R) {P : Condition E} {v : R.space → E} :
    HasOn (base h) P v A ↔ HasOn (red h) P (v ∘ topology R) (topology R ⁻¹' A) :=
  ⟨fun hv _ hx ↦ (on_reduction h).mp (hv _ hx),
    fun hv _ hx ↦ (on_reduction h).mpr (hv _ hx)⟩

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
