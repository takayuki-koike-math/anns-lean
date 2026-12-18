module

public import ANNS.ChapterIII.PshManifoldAgreement
public import ANNS.ChapterIII.LogSumPoles
public import ANNS.ChapterIII.ModelNullstellensatz

/-! # ANNS III.2.89. Simultaneous local ambient representatives for a finite family of original sections, modulo nilpotents only at evaluation. -/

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

open Plurisubharmonic.Poles Oka.Grauert

variable {ι : Type} [Fintype ι]

theorem lift_function (a : Space.Patch (base h) x) (hx : x ∈ U)
    (s : Sections R.space U) {v : R.space → ℂ}
    (hv : ∀ p : U,R.value p s = v p) :
    ∃ f : H a.dim → ℂ,AnalyticAt ℂ f (a.j x) ∧ v =ᶠ[𝓝 x] f ∘ a.j := by
  let W := a.base ⊓ U
  have i : Open.up W ⊤ ≤ U := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property.2
  let b := (nil R).restriction U s
  let t : (onOpen (base h) W).Global := Oka.Transfer.ρ (base h).R i b
  apply a.represent (V := W) inf_le_left ⟨a.mem,hx⟩ t
  intro z
  let p : Open.up W ⊤ := ⟨z.val,z,trivial,rfl⟩
  exact ((base h).res i p b).trans
    ((ThickModel.value_eq (U := U) ⟨p.val,i p.property⟩ s h).trans (hv ⟨_,i p.property⟩))

theorem lift_family (a : Space.Patch (base h) x) (hx : x ∈ U)
    (s : ι → Sections R.space U) {v : ι → R.space → ℂ}
    (hv : ∀ i,∀ p : U,R.value p (s i) = v i p) :
    ∃ (S : Set (H a.dim)) (F : ι → H a.dim → ℂ), IsOpen S ∧ a.j x ∈ S ∧
      (∀ i, AnalyticOnNhd ℂ (F i) S) ∧ ∀ᶠ y in 𝓝 x,∀ i,v i y = F i (a.j y) := by
  choose F hf he using fun i ↦ lift_function a hx (s i) (hv i)
  obtain ⟨S,hs,ho,hm⟩ := _root_.mem_nhds_iff.mp
    (eventually_all.mpr (fun i ↦ (hf i).eventually_analyticAt))
  exact ⟨S,F,ho,hm,fun i _ hy ↦ hs hy i,eventually_all.mpr he⟩

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
