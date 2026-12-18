module

public import ANNS.ChapterIII.ReductionOnBase

/-! # ANNS III.2.52. Finite local generators and local lifts for the canonical quotient -/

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

namespace ThickModel

open Reduction Oka Oka.Stein

open Oka.Transfer (ρ rst)

variable (h : IsComplexSpace R)

abbrev redMap (h : IsComplexSpace R) (U : Opens R.space) :=
  Oka.Stein.ringPart (A := functions h) (R := structureSheaf R) (projection R) U

theorem onto (a : Coeff (reducedSheaf R) U) (p : R.space) (hp : p ∈ U) :
    ∃ (V : Opens R.space) (i : V ≤ U), p ∈ V ∧ ∃ b, redMap h V b = ρ (reducedSheaf R) i a := by
  obtain ⟨V,i,hv,b,hb⟩ := (nil R).section_lift (U := U) a hp
  exact ⟨V,i,hv,b,Subtype.ext (funext hb)⟩

theorem finite (p : R.space) :
    ∃ (U : Opens R.space), p ∈ U ∧
      ∃ (J : Type) (_ : Fintype J) (a : J → Coeff (structureSheaf R) U),
        (∀ j, redMap h U (a j) = 0) ∧
        ∀ {W : Opens R.space} (i : W ≤ U) (b : Coeff (structureSheaf R) W), redMap h W b = 0 →
          ∀ x ∈ W, ∃ (T : Opens R.space) (k : T ≤ W), x ∈ T ∧
            ∃ c : J → Coeff (structureSheaf R) T,
              (∑ j, c j * ρ (structureSheaf R) (k.trans i) (a j)) = ρ (structureSheaf R) k b := by
  obtain ⟨U,hp,d,s,hs⟩ := (nil_coherent h).1 p
  refine ⟨U,hp,Fin d,inferInstance,fun j ↦ (s j).val,
    fun j ↦ ((nil R).kernel_iff (U := U) _).mpr (s j).property,?_⟩
  intro W i b hb x hx
  let t : Sec (nil R).asModule W := ⟨b,((nil R).kernel_iff (U := W) b).mp hb⟩
  obtain ⟨T,k,l,ht,c,hc⟩ := (spans_iff_local s).mp hs W i t x hx
  refine ⟨T,k,ht,c,?_⟩
  have e := congrArg (fun a : Sec (nil R).asModule T ↦ a.val) hc
  change (∑ j, c j • rst (nil R).asModule l (s j)).val = _ at e
  rw [Submodule.coe_sum] at e
  exact e

end ThickModel

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
