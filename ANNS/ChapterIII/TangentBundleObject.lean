module

public import ANNS.ChapterIII.HolomorphicTangent
public import ANNS.ChapterIII.DualSheaf
public import ANNS.ChapterIII.BundleActualAtlas

/-! # ANNS III.2.14. The same tangent bundle and holomorphic atlas as in III.2.6. -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace Tangent

variable {A : Atlas X} (h : A.Pure n)

def bundle (h : A.Pure n) : Object A n := by
  letI := h.charted
  letI := h.complex 1
  refine {
    V := TangentSpace 𝓘(ℂ,H n)
    data := {
      total := atlas h
      I := X
      e := frame h
      cover := cover h
      linear := fun i ↦ ?_
      hol := fun i ↦ ⟨fun _ hz ↦ BundleAtlas.trivialization A (plain n) _ _
          (compatible h) i hz,
        fun _ hz ↦ BundleAtlas.trivialization_inv A (plain n) _ _ (compatible h) i hz⟩ } }
  change (trivializationAt (H n) (TangentSpace 𝓘(ℂ,H n)) i).IsLinear ℂ
  infer_instance

abbrev cotangent : Object A n := HolBundle.Presentation.Dual.bundle (bundle h).data

theorem example_2_14_tangent [T2Space X] [SecondCountableTopology X] :
    IsComplexManifold (bundle h).data.total.object ∧
    IsComplexManifold (cotangent h).data.total.object ∧
    Modules.Rank (bundle h).sheaf n ∧ Modules.Rank (cotangent h).sheaf n :=
  ⟨manifold h,(cotangent h).manifold,(bundle h).rank,(cotangent h).rank⟩

theorem coordinate (p q : X) {x : X} (hp : x ∈ (h.coord p).source)
    (hq : x ∈ (h.coord q).source) (v : H n) :
    ((bundle h).data.transition q p x).val *ᵥ v = h.velocity p q x v := by
  rw [(bundle h).data.transition_apply (i := q) (j := p) hq hp,
    (bundle h).data.read_apply (i := q) hq]
  have he := (bundle h).data.inverse_write (i := p) hp v
  rw [← he]
  exact congrArg Prod.snd (change h p q x ⟨hp,hq⟩ v)

end Tangent

end ANNS.ChapterIII.ComplexGeometry
