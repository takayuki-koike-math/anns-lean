module

public import ANNS.ChapterIII.KodairaCentral

/-! # ANNS III.2.136. Additivity of the Chern matrix for smooth Hermitian lines -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge Plurisubharmonic Plurisubharmonic.PotentialCurrent Plurisubharmonic.Strict
open scoped ContDiff
variable (L : HolBundle.Object A 1) (h : L.data.Metric) (b : A.Pure n)

variable (M : HolBundle.Object A 1) (k : M.data.Metric)

theorem product_curvature (r₀ : (HolBundle.Line.tensor L M).data.Metric) (x : X) :
    centralCurvature (productWithReference L M h k r₀) b x =
      centralCurvature h b x + centralCurvature k b x := by
  obtain ⟨i,hi⟩ := L.data.cover x
  obtain ⟨j,hj⟩ := M.data.cover x
  let c : Chart X := ⟨n,b.coord x⟩
  let C := b.coord x
  let e := L.data.localFrame i
  let f := M.data.localFrame j
  let d := L.data.display c (b.admitted x) e
  let a := M.data.display c (b.admitted x) f
  let p := productWithReference L M h k r₀
  have hd : x ∈ d.base := ⟨b.mem x,hi⟩
  have ha : x ∈ a.base := ⟨b.mem x,hj⟩
  have ht : x ∈ (L.data.U i ⊓ M.data.U j : Opens X) := ⟨hi,hj⟩
  have h₁ : ∀ᶠ z in 𝓝 (C x), z ∈ d.domain := d.domain.isOpen.mem_nhds (d.to_domain hd)
  have h₂ : ∀ᶠ z in 𝓝 (C x), z ∈ a.domain := a.domain.isOpen.mem_nhds (a.to_domain ha)
  have he : (p.weight (combined L M d a) ∘ C.symm) =ᶠ[𝓝 (C x)]
      (h.weight d ∘ C.symm) + (k.weight a ∘ C.symm) := by
    filter_upwards [h₁,h₂] with z hz h'z
    exact product_weight L M d a h k r₀ (d.from_domain hz) (a.from_domain h'z)
  have h₃ : ContDiffAt ℝ 2 (h.weight d ∘ C.symm) (C x) :=
    ((h.smooth_weight d).contDiffAt h₁).of_le (by simp)
  have h₄ : ContDiffAt ℝ 2 (k.weight a ∘ C.symm) (C x) :=
    ((k.smooth_weight a).contDiffAt h₂).of_le (by simp)
  refine (central_in (HolBundle.Line.tensor L M) p b (frameTensor L M e f) ht).trans ?_
  refine ((same_hessian he).trans (matrix_add h₃ h₄)).trans ?_
  exact congrArg₂ (· + ·) (central_in L h b e hi).symm (central_in M k b f hj).symm

theorem productMetric_curvature [T2Space X] [ParacompactSpace X] (x : X) :
    centralCurvature (productMetric L M h k) b x =
      centralCurvature h b x + centralCurvature k b x :=
  product_curvature L h b M k _ x
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
