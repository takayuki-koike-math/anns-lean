module

public import ANNS.ChapterIII.KodairaTensorFrame
public import ANNS.ChapterIII.LineWeight

/-! # ANNS III.2.136. Pointwise coefficients of the tensor frame of two line bundles -/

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


variable (L M : HolBundle.Object A 1)
    (a a' : L.data.Display) (d d' : M.data.Display)


def combined : (HolBundle.Line.tensor L M).data.Display where
  chart := a.chart
  admitted := a.admitted
  T := a.T ⊓ d.T
  frame := frameTensor L M a.frame d.frame
  base := a.base ⊓ d.base
  source _ hx := a.source hx.1
  valid _ hx := ⟨a.valid hx.1,d.valid hx.2⟩

theorem combined_basis (ha : x ∈ a.base) (hd : x ∈ d.base) :
    (combined L M a d).basisVector x 0 =
      (a.basisVector x 0 ⊗ₜ[ℂ] d.basisVector x 0) := by
  have ht : x ∈ (a.T ⊓ d.T : Opens X) := ⟨a.valid ha,d.valid hd⟩
  unfold Display.basisVector
  rw [(combined L M a d).frame.column ht,a.frame.column (a.valid ha),d.frame.column (d.valid hd)]
  have he := frameTensor_apply L M a.frame d.frame ⟨x,ht⟩ 0 0
  rw [show finProdFinEquiv ((0 : Fin 1),(0 : Fin 1)) = 0 from by decide] at he
  exact he

theorem combined_read (ha : x ∈ a.base) (hd : x ∈ d.base)
    (u : L.V x) (v : M.V x) :
    (combined L M a d).frame.read x (u ⊗ₜ[ℂ] v) 0 =
      a.frame.read x u 0 * d.frame.read x v 0 := by
  have ht : x ∈ (combined L M a d).base := ⟨ha,hd⟩
  have he : (u ⊗ₜ[ℂ] v) =
      (a.frame.read x u 0 * d.frame.read x v 0) • (combined L M a d).basisVector x 0 := by
    rw [combined_basis L M a d ha hd,mul_smul]
    change (u ⊗ₜ[ℂ] v) = a.frame.read x u 0 • d.frame.read x v 0 •
      (a.basisVector x 0 ⊗ₜ[ℂ] d.basisVector x 0)
    rw [← TensorProduct.tmul_smul,TensorProduct.smul_tmul',← Metric.frame_span d hd,
      ← Metric.frame_span a ha]
  rw [he,map_smul,Pi.smul_apply,Display.basisVector,
    (combined L M a d).frame.read_write ((combined L M a d).valid ht),Pi.single_eq_same,
    smul_eq_mul,mul_one]

theorem combined_coefficient (ha : x ∈ a.base) (hd : x ∈ d.base)
    (ha' : x ∈ a'.base) (hd' : x ∈ d'.base) :
    (combined L M a d).coefficient (combined L M a' d') 0 0 x =
      a.coefficient a' 0 0 x * d.coefficient d' 0 0 x := by
  change (combined L M a d).frame.read x ((combined L M a' d').basisVector x 0) 0 = _
  rw [combined_basis L M a' d' ha' hd',combined_read L M a d ha hd]
  rfl
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
