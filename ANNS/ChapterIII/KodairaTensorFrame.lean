module

public import ANNS.ChapterIII.KodairaAdjointTwist
public import ANNS.ChapterIII.FrameSections

/-! # ANNS III.2.136. Holomorphic tensor frames on intersections of open sets -/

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


variable (L : HolBundle.Object A r) (M : HolBundle.Object A m)
    (e : L.data.Frame T) (f : M.data.Frame U)

def frameTensor : (Tensor.bundle L.data M.data).data.Frame (T ⊓ U) where
  basis y := ((e.basis ⟨y.val,y.property.1⟩).tensorProduct
    (f.basis ⟨y.val,y.property.2⟩)).reindex finProdFinEquiv
  sections l := by
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective l
    let a := e.basisChart.basis (show T ⊓ U ≤ T from inf_le_left) i
    let b := f.basisChart.basis (show T ⊓ U ≤ U from inf_le_right) j
    let w := (Tensor.iso L.data M.data).hom.val.app (op (T ⊓ U)) (pureTensor a b)
    have h : (Tensor.bundle L.data M.data).data.predicate.ev w = (fun y : ↥(T ⊓ U) =>
        (((e.basis ⟨y.val,y.property.1⟩).tensorProduct
          (f.basis ⟨y.val,y.property.2⟩)).reindex finProdFinEquiv) (finProdFinEquiv (i,j))) := by
      funext y
      rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply,Module.Basis.tensorProduct_apply]
      unfold w a b
      rw [Tensor.iso_pure,e.basis_apply,f.basis_apply]
    have hv := (Tensor.bundle L.data M.data).data.ev_section w
    rw [h] at hv
    exact hv

theorem frameTensor_apply (x : ↥(T ⊓ U)) (i : Fin r) (j : Fin m) :
    (frameTensor L M e f).basis x (finProdFinEquiv (i,j)) =
      (e.basis ⟨x.val,x.property.1⟩ i ⊗ₜ[ℂ] f.basis ⟨x.val,x.property.2⟩ j) := by
  change (((e.basis ⟨x.val,x.property.1⟩).tensorProduct
    (f.basis ⟨x.val,x.property.2⟩)).reindex finProdFinEquiv) (finProdFinEquiv (i,j)) = _
  rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply,Module.Basis.tensorProduct_apply]
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
