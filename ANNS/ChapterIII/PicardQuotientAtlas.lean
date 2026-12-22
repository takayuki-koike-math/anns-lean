module

public import ANNS.ChapterIII.PicardLatticeProjection
public import ANNS.ChapterIII.UnderlyingSmooth
public import ANNS.ChapterIII.ManifoldDimension

/-! # ANNS III.2.138. Compact complex manifold structure on V/Λ, independent of all coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus

open ANNS ANNS.ChapterIII.ComplexTangent Topology
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m n : ℕ}
    (L : AddSubgroup V) (e : V ≃ₗ[ℂ] H n)


variable [TopologicalSpace V] [IsModuleTopology ℂ V]

theorem hausdorff (h : Lattice L e) : T2Space (V ⧸ L) := by
  let _ := IsModuleTopology.isTopologicalAddGroup ℂ V
  let _ := (coordinates e).symm.toHomeomorph.t2Space
  let _ := discrete L e h
  have hc : IsClosed ((projection L e).ker : Set (H n)) := inferInstance
  have he : (L : Set V) = e ⁻¹' ((projection L e).ker : Set (H n)) := by
    ext z
    exact ((mem_kernel L e (e z)).trans (by rw [e.symm_apply_apply]; rfl)).symm
  have hl : IsClosed (L : Set V) := he ▸ hc.preimage (coordinates e).continuous
  infer_instance

theorem secondCountable (h : Lattice L e) : SecondCountableTopology (V ⧸ L) := by
  have hq : IsOpenQuotientMap (projection L e) :=
    ⟨projection_onto L e,(quotient L e).continuous,(cover L e h).local_homeomorph.isOpenMap⟩
  exact hq.secondCountableTopology

def quotientAtlas (h : Lattice L e) := atlas (cover L e h)

theorem change_basis (h : Lattice L e) (f : V ≃ₗ[ℂ] H m) (k : Lattice L f) :
    (quotientAtlas L e h).Equivalent (quotientAtlas L f k) := by
  apply compatible _ _ (e.symm.trans f).toContinuousLinearEquiv
  intro z
  change QuotientAddGroup.mk (f.symm (f (e.symm z))) = (QuotientAddGroup.mk (e.symm z) : V ⧸ L)
  rw [f.symm_apply_apply]

theorem manifold (h : Lattice L e) :
    IsComplexManifold (quotientAtlas L e h).object ∧
      PureDim (quotientAtlas L e h).object n ∧ CompactSpace (V ⧸ L) := by
  let _ := hausdorff L e h
  let _ := secondCountable L e h
  exact ⟨(quotientAtlas L e h).manifold,((quotientAtlas L e h).pure_iff).mpr (pure _),compact L e h⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
