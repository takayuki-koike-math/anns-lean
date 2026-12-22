module

public import ANNS.ChapterIII.ProjectiveMayerVietoris

/-! # ANNS III.2.128. Relative homology estimate, including connected intersections in degree one -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology ANNS.Projective ComplexTangent Topology Set Function
open scoped LinearAlgebra.Projectivization ContinuousMap Classical Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

open ANNS.MayerVietoris ANNS.SmallSingular HomologicalComplex
open CategoryTheory CategoryTheory.Limits
variable (U V : Set X)

theorem zero_connect [PathConnectedSpace ↥(U ∩ V)] :
    connect coeff (inSubset X U) (inSubset X V) 0 = 0 := by
  let A := inSubset X U
  let B := inSubset X V
  have h : (sequence coeff A B).f ≫ biprod.fst = fstIn coeff A B := biprod.lift_fst _ _
  apply (@cancel_mono _ _ _ _ _ _ (overlap_mono X U V)).mp
  rw [zero_comp,← h,homologyMap_comp,← Category.assoc]
  rw [show connect coeff A B 0 ≫ homologyMap (sequence coeff A B).f 0 = 0 from
    (shortExact coeff A B).δ_comp 1 0 rfl,zero_comp]

theorem epi_of_cover (hu : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = univ)
    [ContractibleSpace V] [PathConnectedSpace ↥(U ∩ V)]
    (hz : k ≠ 0 → IsZero (IntegralSingularHomology ↥(U ∩ V) k)) :
    ∃ f : IntegralSingularHomology U (k+1) ⟶ IntegralSingularHomology X (k+1), Epi f := by
  have hd : connect coeff (inSubset X U) (inSubset X V) k = 0 := by
    by_cases h : k = 0
    · subst k
      exact zero_connect U V
    · exact ((hz h).of_iso (overlapIso X U V k)).eq_of_tgt _ _
  obtain ⟨f,hf⟩ := epiLeft _ _ (local_zero X V _ (Nat.succ_ne_zero k)) hd
  exact ⟨(localIso X U _).inv ≫ f ≫ (unionIso X U V hu hv hc _).hom,inferInstance⟩

end ANNS.ChapterIII.ProjectiveTopology
