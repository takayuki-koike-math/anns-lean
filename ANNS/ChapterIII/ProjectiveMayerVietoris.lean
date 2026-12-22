module

public import ANNS.ChapterI.SphereIntegralFormula
public import ANNS.ChapterI.ProjectiveMaps
public import ANNS.ChapterIII.ComplexTangent

/-! # ANNS III.2.128. A homology epimorphism for a cover with one acyclic open set -/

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

theorem epiLeft {S : SSet.{0}} (A B : S.Subcomplex)
    (hB : IsZero ((chains coeff B).homology (k+1))) (hd : connect coeff A B k = 0) :
    ∃ f : (chains coeff A).homology (k+1) ⟶ (chains coeff (A ⊔ B)).homology (k+1), Epi f := by
  have h : Epi (homologyMap (sequence coeff A B).g (k+1)) :=
    ((shortExact coeff A B).homology_exact₃ (k+1) k rfl).epi_f hd
  let L : chains coeff A ⟶ chains coeff A ⊞ chains coeff B := biprod.inl
  let R : chains coeff A ⊞ chains coeff B ⟶ chains coeff A := biprod.fst
  have hL : Epi (homologyMap L (k+1)) := by
    have e : homologyMap R (k+1) ≫ homologyMap L (k+1) = 𝟙 _ := by
      conv_rhs =>
        rw [← homologyMap_id,← biprod.total,homologyMap_add,homologyMap_comp,
          homologyMap_comp,hB.eq_of_tgt (homologyMap biprod.snd _) 0,zero_comp,add_zero]
    exact epi_of_epi_fac e
  exact ⟨homologyMap L (k+1) ≫ homologyMap (sequence coeff A B).g (k+1),inferInstance⟩

end ANNS.ChapterIII.ProjectiveTopology
