module

public import ANNS.ChapterIII.ProjectiveOverlapSphere
public import ANNS.ChapterIII.ProjectiveDeformation

/-! # ANNS III.2.128. The projective hyperplane controls positive homology below the real dimension -/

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

open CategoryTheory CategoryTheory.Limits
abbrev CP (n : ℕ) := ℙ ℂ (H (n+1))

def splitHomeo (n : ℕ) : CP n ≃ₜ Ambient n :=
  ANNS.Projective.congr (ContinuousLinearEquiv.ofFinrankEq (by
    simp only [H,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,Module.finrank_self]))

def homologyIso (e : X ≃ₕ Y) (k : ℕ) :
    IntegralSingularHomology X k ≅ IntegralSingularHomology Y k :=
  singularHomologyIsoOfHomotopyEquiv e _ _

theorem hyperplane_epi (n k : ℕ) (hk : k < 2*n+1) :
    ∃ f : IntegralSingularHomology (CP n) (k+1) ⟶ IntegralSingularHomology (CP (n+1)) (k+1),
      Epi f := by
  let : PathConnectedSpace (ANNS.Spheres.Round (2*n+1)) := ANNS.Spheres.unit_path _ (by omega)
  let := ANNS.Spheres.path_of_homotopy (overlapSphere n)
  let : ContractibleSpace (affine (n+1)) := (chart (n+1)).contractibleSpace
  obtain ⟨f,hf⟩ := epi_of_cover (puncture (n+1)) (affine (n+1))
    (open_puncture _) (open_affine _) (cover _) (k := k) (fun hn ↦
      (ANNS.Spheres.off_degree (2*n+1) k hn hk.ne).of_iso (homologyIso (overlapSphere n) k))
  exact ⟨(homologyIso (retract (n+1)) (k+1)).inv ≫ f ≫
    (homologyIso (splitHomeo (n+1)).toHomotopyEquiv (k+1)).inv,inferInstance⟩

end ANNS.ChapterIII.ProjectiveTopology
