module

public import ANNS.ChapterIII.DisplayTestCocycle

/-! # ANNS III.2.114. Frame change of vector-valued currents respects type and commutes with ∂̄ -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction

abbrev DistributionColumn {n : ℕ} (Ω : Opens (H n)) (r : ℕ) :=
  Fin r → Field (Current Ω) n

def dbarColumn {n : ℕ} {Ω : Opens (H n)} (v : DistributionColumn Ω r) :
    DistributionColumn Ω r := fun i ↦ onCurrents Ω .anti (v i)

namespace Display

variable (a b c : P.Display)

def transformCurrent (h : a.base ≤ b.base) :
    DistributionColumn b.domain r →ₗ[ℂ] DistributionColumn a.domain r where
  toFun S i := ∑ j,currentField (a.entries b h i j) (a.pullDistribution b h (S j))
  map_add' S T := by
    funext i
    simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' z S := by
    funext i
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]

theorem transformCurrent_apply (h : a.base ≤ b.base) (S : DistributionColumn b.domain r)
    (i : Fin r) : a.transformCurrent b h S i =
      ∑ j,currentField (a.entries b h i j) (a.pullDistribution b h (S j)) := rfl

theorem transformCurrent_action (h : a.base ≤ b.base) (S : DistributionColumn b.domain r)
    (i : Fin r) (η : Field (Test a.domain) a.dim) :
    action a.domain (a.transformCurrent b h S i) η =
      ∑ j,action b.domain (S j) (a.send b h i j η) := by
  simp only [transformCurrent_apply,map_sum,LinearMap.sum_apply,send_action]

theorem transformCurrent_degree (h : a.base ≤ b.base) {S : DistributionColumn b.domain r}
    (hs : ∀ i,S i ∈ forms (Current b.domain) b.dim p q) (i : Fin r) :
    a.transformCurrent b h S i ∈ forms (Current a.domain) a.dim p q := by
  rw [transformCurrent_apply]
  exact Submodule.sum_mem _ fun j _ ↦ currentField_type (a.entries b h i j) (a.pullDistribution_type b h (hs j))

theorem transformCurrent_anti (h : a.base ≤ b.base) (S : DistributionColumn b.domain r) :
    dbarColumn (a.transformCurrent b h S) = a.transformCurrent b h (dbarColumn S) := by
  funext i
  simp only [dbarColumn,transformCurrent_apply,map_sum,currentField_commutes (a.hol_entries b h _ _),
    pullDistribution_dbar]

end Display

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
