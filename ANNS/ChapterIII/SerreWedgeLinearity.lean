module

public import ANNS.ChapterIII.SerreIntegration

/-! # ANNS III.2.121. Bilinearity in both factors before integration -/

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

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace Partners
variable (B : Partners P Q)

open Hodge Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open MeasureTheory HodgeVolume
variable {b : A.Pure n} (g : Fundamental.Metric b)
variable {k l : ℕ} {K : Set X}

variable (w : Q.Form U k l) (v : P.Form U p q)

theorem density_add_left (w' : Q.Form U k l) (x : X) (hx : x ∈ U) :
    Hodge.value g (B.wedge (w + w') v) x =
      Hodge.value g (B.wedge w v) x +
      Hodge.value g (B.wedge w' v) x := by
  obtain ⟨a,h⟩ := Hodge.inside P hx
  simp only [Hodge.value_eq g _ a h,localDensity,quotient,wedge,localWedge,
    Submodule.coe_add,Pi.add_apply,add_mul,Finset.sum_add_distrib,map_add,add_div]

theorem density_smul_left (c : ℂ) (x : X) (hx : x ∈ U) :
    Hodge.value g (B.wedge (c • w) v) x =
      c * Hodge.value g (B.wedge w v) x := by
  obtain ⟨a,h⟩ := Hodge.inside P hx
  simp only [Hodge.value_eq g _ a h,localDensity,quotient,wedge,localWedge,
    Submodule.coe_smul,Pi.smul_apply,smul_mul_assoc,← Finset.smul_sum,map_smul,
    smul_eq_mul,mul_div_assoc]

theorem density_add_right (v' : P.Form U p q) (x : X) (hx : x ∈ U) :
    Hodge.value g (B.wedge w (v + v')) x =
      Hodge.value g (B.wedge w v) x +
      Hodge.value g (B.wedge w v') x := by
  obtain ⟨a,h⟩ := Hodge.inside P hx
  simp only [Hodge.value_eq g _ a h,localDensity,quotient,wedge,localWedge,
    Submodule.coe_add,Pi.add_apply,mul_add,Finset.sum_add_distrib,map_add,add_div]

theorem density_smul_right (c : ℂ) (x : X) (hx : x ∈ U) :
    Hodge.value g (B.wedge w (c • v)) x =
      c * Hodge.value g (B.wedge w v) x := by
  obtain ⟨a,h⟩ := Hodge.inside P hx
  simp only [Hodge.value_eq g _ a h,localDensity,quotient,wedge,localWedge,
    Submodule.coe_smul,Pi.smul_apply,mul_smul_comm,← Finset.smul_sum,map_smul,
    smul_eq_mul,mul_div_assoc]


end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
