module

public import ANNS.ChapterIII.SerreContraction
public import ANNS.ChapterIII.HodgeStokes

/-! # ANNS III.2.121. Exchanging the two factors with the bidegree sign -/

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

theorem flip_column (a : P.Inside U) :
    v.val (B.flip.inside (B.inside a)) = v.val a := by
  let make (F : P.Frame a.val.T) : P.Inside U :=
    ⟨⟨a.val.chart,a.val.admitted,a.val.T,F,a.val.base,a.val.source,a.val.valid⟩,a.property⟩
  exact congrArg (fun F ↦ (show Column a.val.domain r from v.val (make F)))
    (B.flip_frame a.val.frame)

theorem wedge_flip (a : P.Inside U) :
    (B.flip.wedge v w).val (B.inside a) = (-1:ℂ)^((k+l)*(p+q)) • (B.wedge w v).val a := by
  change (∑ i, (show Local a.val.domain from v.val (B.flip.inside (B.inside a)) i) *
    (show Local a.val.domain from w.val (B.inside a) i)) =
    ((-1 : ℂ)^((k+l)*(p+q))) • ∑ i, (show Local a.val.domain from w.val (B.inside a) i) * v.val a i
  rw [B.flip_column,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ wedge_comm (v.property.2 _ a.property i)
    (w.property.2 _ (B.inside a).property i)

theorem density_flip (x : X) (hu : x ∈ U) :
    Hodge.value g (B.flip.wedge v w) x =
      (-1:ℂ)^((k+l)*(p+q)) * Hodge.value g (B.wedge w v) x := by
  obtain ⟨a,hx⟩ := Hodge.inside P hu
  rw [Hodge.value_eq g _ (B.inside a) hx,Hodge.value_eq g _ a hx,
    localDensity,localDensity,B.wedge_flip,map_smul,quotient,quotient,map_smul,
    smul_eq_mul,mul_div_assoc]
  rfl

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
