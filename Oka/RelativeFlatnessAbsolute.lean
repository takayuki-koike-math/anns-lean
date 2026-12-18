module

public import Oka.RelativeFlatnessProper
public import Oka.FibreDimensionMeagreLocal

/-! Absolute orders and codimension of the nonfree locus on a regular Stein source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt
variable {r : ℕ} {s : Fin r → Y.A.Global}

theorem module_point (p : X ⟶ pt) (M : SheafOfModules.{0} X.R) (x : X) :
    FlatOver p.lift M X.scalars x := by
  have h := IsLocalRing.isField_iff_maximalIdeal_eq.mpr (point_maximal (p.base x))
  let _ : Field (pt.LocalRing (p.base x)) := h.toField
  unfold FlatOver
  dsimp only
  infer_instance

theorem point_fibre (p : X ⟶ pt) (x : X) : fibreSet p x = univ :=
  eq_univ_of_forall fun _ => Subsingleton.elim _ _

theorem order_dimension (H : IsStein X.A) (m : Coherent X.R M)
    (a : HasParameters (X.LocalRing x) d) (h : k ≤ d)
    (u : orderAt (toPoint X) M k x) (v : x ∈ nonfree M) :
    localDim X.A (nonfree M) x < ↑(d-k) := by
  obtain ⟨I,i,t,b⟩ := cover H m x
  have z := ((order_step m H (to_point (toPoint X) x a) h t b.self_of_nhds).mp u).2
  apply lt_of_not_ge
  intro e
  exact z ⟨v,by rw [point_fibre,inter_univ]; exact e⟩
end Oka.Grauert.AnalyticSpace.RelativeFlatness
