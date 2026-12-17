module

public import ANNS.ChapterIII.PullCoordinates
public import ANNS.ChapterII.CechBaseSections

/-! # ANNS III.2.22. Smoothness of the intrinsic pullback in all coordinate displays -/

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

variable {X Y : TopCat.{0}}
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

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

variable {B : Atlas Y} {W : Y → Type} [∀ y, AddCommGroup (W y)] [∀ y, Module ℂ (W y)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation B W s)
    {F : Y ⟶ X} (hF : B.Regular A F) {y : Y}

namespace PullForms

open Comparison.BaseMap

variable {P Q} (v : P.RealForms U k)

theorem inside_of_mem (P : Presentation A V r) (hx : x ∈ U) :
    ∃ b : P.Inside U, x ∈ b.val.base := by
  obtain ⟨b,hb⟩ := P.displays_cover x
  exact ⟨⟨b.cut U,b.cut_in U⟩,hb,hx⟩

theorem cut_maps (F : Y ⟶ X) (a : Q.Display) (b : P.Inside U) :
    MapsTo F (a.cut (pre F b.val.base)).base b.val.base := fun _ h ↦ h.2

include hF in
theorem isField (Q : Presentation B W s) : Q.IsRealField (pre F U) k (values v Q F) where
  pure a y ha hy := by
    obtain ⟨b,hb⟩ := inside_of_mem P (show F y ∈ U from hy)
    let c := a.cut (pre F b.val.base)
    have hc : y ∈ c.base := ⟨ha,hb⟩
    rw [← smaller v F a (pre F b.val.base),← expression_val hF v c b (cut_maps F a b) hc]
    exact pure_of_total (expression_degree _ _ _ _ _) (c.to_domain hc)
  bar a y ha hy := by
    obtain ⟨b,hb⟩ := inside_of_mem P (show F y ∈ U from hy)
    let c := a.cut (pre F b.val.base)
    have hc : y ∈ c.base := ⟨ha,hb⟩
    rw [← smaller v F a (pre F b.val.base),← expression_val hF v c b (cut_maps F a b) hc]
    exact (evaluate_bar _ (expression hF v c b (cut_maps F a b))).symm.trans
      (congrArg _ (expression_real _ _ _ _ _))
  coords a c e _ ha _ := values_change hF v a c e ha
  smooth a z hz hy := by
    obtain ⟨b,hb⟩ := inside_of_mem P (show F (a.e.symm z) ∈ U from hy)
    let c := a.cut (pre F b.val.base)
    have hc : z ∈ c.domain := ⟨hz.1,a.from_domain hz,hb⟩
    refine ⟨c.domain,expression hF v c b (cut_maps F a b),hc,?_⟩
    filter_upwards [c.domain.isOpen.eventually_mem hc] with w hw
    exact (expression_coord hF v c b (cut_maps F a b) hw).symm

end PullForms


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
