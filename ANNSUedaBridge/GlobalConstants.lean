module

public import ANNSUedaBridge.GlobalPrinciple

/-! # ANNS IV.3.2 and IV.3.7, degree zero. The constant functions embed as global analytic germs -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
open JetSystem
open scoped ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
namespace GlobalSections

open Line.GlobalJet
variable (C)


def constants : ℂ →ₗ[ℂ] Along C where
  toFun c := GlobalSections.ofOpen (C:=C) (D:=⊤) (fun _ _ => trivial) (fun _ => c)
    contMDiffOn_const
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem constant_at (c : ℂ) (y : C) :
    (GlobalSections.atPoint y (constants C c)).val = ↑(fun _ : X => c) := rfl

theorem constants_injective (h : C.Nonempty) : Injective (constants C) := by
  obtain ⟨x,hx⟩ := h
  let y : C := ⟨x,hx⟩
  intro a b e
  have q := congrArg (fun f => (GlobalSections.atPoint y f).val) e
  change (GlobalSections.atPoint y (constants C a)).val =
    (GlobalSections.atPoint y (constants C b)).val at q
  rw [constant_at,constant_at] at q
  have r := Filter.Germ.coe_eq.mp q
  rw [nhdsSet_singleton] at r
  exact r.eq_of_nhds

end GlobalSections
end
end ANNS.ChapterIV.JetTopology
