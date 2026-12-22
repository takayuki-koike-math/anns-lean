module

public import ANNSUedaBridge.CompletedRestriction

/-! # ANNS IV.2.28. The scalar actions from the ring sheaves on the analytic, completed and jet groups. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem

def seriesAction (C : Set X) :
    Coeff.Scalar (E := fun p : C => Series p) (completed C) where
  value p := RingHom.pi (fun n => (jetAction C n).value p)
  regular z {U} {a} h := by
    refine ⟨fun n => (jetAction C n).regular z (h.1 n),?_⟩
    intro p m n l
    change pointTruncate C l p.val ((jetAction C n).value p.val z * a p n) =
      (jetAction C m).value p.val z * a p m
    rw [map_mul]
    exact congrArg ((jetAction C m).value p.val z * ·) (h.2 p m n l)

scoped instance series_module (C : Set X) : Module ℂ (completed C).HOne :=
  (seriesAction C).module

def linearCoefficient (C : Set X) (n : ℕ) : (completed C).HOne →ₗ[ℂ] (jets C n).HOne where
  toFun := coefficient C n
  map_add' := map_add _
  map_smul' := Coeff.Scalar.natural (seriesAction C) (jetAction C n)
    (atOrder n) (regular_atOrder n) (fun _ _ _ => rfl)

def linearRho (C : Set X) : (convergent C).HOne →ₗ[ℂ] (completed C).HOne where
  toFun := rhoHat C
  map_add' := map_add _
  map_smul' := Coeff.Scalar.natural (holAction C) (seriesAction C)
    expand regular_expand (fun p z a => funext fun n =>
      map_mul (FormalCoefficient.quotient p n) (AnalyticGerm.constant p.val z) a)

theorem linearRho_coordinates (u : (convergent C).HOne) (n : ℕ) :
    linearCoefficient C n (linearRho C u) = linearRestriction C n u :=
  coefficient_rhoHat u n

end JetSystem
end
end ANNS.ChapterIV.JetTopology
