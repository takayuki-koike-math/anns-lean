module

public import ANNSUedaBridge.LayerSectionsFinite

/-! # ANNS IV.6.13. Exactness of linear H¹ maps for successive infinitesimal neighborhoods. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer
namespace Center.Layer
set_option maxHeartbeats 240000
set_option Elab.async false
variable {J : Type} {Ω : Set X} {U V W : Opens C} {n : ℕ} {p : C}


open Opposite Oka.Grauert
attribute [local instance] module

open Oka.Grauert.Serre
open Logarithmic
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext

def cutMap (n : ℕ) (p : C) : R p (n+1) →+ R p n := (lower p n).toAddMonoidHom

theorem cut_regular (n : ℕ) {b : ∀ p : U,R p.val (n+1)} (h : (jets C (n+1)).pred b) :
    (jets C n).pred (U := U) (fun p => cutMap n p.val (b p)) :=
  (truncate C (Nat.le_succ n) U ⟨b,h⟩).property

theorem local_lift (C : Set X) (n : ℕ) :
    Coeff.LocalLift (jets C (n+1)) (jets C n) (cutMap n) := by
  intro V a q
  obtain ⟨W,hq,j,b,hb⟩ := lift_jets C n a q
  exact ⟨W,hq,j,⟨fun q : W => projection (n+1) q.val (b.val q),projects (n+1) b.property⟩,fun q => hb q⟩

theorem include_regular (n : ℕ) {b : ∀ p : U,R p.val (n+1)} (h : (degree C n).pred b) :
    (jets C (n+1)).pred b := h.1

def includeLinear (C : Set X) (n : ℕ) : (degree C n).HOne →ₗ[ℂ] (jets C (n+1)).HOne where
  toFun := Coeff.inclusion (P := jets C (n+1)) (R := degree C n) (include_regular n)
  map_add' := map_add _
  map_smul' := Coeff.Scalar.natural (scalarAction C n) (jetAction C (n+1))
    (fun _ => AddMonoidHom.id _) (include_regular n) (fun _ _ _ => rfl)

def cutLinear (C : Set X) (n : ℕ) : (jets C (n+1)).HOne →ₗ[ℂ] (jets C n).HOne where
  toFun := (jets C (n+1)).induce (jets C n) (cutMap n) (cut_regular n)
  map_add' := map_add _
  map_smul' := Coeff.Scalar.natural (jetAction C (n+1)) (jetAction C n)
    (cutMap n) (cut_regular n) (fun p _ _ => map_mul (lower p n) _ _)

theorem range_eq_ker (C : Set X) (n : ℕ) : LinearMap.range (includeLinear C n) =
    LinearMap.ker (cutLinear C n) := by
  apply SetLike.ext
  intro x
  exact (Coeff.zero_iff_lift (P := jets C (n+1)) (Q := jets C n) (R := degree C n)
    (cutMap n) (cut_regular n) (include_regular n) (by intros; rfl) (local_lift C n) x).symm

end Center.Layer

end
end ANNS.ChapterIV.SmoothCurve
