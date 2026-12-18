module

public import ANNS.ChapterIII.DomainFunctions
public import ANNS.ChapterIII.ModelTaylor
public import ANNS.ChapterIII.HolomorphicDimension

/-! # ANNS III.2.52. The differential on an ambient analytic stalk -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Jacobian

open IsLocalRing Dimension
open scoped ENat

variable {p : D} {S : Set D} {W : Opens D} {r d : ℕ}

def differential (p : D) (z : LocalRing (model D) p) : H n →L[ℂ] ℂ :=
  fderiv ℂ (Oka.exists_germAt_representative (center p z) p.val).choose p.val

theorem differential_eq (z : LocalRing (model D) p) {f : H n → ℂ} (hf : AnalyticAt ℂ f p.val)
    (he : Oka.germAt f p.val hf = center p z) :
    differential p z = fderiv ℂ f p.val := by
  let e := Oka.exists_germAt_representative (center p z) p.val
  have eq := (Oka.germAt_eq_iff e.choose_spec.choose hf).mp (e.choose_spec.choose_spec.trans he.symm)
  exact eq.fderiv_eq

theorem differential_section (hp : p ∈ W) (s : Sections (model D).space W) :
    differential p (germAt (model D) hp s) = fderiv ℂ (Euclidean.extend W s) p.val :=
  differential_eq _ (Euclidean.analytic hp s) (Euclidean.atPoint hp s).symm

theorem differential_parameter (p : D) (i : Fin n) (v : H n) :
    differential p (parameter p i) v = v i := by
  let f : H n → ℂ := fun z ↦ z i - p.val i
  have hf : AnalyticAt ℂ f p.val :=
    (Oka.Grauert.Coordinate.analytic_coord i p.val).sub analyticAt_const
  have he : Oka.germAt f p.val hf = center p (parameter p i) := by
    rw [center_parameter]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z ↦ by
      change (z i + p.val i) - p.val i = (z - 0) i
      rw [add_sub_cancel_right,sub_zero]
  rw [differential_eq _ hf he]
  have hd : HasFDerivAt f (ContinuousLinearMap.proj i : H n →L[ℂ] ℂ) p.val :=
    (ContinuousLinearMap.proj i : H n →L[ℂ] ℂ).hasFDerivAt.sub_const _
  rw [hd.fderiv]
  rfl

end Jacobian

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
