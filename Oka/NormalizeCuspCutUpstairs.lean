module

public import Oka.NormalizeCuspCutSpace

/-! The pullback of normalization to the transverse cut is a single dual-number point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize.Cuspidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Second FiniteMap AnalyticSpace
attribute [local instance] branchLC
local notation "R" => baseStalk target origin
local notation "S" => imageStalk target origin
local notation "ι" => algebraMap R S

def branchPoint : Points target origin := ⟨lift recognized.target origin,base_lift recognized.target _⟩

theorem atBranch_injective : Function.Injective (atBranch recognized.target branchPoint) := by
  intro x y t
  apply atBranch_ext recognized.target
  intro w
  rw [(one_branch origin).elim w branchPoint]
  exact t

theorem branch_mem : branchPoint.val ∈ pull.locus := by
  rw [ClosedIdeal.inverse_locus,Set.mem_preimage,cut_locus]
  exact branchPoint.property

def upstairs : pull.space := (⟨branchPoint.val,branch_mem⟩ : pull.locus)

theorem upstairs_single : Subsingleton pull.space := by
  have e (x : pull.space) : x = upstairs := by
    have h : x.val ∈ (cut.inverse normalizationMap).locus := x.property
    have t : normalizationMap.base x.val ∈ cut.locus := (cut.inverse_locus normalizationMap).le h
    let w : Points target origin := ⟨x.val,cut_locus.le t⟩
    exact Subtype.ext (congrArg (fun u : Points target origin => u.val) ((one_branch origin).elim w branchPoint))
  exact ⟨fun x y => (e x).trans (e y).symm⟩

theorem upstairs_base : projection.base upstairs = center := cut_single.elim _ _

def fromImage : S →+* pull.space.LocalRing upstairs :=
  (pull.inclusion.stalkMap upstairs).comp (atBranch recognized.target branchPoint).toRingHom

theorem fromImage_onto : Function.Surjective fromImage :=
  (pull.immersion.onto upstairs).comp (atBranch_onto recognized.target branchPoint)

theorem upper_kernel : RingHom.ker (pull.inclusion.stalkMap upstairs) =
    Ideal.span {branchMap branchPoint equation} := by
  have p : normalizationMap.base (pull.inclusion.base upstairs) = cut.inclusion.base center :=
    branchPoint.property
  rw [ProperImage.quotient_kernel cartesian cut.immersion upstairs upstairs_base p,center_kernel]
  change Ideal.map (normalizationMap.atPoint branchPoint.val branchPoint.property)
    (Ideal.span {equation}) = _
  rw [Normalization.at_branch recognized.target branchPoint,Ideal.map_span,Set.image_singleton]
  rfl

theorem fromImage_kernel : RingHom.ker fromImage = Conductor.upper R S := by
  let f := (atBranch recognized.target branchPoint).toRingHom
  have k : Function.Bijective f :=
    ⟨atBranch_injective,atBranch_onto recognized.target branchPoint⟩
  have t : f (ι equation) = branchMap branchPoint equation :=
    atBranch_scalar recognized.target branchPoint equation
  change (RingHom.ker (pull.inclusion.stalkMap upstairs)).comap f = _
  rw [upper_kernel,equation_principal,← t]
  have e := Ideal.comap_map_of_bijective f k (I := Ideal.span {ι equation})
  rw [Ideal.map_span,Set.image_singleton] at e
  exact e

def upstairsEquiv : pull.space.LocalRing upstairs ≃+* DualNumber ℂ :=
  SameKernel.equiv fromImage transverse.jet fromImage_onto transverse.surjective
    (fromImage_kernel.trans transverse.kernel.symm)

theorem upstairs_value (x : S) : upstairsEquiv (fromImage x) = transverse.jet x :=
  SameKernel.apply _ _ _ _ _ _
end Oka.Grauert.Normalize.Cuspidal
