module

public import Oka.TraceScalarAdjunction

/-! Locality, calculation on the whole trace and naturality in the coefficients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceScalar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan CompactTrace
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W D : Opens X} {Z : Set X}
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (i : Z ⊆ D) (a : Coeff R D)

variable {F : AbSheaf X} {L : AbSheaf Z}

include i in
theorem ext_near {v w : CompactTrace.inv Z F ⟶ L}
    (h : ∀ (U : Opens X), U ≤ D → ∀ s : ASec F U,
      aa v (tr Z U) (onSec Z F U s) = aa w (tr Z U) (onSec Z F U s)) :
    v = w := by
  apply hom_ext
  intro U s
  have t := h (U ⊓ D) inf_le_right (rr F inf_le_left s)
  have e := congrArg (rr L (smaller U i)) t
  rw [rr_aa,rr_aa,onSec_res,rr_rr,rr_id] at e
  exact e

theorem restrict (k : U ≤ D) (l : Z ⊆ U) :
    actionOn M l (ρ R k a) = actionOn M i a := by
  apply ext_near l
  intro V j s
  rw [apply_small M _ _ j,apply_small M _ _ (j.trans k),Transfer.rr]

theorem congr {D' : Opens X} (i' : Z ⊆ D') (a' : Coeff R D') (j : Z ⊆ U)
    (k : U ≤ D) (l : U ≤ D') (e : ρ R k a = ρ R l a') :
    actionOn M i a = actionOn M i' a' := by
  rw [← restrict M i a k j,← restrict M i' a' l j,e]

theorem apply_top (j : V ≤ D) (k : Z ⊆ V) (s : Sec M V) :
    aa (actionOn M i a) ⊤ (restrictTop Z (under M) V k s) =
      restrictTop Z (under M) V k (ρ R j a • s) := by
  rw [restrictTop,AddMonoidHom.comp_apply,← rr_aa,apply_small M i a j,AddMonoidHom.comp_apply]

variable {M}

abbrev coefficientMap (Z : Set X) (v : M ⟶ N) :=
  CompactTrace.map Z ((SheafOfModules.toSheaf R).map v)

theorem natural (v : M ⟶ N) :
    actionOn M i a ≫ coefficientMap Z v =
      coefficientMap Z v ≫ actionOn N i a := by
  apply ext_near i
  intro U j s
  change aa (coefficientMap Z v) _ (aa (actionOn M i a) _ (onSec _ _ _ s)) =
    aa (actionOn N i a) _ (aa (coefficientMap Z v) _ (onSec _ _ _ s))
  have e (s : Sec M U) : aa (coefficientMap Z v) _ (onSec Z (under M) U s) =
      onSec Z (under N) U (action v U s) :=
    (onSec_natural Z ((SheafOfModules.toSheaf R).map v) U s).symm
  rw [apply_small M i a j,e,e,apply_small N i a j,map_smul]
end Oka.Grauert.TraceScalar
