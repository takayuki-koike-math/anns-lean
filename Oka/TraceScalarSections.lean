module

public import Oka.CompactTraceExtension
public import Oka.ClosedSupportLinear

/-! A section of the structure sheaf on a neighbourhood acts on ambient sections restricted to a subspace. -/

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

theorem smaller (U : Opens X) (i : Z ⊆ D) :
    tr Z U ≤ tr Z (U ⊓ D) := fun z hz => ⟨hz,i z.property⟩

def multiply (M : SheafOfModules.{0} R) (a : Coeff R D) (U : Opens X) :
    Sec M U →+ Sec M (U ⊓ D) where
  toFun s := ρ R (inf_le_right (a := U)) a • rst M (inf_le_left (b := D)) s
  map_zero' := by rw [rst_zero,smul_zero]
  map_add' s t := by
    have e : rst M (inf_le_left (b := D)) (s+t) =
        rst M inf_le_left s + rst M inf_le_left t := map_add _ _ _
    rw [e,smul_add]

def onOpen (U : Opens X) : Sec M U →+ ASec (CompactTrace.inv Z (under M)) (tr Z U) :=
  (Cartan.rr (CompactTrace.inv Z (under M)) (smaller U i)).comp ((onSec Z (under M) (U ⊓ D)).comp (multiply M a U))

theorem onOpen_eq (j : V ≤ U) (k : V ≤ D) (l : tr Z U ≤ tr Z V)
    (s : Sec M U) :
    onOpen M i a U s =
      rr _ l (onSec Z (under M) V (ρ R k a • rst M j s)) := by
  let F := CompactTrace.inv Z (under M)
  let t : Sec M (U ⊓ D) := ρ R (inf_le_right (a := U)) a • rst M (inf_le_left (b := D)) s
  have eq : onSec Z (under M) V (ρ R k a • rst M j s) =
      rr F (tr_mono Z (le_inf j k)) (onSec Z (under M) (U ⊓ D) t) := by
    refine Eq.trans ?_ (onSec_res Z (under M) (le_inf j k) t)
    exact congrArg (onSec Z (under M) V)
      (show (ρ R k a • rst M j s : Sec M V) = rst M (le_inf j k) t by
        dsimp only [t]
        rw [rst_smul,Transfer.rr,rst_rst])
  rw [eq,rr_rr]
  rfl

theorem onOpen_small (k : U ≤ D) (s : Sec M U) :
    onOpen M i a U s = onSec Z (under M) U (ρ R k a • s) := by
  rw [onOpen_eq M i a le_rfl k le_rfl,rst_id,rr_id]

theorem onOpen_res (j : V ≤ U) (s : Sec M U) :
    onOpen M i a V (rst M j s) = rr _ (tr_mono Z j) (onOpen M i a U s) := by
  let F := CompactTrace.inv Z (under M)
  have k : V ⊓ D ≤ U ⊓ D := inf_le_inf j le_rfl
  let t : Sec M (U ⊓ D) := ρ R (inf_le_right (a := U)) a • rst M (inf_le_left (b := D)) s
  have eq : rst M k t = ρ R (inf_le_right (a := V)) a • rst M (inf_le_left (b := D)) (rst M j s) := by
    dsimp only [t]
    rw [rst_smul,Transfer.rr,rst_rst,rst_rst]
  change rr F (smaller V i)
      (onSec Z (under M) (V ⊓ D) (ρ R (inf_le_right (a := V)) a • rst M (inf_le_left (b := D)) (rst M j s))) =
    rr F _ (rr F (smaller U i) (onSec Z (under M) _ t))
  erw [← eq,onSec_res,rr_rr,rr_rr]
end Oka.Grauert.TraceScalar
