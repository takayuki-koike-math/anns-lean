module

public import Oka.GodementExact
public import Oka.ProperBaseUnique
public import Oka.ClosedSupportLinear

/-! The inverse image on any subspace vanishes away from the trace of the original support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (M : SheafOfModules.{0} R)

abbrev part (Z : Set X) (M : SheafOfModules.{0} R) : Set Z :=
  Subtype.val ⁻¹' moduleSupport M

theorem part_closed (Z : Set X) : IsClosed (part Z M) :=
  (support_closed M).preimage continuous_subtypeVal

theorem supported (Z : Set X) :
    ClosedSupport.Supported (CompactTrace.incl (part Z M)) (CompactTrace.inv Z (under M)) := by
  intro W e s
  have l (x : W) : ∃ D : Opens Z, x.val ∈ D ∧ ∃ i : D ≤ W,
      rr (CompactTrace.inv Z (under M)) i s = 0 := by
    obtain ⟨U,hx,i,t,r⟩ := CompactTrace.local_lift s x x.property
    have off : x.val.val ∈ offSupport M := fun a => e ⟨x.val,a⟩ x.property
    have j : U ⊓ offSupport M ≤ U := inf_le_left
    have d : rr (under M) j t = 0 := zero_off M inf_le_right _
    refine ⟨CompactTrace.tr Z (U ⊓ offSupport M),⟨hx,off⟩,
      (CompactTrace.tr_mono Z j).trans i,?_⟩
    rw [← rr_rr _ (CompactTrace.tr_mono Z j) i,← r,← CompactTrace.onSec_res Z (under M) j,d,map_zero]
  choose D hx i t using l
  apply rr_eq (CompactTrace.inv Z (under M)) D i (fun x h => ⟨⟨x,h⟩,hx _⟩)
  intro x
  rw [t,map_zero]

theorem determine (Z : Set X) {U : Opens Z} (h : part Z M ⊆ U)
    (s t : ASec (CompactTrace.inv Z (under M)) ⊤)
    (e : rr _ (le_top : U ≤ ⊤) s = rr _ le_top t) : s = t := by
  let F := CompactTrace.inv Z (under M)
  let V := CompactTrace.tr Z (offSupport M)
  have c : U ⊔ V = ⊤ := top_unique fun z _ =>
    or_iff_not_imp_right.mpr fun hx => h (not_not.mp hx)
  have a := supported M Z V (fun x hx => hx x.property)
  have r : rr F (le_top : U ⊔ V ≤ ⊤) s = rr F le_top t := by
    apply eq_two
    · rw [rr_rr,rr_rr]; exact e
    · exact (a _).trans (a _).symm
  rw [c] at r
  exact (rr_id F s).symm.trans (r.trans (rr_id F t))
end Oka.Grauert.SupportTrace
