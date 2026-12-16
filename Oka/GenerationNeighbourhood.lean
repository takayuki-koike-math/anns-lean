module

public import Oka.GenerationLift

/-! A solution around the nonisolated part of a fibre can be supplemented on the finitely many remaining points. No analytic assumptions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs Thickening
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable {M N : SheafOfModules.{0} R}
variable {x y : X} {Z K L : Set X} {E : Set Y} {V W : Opens Y} {U P Q : Opens X}
variable {I : Type}

variable {p : Y} (hf : ProperSupport f M) (e : M ⟶ N)
variable (sep : Disjoint (moduleSupport N) (exceptional f (moduleSupport M)))
variable [T2Space X] [NormalSpace X]
variable (s : Sec N ⊤)

def Near (a : M ⟶ N) (t : Sec N ⊤) (K : Set X) : Prop :=
  ∃ U : Opens X, K ⊆ U ∧ ∃ r : Sec M U, action a U r = rst N le_top t

omit [T2Space X] [NormalSpace X] in
theorem near_mono {t : Sec N ⊤} (h : Near e t K) (i : L ⊆ K) : Near e t L := by
  obtain ⟨W,hW,r,hr⟩ := h
  exact ⟨W,i.trans hW,r,hr⟩

omit [T2Space X] [NormalSpace X] in
theorem combine {t : Sec N ⊤} (d : Disjoint (U : Set X) (P : Set X))
    {r : Sec M U} (hr : action e U r = rst N le_top t)
    {z : Sec M P} (hz : action e P z = rst N le_top t) :
    ∃ w : Sec M (U ⊔ P), action e _ w = rst N le_top t := by
  obtain ⟨w,h,k⟩ := glue_two (U := U) (W := P) (under M) r z
    (empty_eq M (D := U ⊓ P) (fun _ i => disjoint_left.mp d i.1 i.2) _ _)
  change rst M le_sup_left w = r at h
  change rst M le_sup_right w = z at k
  refine ⟨w,?_⟩
  apply Cartan.eq_two (under N)
  · change rst N le_sup_left (action e _ w) = rst N le_sup_left (rst N le_top t)
    rw [← action_res,h,hr,rst_rst]
  · change rst N le_sup_right (action e _ w) = rst N le_sup_right (rst N le_top t)
    rw [← action_res,k,hz,rst_rst]

variable [Epi e]
include hf in
theorem supplement (h : Near e s (exceptional f (moduleSupport M) ∩ Fiber f p)) :
    Near e s (moduleSupport M ∩ Fiber f p) := by
  obtain ⟨U,hu,t,ht⟩ := h
  let F := moduleSupport M ∩ Fiber f p
  let L := F \ U
  have d : Disjoint L (exceptional f (moduleSupport M)) :=
    disjoint_left.mpr fun _ hx k => hx.2 (hu ⟨k,hx.1.2⟩)
  have hl : L.Finite := ((hf.compact (isCompact_singleton (x := p))).diff U.isOpen).finite
    (discrete d (show L ⊆ moduleSupport M ∩ Fiber f p from sdiff_subset))
  obtain ⟨V,i,hv,r,hr⟩ := Relative.lift_near_set e inferInstance s hl (fun _ _ => trivial)
  obtain ⟨P,Q,hp,hq,l,m,z⟩ := normal_separation hl.isClosed isClosed_closure
    (off_rest d (show L ⊆ Fiber f p from sdiff_subset.trans inter_subset_right))
  let B : Opens X := ⟨P,hp⟩ ⊓ V
  let C : Opens X := ⟨Q,hq⟩ ⊓ U
  have he : Disjoint (B : Set X) (C : Set X) :=
    z.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
  have hB : action e B (rst M inf_le_right r) = rst N le_top s := by
    rw [action_res,hr,rst_rst]
  have hC : action e C (rst M inf_le_right t) = rst N le_top s := by
    rw [action_res,ht,rst_rst]
  refine ⟨B ⊔ C,?_,combine e he hB hC⟩
  intro x hx
  by_cases j : x ∈ U
  · exact Or.inr ⟨m (subset_closure ⟨hx,fun k => k.2 j⟩),j⟩
  · exact Or.inl ⟨l ⟨hx,j⟩,hv ⟨hx,j⟩⟩
end Oka.Grauert.Generation
