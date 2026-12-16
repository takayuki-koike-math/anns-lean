module

public import Oka.GenerationNeighbourhood
public import Oka.GenerationObstruction
public import Oka.GenerationQuotient

/-! Over a Stein base, lifting a global quotient section is equivalent to lifting on a neighbourhood of the nonisolated part of each supported fibre. -/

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

variable {p : Y} (hf : ProperSupport f M) (e : M ⟶ N) [Epi e]
variable (sep : Disjoint (moduleSupport N) (exceptional f (moduleSupport M)))
variable [T2Space X] [NormalSpace X]
variable (s : Sec N ⊤)

omit [T2Space X] [NormalSpace X] in
include hf in
theorem from_fibre (h : Near e s (moduleSupport M ∩ Fiber f p)) :
    ∃ (V : Opens Y), p ∈ V ∧ ∃ t : Sec M (pre f V), action e _ t = rst N le_top s := by
  obtain ⟨U,hu,r,hr⟩ := h
  obtain ⟨V,hv,k⟩ := hf.neighbourhood (y := p) U (fun x hx he => hu ⟨hx,he⟩)
  obtain ⟨t,ht⟩ := agreement r k
  refine ⟨V,hv,t,?_⟩
  have d : Carries N (pre f V) U :=
    fun x hx hn => k x hx (Parameter.epi_support M e hn)
  apply d.restrict.sec_injective inf_le_left
  rw [← action_res,ht,action_res,hr,rst_rst,rst_rst]

include hf in
theorem local_iff :
    lifts ((direct σ).map e) ((upstairs σ N ⊤).symm s) ↔
      ∀ p, Near e s (exceptional f (moduleSupport M) ∩ Fiber f p) := by
  constructor
  · intro h p
    obtain ⟨V,i,hv,t,ht⟩ := h p trivial
    refine ⟨pre f V,?_,upstairs σ M V t,ht⟩
    intro x hx
    change f x ∈ V
    rwa [show f x = p from hx.2]
  · intro h p _
    obtain ⟨V,hv,t,ht⟩ := from_fibre hf e s (supplement hf e s (h p))
    exact ⟨V,le_top,hv,(upstairs σ M V).symm t,ht⟩
end Oka.Grauert.Generation
