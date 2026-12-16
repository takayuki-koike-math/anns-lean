module

public import Oka.GenerationExtension
public import Oka.ParameterCoherence
public import Oka.ProperSupportLift

/-! The support of a quotient avoiding the exceptional locus meets each fibre in a clopen finite subset of the original supported fibre. -/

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

theorem discrete (h : Disjoint K (exceptional f Z)) (i : K ⊆ Z ∩ Fiber f p) :
    _root_.IsDiscrete K := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  have hu : x ∉ closure ((Z ∩ Fiber f p) \ {x}) := by
    rw [← show f x = p from (i hx).2]
    exact disjoint_left.mp h hx
  refine ⟨_,isClosed_closure.isOpen_compl,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hu,hx⟩)⟩
  exact fun y hy => Classical.byContradiction fun hn => hy.1 (subset_closure ⟨i hy.2,hn⟩)

include hf sep e in
theorem finite [T2Space Y] [LocallyCompactSpace Y] (p : Y) :
    (moduleSupport N ∩ Fiber f p).Finite :=
  ((hf.mono (Parameter.epi_support M e)).compact (isCompact_singleton (x := p))).finite
    (discrete (sep.mono_left inter_subset_left)
      (inter_subset_inter_left _ (Parameter.epi_support M e)))

end Oka.Grauert.Generation
