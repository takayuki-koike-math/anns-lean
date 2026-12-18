module

public import Oka.SmoothLocusCriterion
public import Oka.AnalyticDimensionMaximalAt
public import Oka.AnalyticDimensionOpenGerm
public import Oka.AnalyticSetsDense

/-! At a smooth point of the reduction all through-components have the ambient dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SmoothLocus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Normalize
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {x : X} {y : Y} {m : ℕ}

theorem chart_dimension {U : Opens X} {I : Type} [Fintype I]
    (t : Coordinate.Patch (onOpen X.A U) I) (p : U) :
    localDim X.A univ p.val = Fintype.card I := by
  rw [← localDim_restrict X.A univ p,preimage_univ]
  let Z := OpenPart.space (X := X.reduction) U
  let z : Z := p
  have r : IsReduced (Z.LocalRing z) :=
    RelativeFlatness.open_reduced (X := X.reduction) (reduced_stalk X.A) U z
  exact (dimension (X := Z) z).trans
    (RelativeFlatness.patch_parameters (X := Z) (x := z) r t).dimension

theorem dimension_near (h : x ∈ reg X.A) :
    ∀ᶠ y in 𝓝 x, localDim X.A univ y = localDim X.A univ x := by
  obtain ⟨U,u,_,_,⟨t⟩⟩ := patch_inside h (show x ∈ (⊤ : Opens X) from trivial)
  filter_upwards [U.isOpen.mem_nhds u] with y v
  exact (chart_dimension (X := X) t ⟨y,v⟩).trans (chart_dimension (X := X) t ⟨x,u⟩).symm

theorem component_dimension (h : x ∈ reg X.A) (p : E ∈ components X.A univ) (u : x ∈ E) :
    localDim X.A E x = localDim X.A univ x := by
  have d := AnalyticSets.dense X.atlas (analytic_univ X.A) p
  have m : x ∈ closure (E \ ⋃₀ (components X.A univ \ {E})) := d.symm ▸ u
  obtain ⟨z,⟨a,k⟩,e⟩ := (mem_closure_iff_frequently.mp m).and_eventually
    (dimension_near h) |>.exists
  obtain ⟨F,f,j,l⟩ := component_max X.atlas (analytic_univ X.A) (mem_univ z)
  have t : F = E := by
    by_contra v
    exact k ⟨F,⟨f,v⟩,j⟩
  subst F
  exact (AnalyticDimension.pure X.atlas p.1.1 p.1.2.1 u a).trans (l.trans e)
end Oka.Grauert.AnalyticSpace.SmoothLocus
