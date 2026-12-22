module

public import ANNS.ChapterIII.FiberCechDegreeOne
public import ANNS.ChapterIII.UedaEdgeClass
public import ANNS.ChapterIII.CurveGenusZero
public import ANNS.ChapterIII.CupNerveSheaf

/-! # ANNS III.2.176. Locally constant differences have zero periods on a simply connected manifold. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open TopologicalSpace ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterIII.FiberExpansion.CechOne
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry.HolBundle.Presentation.Hodge.DeRham
namespace Continuation

variable {M : TopCat.{0}} {ι : Type} {O : ι → Opens M} {u : ι → M → ℂ}

theorem single [SimplyConnectedSpace M] [T2Space M] [ParacompactSpace M]
    (h : LocallyContractibleSpace M) : Subsingleton (Class M ℂ) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  constructor
  intro a b
  apply (SingularEdge.sheaf (X:=M) h ℂ 1).injective
  apply (loopCharacters x).injective
  apply MonoidHom.ext
  intro z
  rw [Subsingleton.elim z 1,map_one,map_one]

theorem exact_edge [SimplyConnectedSpace M] [T2Space M] [ParacompactSpace M]
    (h : LocallyContractibleSpace M) (ho : iSup O = ⊤)
    (a : Edges O ℂ) (ha : Closed a) : ∃ v,d (GX M ℂ) O 0 v = a := by
  apply (cl_zero_iff _ ha).mp
  apply degree_one_inj _ ho
  exact (single h).elim _ _

def Compatible (O : ι → Opens M) (u : ι → M → ℂ) : Prop :=
  ∀ i j x,x ∈ O i → x ∈ O j →
    (u j - u i) =ᶠ[𝓝 x] fun _ => (u j - u i) x

def pairsOf (h : Compatible O u) (i j : ι) : S (GX M ℂ).obj (O i ⊓ O j) := by
  refine ⟨fun x => (u j - u i) x.val,fun T => isOpen_iff_mem_nhds.mpr ?_⟩
  intro x hx
  filter_upwards [continuous_subtypeVal.continuousAt.eventually
    (h i j x.val x.property.1 x.property.2)] with y hy
  exact (show (u j-u i) y.val ∈ T from hy.symm ▸ (show (u j-u i) x.val ∈ T from hx))

theorem pairs_closed (h : Compatible O u) : Closed (pairs (GX M ℂ) O (pairsOf h)) := by
  apply (closed_iff _).mpr
  intro i j k W hi hj hk
  rw [pairs_apply,pairs_apply,pairs_apply]
  apply Subtype.ext
  funext x
  change (u k x.val - u j x.val) - (u k x.val - u i x.val) + (u j x.val - u i x.val) = 0
  abel

end Continuation

end ANNS.ChapterIII.Uniformization
