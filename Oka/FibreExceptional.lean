module

public import Oka.FibreIsolatedPairs
public import Oka.FibreComponentAlgebra

/-! Every non-isolated point of a supported fibre belongs to a non-singleton connected component. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibrePairs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Remmert Fibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E : Set X} {p : Y} {x y : X} {U W : Opens X} {V D : Opens Y}
variable {I : Type} [Fintype I]


theorem proper_first [T2Space X] [LocallyCompactSpace X]
    (h : IsProperMap (fun x : Z => f x.val)) {L : Set (X × X)}
    (hc : IsClosed L) (i : L ⊆ same f Z) : IsProperMap (fun z : L => z.val.1) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨continuous_fst.comp continuous_subtypeVal,?_⟩
  intro K hk
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have H := compact (f := f) h (hk.image f.hom.continuous)
  have hL : IsCompact (L ∩ Prod.fst ⁻¹' K) := by
    apply (hk.prod H).of_isClosed_subset (hc.inter (hk.isClosed.preimage continuous_fst))
    intro z hz
    have he := i hz.1
    exact ⟨hz.2,he.1.2,_,hz.2,he.2⟩
  convert hL using 1
  ext z
  exact ⟨by rintro ⟨w,hw,rfl⟩; exact ⟨w.property,hw⟩,fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩⟩

theorem nontrivial [Finite (components Z f p)] (x : points Z f p)
    (hx : x.val ∈ exceptional f Z) : ∃ y : points Z f p, y.val ≠ x.val ∧
      ConnectedComponents.mk y = ConnectedComponents.mk x := by
  have := components_t1 Z f p
  have ho : IsOpen ((ConnectedComponents.mk : points Z f p → components Z f p) ⁻¹'
      {ConnectedComponents.mk x}) :=
    (isOpen_discrete _).preimage ConnectedComponents.continuous_coe
  obtain ⟨U,hu,e⟩ := isOpen_induced_iff.mp ho
  have h : x.val ∈ U := show x ∈ Subtype.val ⁻¹' U by rw [e]; exact rfl
  change x.val ∈ closure ((Z ∩ Fiber f (f x.val)) \ {x.val}) at hx
  rw [show f x.val = p from x.property.2] at hx
  obtain ⟨y,hU,hy,hn⟩ := mem_closure_iff.mp hx U hu h
  refine ⟨⟨y,hy⟩,hn,?_⟩
  exact (Set.ext_iff.mp e (⟨y,hy⟩ : points Z f p)).mp hU

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f)
variable (hz : AnalyticSubset A Z) (hf : IsProperMap (fun x : Z => f x.val))
include a b g hz hf

theorem occurs_off (h : x ∈ exceptional f Z) : ∃ y, (x,y) ∈ pairs A f Z \ Set.diagonal X := by
  have hx : x ∈ Z := closure_minimal (sdiff_subset.trans inter_subset_left) hz.closed h
  let u : points Z f (f x) := ⟨x,hx,rfl⟩
  have := finite a b g hz hf (f x)
  obtain ⟨y,hn,e⟩ := nontrivial u h
  exact ⟨y.val,⟨⟨⟨hx,y.property.1⟩,(show f y.val = f x from y.property.2).symm⟩,
    (connected_iff a b g hz hf u y).mp e.symm⟩,Ne.symm hn⟩

theorem exceptional_eq :
    exceptional f Z = Prod.fst '' residual A f Z := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨y,hy⟩ := occurs_off a b g hz hf hx
    exact ⟨(x,y),subset_closure hy,rfl⟩
  · rintro _ ⟨z,hz',rfl⟩
    exact residual_nonisolated a hz.closed hf hz'

theorem analytic_exceptional : AnalyticSubset A (exceptional f Z) := by
  rw [exceptional_eq a b g hz hf]
  exact remmert_on_subset (Cartesian.fstMap a a) (Cartesian.atlas a a) a
    (analytic_residual a b g hz hf)
    (proper_first (f := f) hf isClosed_closure (fun _ h => (residual_le a b g hz hf h).1))
end Oka.Grauert.FibrePairs
