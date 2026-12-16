module

public import Oka.FibrePairAnalytic

/-! Properness on pairs lying in one fibre and Remmert's theorem for the residual relation. -/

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
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Map A B f}
variable {Z E : Set X} {p : Y} {x y : X} {U W : Opens X} {V D : Opens Y}
variable {I : Type} [Fintype I]


open Cartesian

theorem compact {K : Set Y} (h : IsProperMap (fun x : Z => f x.val)) (hk : IsCompact K) :
    IsCompact (Z ∩ f ⁻¹' K) := by
  convert (h.isCompact_preimage hk).image continuous_subtypeVal using 1
  ext x
  exact ⟨fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩⟩

theorem proper [T2Space Y] [LocallyCompactSpace Y]
    (h : IsProperMap (fun x : Z => f x.val)) {L : Set (X × X)} (hc : IsClosed L)
    (i : L ⊆ same f Z) : IsProperMap (fun z : L => f z.val.1) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  have c := f.hom.continuous.comp (@continuous_fst X X _ _)
  refine ⟨c.comp continuous_subtypeVal,?_⟩
  intro K hk
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have H := compact (f := f) h hk
  have hL : IsCompact (L ∩ (fun z : X × X => f z.1) ⁻¹' K) := by
    apply (H.prod H).of_isClosed_subset (hc.inter (hk.isClosed.preimage c))
    intro z hz
    have he := i hz.1
    exact ⟨⟨he.1.1,hz.2⟩,⟨he.1.2,show f z.2 ∈ K by rw [← he.2]; exact hz.2⟩⟩
  convert hL using 1
  ext z
  exact ⟨by rintro ⟨w,hw,rfl⟩; exact ⟨w.property,hw⟩,fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩⟩

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem analytic_image (a : Atlas A) (b : Atlas B) (g : Map A B f)
    (hz : AnalyticSubset A Z) (hf : IsProperMap (fun x : Z => f x.val)) :
    AnalyticSubset B ((fun z : X × X => f z.1) '' residual A f Z) :=
  remmert_on_subset ((fstMap a a).comp g) (atlas a a) b (analytic_residual a b g hz hf)
    (proper (f := f) hf isClosed_closure (fun _ h => (residual_le a b g hz hf h).1))
end Oka.Grauert.FibrePairs
