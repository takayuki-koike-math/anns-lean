module

public import Oka.FibreComponents

/-! The locus of infinite fibres of a map proper on an analytic subset is analytic, by projection of a residual relation. -/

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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f)
variable (hz : AnalyticSubset A Z) (hf : IsProperMap (fun x : Z => f x.val))


include a b g hz hf

theorem finite_iff (p : Y) :
    (Z ∩ Fiber f p).Finite ↔ Function.Injective (ConnectedComponents.mk (α := points Z f p)) := by
  constructor
  · intro h x y he
    have : Finite (points Z f p) := h.to_subtype
    rwa [ConnectedComponents.coe_eq_coe',connectedComponent_eq_singleton,mem_singleton_iff] at he
  · intro he
    have := finite a b g hz hf p
    exact Set.finite_coe_iff.mp (Finite.of_injective _ he)

theorem infinite_iff (p : Y) :
    (Z ∩ Fiber f p).Infinite ↔
      p ∈ (fun z : X × X => f z.1) '' (pairs A f Z \ Set.diagonal X) := by
  rw [Set.Infinite,finite_iff a b g hz hf]
  constructor
  · intro h
    unfold Function.Injective at h
    push Not at h
    obtain ⟨x,y,e,k⟩ := h
    have ex : f x.val = p := x.property.2
    have ey : f y.val = p := y.property.2
    exact ⟨(x.val,y.val),⟨⟨⟨⟨x.property.1,y.property.1⟩,ex.trans ey.symm⟩,
      (connected_iff a b g hz hf x y).mp e⟩,fun t => k (Subtype.ext t)⟩,ex⟩
  · rintro ⟨z,⟨⟨⟨⟨hx,hy⟩,e⟩,he⟩,hn⟩,hp⟩ i
    let x : points Z f p := ⟨z.1,hx,hp⟩
    let y : points Z f p := ⟨z.2,hy,e.symm.trans hp⟩
    exact hn (congrArg Subtype.val (i ((connected_iff a b g hz hf x y).mpr he)))

theorem infinite_closed : IsClosed {p | (Z ∩ Fiber f p).Infinite} := by
  have h := SupportedFibres.finite_isOpen (T := unthick A) (QuotientSheaf A Z) a b
    (support_proper (f := f) A hz.closed hf) (quotient_coherent a hz) g
  rw [quotient_support,hz.closed.closure_eq] at h
  exact h.isClosed_compl

theorem image_residual :
    (fun z : X × X => f z.1) '' residual A f Z = {p | (Z ∩ Fiber f p).Infinite} := by
  have e : (fun z : X × X => f z.1) '' (pairs A f Z \ Set.diagonal X) =
      {p | (Z ∩ Fiber f p).Infinite} := Set.ext fun p => (infinite_iff a b g hz hf p).symm
  apply Subset.antisymm
  · apply (image_closure_subset_closure_image (f.hom.continuous.comp continuous_fst)).trans
    change closure ((fun z : X × X => f z.1) '' (pairs A f Z \ Set.diagonal X)) ⊆ _
    rw [e]
    exact (infinite_closed a b g hz hf).closure_subset
  · rw [← e]
    exact image_mono subset_closure

theorem infinite_analytic : AnalyticSubset B {p | (Z ∩ Fiber f p).Infinite} := by
  rw [← image_residual a b g hz hf]
  exact analytic_image a b g hz hf
end Oka.Grauert.FibrePairs
