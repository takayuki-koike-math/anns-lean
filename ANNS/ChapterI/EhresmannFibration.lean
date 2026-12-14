module

public import ANNS.ChapterI.FiberProductDiffeomorphism
public import ANNS.ChapterI.FiberRetractionDerivative
public import ANNS.ChapterI.TubularNeighborhood
public import ANNS.ChapterI.RegularFiberEmbedding

/-! # I.8.7. Ehresmann fibration theorem for a proper surjective smooth submersion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.Ehresmann

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
variable {f : M → N}

open SmoothSlices
attribute [local instance] productCharts
variable [T2Space M] [SigmaCompactSpace M] [T2Space N]

/-- The actual level manifold admits a neighborhood trivialization over an open
base. The fiber coordinate is the tube retraction and the projection is exactly f. -/
theorem trivialization (hp : IsProperMap f) (hs : Surjective f) (hf : ContMDiff J L ∞ f)
    (hr : ∀ x,Surjective (mfderiv J L f x)) (q : N) :
    ∃ (_ : ChartedSpace (FiberModel E F) ↥(f ⁻¹' {q})),
      IsManifold 𝓘(ℝ,FiberModel E F) ∞ ↥(f ⁻¹' {q}) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,FiberModel E F) J ∞ (Subtype.val : ↥(f ⁻¹' {q}) → M) ∧
      ∃ V : Opens N, q ∈ V ∧
        ∃ Φ : Diffeomorph J (ModelWithCorners.prod L 𝓘(ℝ,FiberModel E F)) ↥(domain hp V) (↥V × ↥(f ⁻¹' {q})) ∞,
          ∀ x,(Φ x).1.val=f x.val := by
  obtain ⟨_,a,b,hi⟩ := regular_fiber hf q (fun x _ ↦ hr x)
  let Z := f ⁻¹' {q}
  let : CompactSpace ↥Z := isCompact_iff_compactSpace.mp (hp.isCompact_preimage isCompact_singleton)
  obtain ⟨p,hp'⟩ := hs q
  obtain ⟨U,r,hu,he,hl⟩ := NormalTube.smooth_retraction hi ⟨p,hp'⟩
  have hd : Module.finrank ℝ E=Module.finrank ℝ (F × FiberModel E F) :=
    (projection_exists hf p (hr p)).some.model.toLinearEquiv.finrank_eq.symm
  have hB (x : M) (hx : f x=q) :
      Box E (F × FiberModel E F) (fun y ↦ (f y,r y)) x :=
    pair_box U.isOpen hf he hi.contMDiff (q:=q) (fun z ↦ z.property) hl hr hd
      ⟨x,hx⟩ (hu _)
  have hin : InjOn r Z := by
    intro x hx y hy h
    exact congrArg Subtype.val ((hl ⟨x,hx⟩).symm.trans (h.trans (hl ⟨y,hy⟩)))
  obtain ⟨R⟩ := region hp q r hB hin (fun z ↦ ⟨z.val,z.property,hl z⟩)
  exact ⟨a,b,hi,R.base,R.mem,R.diffeo hp,R.commutes hp⟩

end ANNS.Ehresmann
