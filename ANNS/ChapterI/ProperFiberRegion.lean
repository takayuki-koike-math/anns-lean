module

public import ANNS.ChapterI.RegularFiberBoxes

/-! # I.8.7. Uniform injectivity and surjectivity over a neighborhood of the base point. -/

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


variable {Z : Type*} [TopologicalSpace Z]
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D (N × Z)]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

def domain (hp : IsProperMap f) (V : Opens N) : Opens M :=
  ⟨f ⁻¹' V,V.isOpen.preimage hp.continuous⟩

structure Region (E D : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace E M] [ChartedSpace D (N × Z)]
    (q : N) (f : M → N) (r : M → Z) where
  base : Opens N
  mem : q ∈ base
  good : ∀ x,f x ∈ base → Box E D (fun x ↦ (f x,r x)) x
  inj : InjOn (fun x ↦ (f x,r x)) (f ⁻¹' base)
  onto : ∀ y ∈ base,∀ z,∃ x,(f x,r x)=(y,z)

theorem region [T2Space N] [T2Space Z] [CompactSpace Z]
    (hp : IsProperMap f) (q : N) (r : M → Z)
    (hb : ∀ x,f x=q → Box E D (fun x ↦ (f x,r x)) x)
    (hi : InjOn r (f ⁻¹' {q})) (hs : ∀ z,∃ x,f x=q ∧ r x=z) :
    Nonempty (Region E D q f r) := by
  let a := fun x ↦ (f x,r x)
  have hc := saturate hp (q:=q) (P:=Box E D a) (fun x h ↦ (hb x h).eventually)
  obtain ⟨U,hU,hj⟩ := over_injective hp a
    (fun x h ↦ (hb x h).smooth.continuousAt)
    (fun x h ↦ (hb x h).injective) (fun _ hx _ hy he ↦ hi hx hy (congrArg Prod.snd he))
  have hn : ({q} : Set N) ×ˢ (univ : Set Z) ⊆ interior (range a) := by
    rintro ⟨y,z⟩ ⟨rfl : y=q,_⟩
    obtain ⟨x,hx,he⟩ := hs z
    rw [← hx,← he]
    exact (hb x hx).range
  obtain ⟨V,W,hV,_,hq,hW,h⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior hn
  obtain ⟨B,hB,ho,hq'⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hU hc)
    (hV.mem_nhds (hq (mem_singleton q))))
  refine ⟨⟨⟨B,ho⟩,hq',fun x hx ↦ (hB hx).1.2 x rfl,hj.mono
    (fun x hx ↦ (hB hx).1.1),fun y hy z ↦ ?_⟩⟩
  exact interior_subset (h (show (y,z) ∈ V ×ˢ W from ⟨(hB hy).2,hW (mem_univ _)⟩))

end ANNS.Ehresmann
