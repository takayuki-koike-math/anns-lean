module

public import ANNS.ChapterI.ProperFiberRegion
public import Mathlib.Geometry.Manifold.Diffeomorph

/-! # I.8.7. The trivializing bijection and smooth forward map on actual open subtypes. -/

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

variable {A Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace Z] [ChartedSpace A Z] [IsManifold 𝓘(ℝ,A) ∞ Z]

local notation "I₀" => 𝓘(ℝ,A)
local notation "P₀" => (ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,A))

local instance productCharts : ChartedSpace (F × A) (N × Z) := prodChartedSpace F N A Z

namespace Region

variable {r : M → Z} {q : N} (R : Region E (F × A) q f r) (hp : IsProperMap f)
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ A]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] [IsManifold 𝓘(ℝ,A) ∞ Z]

def equiv : ↥(domain hp R.base) ≃ (↥R.base × Z) := by
  refine Equiv.ofBijective (fun x ↦ (⟨f x.val,x.property⟩,r x.val)) ⟨?_,?_⟩
  · intro x y h
    exact Subtype.ext (R.inj x.property y.property
      (congrArg (fun z : ↥R.base × Z ↦ (z.1.val,z.2)) h))
  rintro ⟨y,z⟩
  obtain ⟨x,h⟩ := R.onto y.val y.property z
  have he : f x=y.val := congrArg Prod.fst h
  exact ⟨⟨x,show f x ∈ R.base from he.symm ▸ y.property⟩,Prod.ext (Subtype.ext he) (show r x=z from congrArg Prod.snd h)⟩

theorem smooth_pair (x : M) (hx : f x ∈ R.base) :
    ContMDiffAt J P₀ ∞ (fun x ↦ (f x,r x)) x := by
  have h := (R.good x hx).smooth
  rw [modelWithCornersSelf_prod] at h
  exact h

theorem forward : ContMDiff J P₀ ∞ (R.equiv hp) := by
  have h : ContMDiff J P₀ ∞ (fun x : domain hp R.base ↦ (f x.val,r x.val)) :=
    fun x ↦ (R.smooth_pair x.val x.property).comp x contMDiff_subtypeVal.contMDiffAt
  have h₁ : ContMDiff J L ∞ (fun x : domain hp R.base ↦ (R.equiv hp x).1) := by
    apply (ContMDiff.subtypeVal_comp_iff R.base _).mp
    exact contMDiff_fst.comp h
  have h₂ := contMDiff_snd.comp h
  exact h₁.prodMk h₂

end Region

end ANNS.Ehresmann
