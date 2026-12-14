module

public import ANNS.ChapterI.ManifoldInverseBox
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # I.8.7. A retraction to a regular fiber supplies all the missing directions. -/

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


variable {i : Z → M} {r : M → Z} {q : N}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ A]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] [IsManifold 𝓘(ℝ,A) ∞ Z] in
theorem pair_regular (z : Z) (hd : MDifferentiableAt J L f (i z))
    (he : MDifferentiableAt J I₀ r (i z)) (hi : MDifferentiableAt I₀ J i z)
    (hp : ∀ w,f (i w)=q) (hs : LeftInverse r i)
    (hr : Surjective (mfderiv J L f (i z))) :
    Surjective (mfderiv J P₀ (fun x ↦ (f x,r x)) (i z)) := by
  have h₁ := mfderiv_comp z hd hi
  have h₂ := mfderiv_comp z he hi
  rw [show f ∘ i=fun _ ↦ q from funext hp,mfderiv_const] at h₁
  rw [show r ∘ i=id from funext hs,mfderiv_id] at h₂
  rw [mfderiv_prodMk hd he]
  rintro ⟨u,v⟩
  obtain ⟨x,hx⟩ := hr u
  let w : TangentSpace I₀ z := v - (show A from mfderiv J I₀ r (i z) x)
  have h₃ : mfderiv J L f (i z) (mfderiv I₀ J i z w)=0 :=
    (congrArg (fun A ↦ A w) h₁).symm
  have h₄ : mfderiv J I₀ r (i z) (mfderiv I₀ J i z w)=w :=
    (congrArg (fun A ↦ A w) h₂).symm
  refine ⟨x+mfderiv I₀ J i z w,Prod.ext ?_ ?_⟩
  · change mfderiv J L f (i z) (x+_)=u
    rw [map_add,hx,h₃,add_zero]
  change mfderiv J I₀ r (i z) (x+_)=v
  rw [map_add,h₄]
  change (show A from mfderiv J I₀ r (i z) x) + (v - _) = v
  exact add_sub_cancel _ _

theorem pair_box {U : Set M} (hu : IsOpen U) (hf : ContMDiff J L ∞ f)
    (he : ContMDiffOn J I₀ ∞ r U) (hi : ContMDiff I₀ J ∞ i)
    (hp : ∀ w,f (i w)=q) (hs : LeftInverse r i) (hr : ∀ x,Surjective (mfderiv J L f x))
    (hd : Module.finrank ℝ E=Module.finrank ℝ (F × A))
    (z : Z) (hz : i z ∈ U) :
    letI : ChartedSpace (F × A) (N × Z) := prodChartedSpace F N A Z
    Box E (F × A) (fun x ↦ (f x,r x)) (i z) := by
  let : ChartedSpace (F × A) (N × Z) := prodChartedSpace F N A Z
  let : IsManifold 𝓘(ℝ,F × A) ∞ (N × Z) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod N Z
  apply inverse_box hu _ hz _ hd
  · rw [modelWithCornersSelf_prod]
    exact hf.contMDiffOn.prodMk he
  rw [modelWithCornersSelf_prod]
  exact pair_regular z (hf.mdifferentiable (by simp) _) ((he.contMDiffAt
    (hu.mem_nhds hz)).mdifferentiableAt (by simp)) (hi.mdifferentiable (by simp) _)
    hp hs (hr _)

end ANNS.Ehresmann
