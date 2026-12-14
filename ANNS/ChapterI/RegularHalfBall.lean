module

public import ANNS.ChapterI.ManifoldRegularPoint
public import ANNS.ChapterI.OpenChartPreimageHomeomorph

/-! # A neighbourhood basis of contractible regular sublevel pairs -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.RegularHalfBall

open scoped ContDiff Manifold
open Metric OpenChartDomains

variable {F M : Type*} [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]

def lower (f : M → ℝ) (hf : Continuous f) (a : ℝ) : Opens M :=
  ⟨f ⁻¹' Iio a,isOpen_Iio.preimage hf⟩

theorem half_ball (r : ℝ) (hr : 0<r) :
    ContractibleSpace (ball (0 : ℝ × F) r ∩ {y | y.1<0} : Set (ℝ × F)) := by
  have hconv : Convex ℝ {y : ℝ × F | y.1<0} :=
    (convex_Iio (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ F)
  apply ((convex_ball (0 : ℝ × F) r).inter hconv).contractibleSpace
  refine ⟨(-r/2,0),?_,show -r/2 < 0 by linarith⟩
  rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,norm_zero,max_lt_iff]
  exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,hr⟩

theorem of_normal_form (χ : OpenPartialHomeomorph M (ℝ × F)) (x : M)
    (hx : x ∈ χ.source) (h0 : χ x=0) (B : Opens M)
    (hB : ∀ y ∈ χ.source, y ∈ B ↔ (χ y).1<0)
    (V : Opens M) (hV : x ∈ V) :
    ∃ U : Opens M, x ∈ U ∧ U ≤ V ∧ ContractibleSpace U ∧ ContractibleSpace (U ⊓ B : Opens M) := by
  have hmem : (0 : ℝ × F) ∈ OpenChartDomains.image χ V := by
    rw [← h0]
    exact ⟨χ.map_source hx,by
      change χ.symm (χ x) ∈ V
      rwa [χ.left_inv hx]⟩
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp (OpenChartDomains.image χ V).isOpen 0 hmem
  let Z : Opens (ℝ × F) := ⟨ball 0 r,isOpen_ball⟩
  let Z' : Opens (ℝ × F) := ⟨ball 0 r ∩ {y | y.1<0},isOpen_ball.inter
    (isOpen_lt continuous_fst continuous_const)⟩
  let U := OpenChartDomains.preimage χ Z
  have he : U ⊓ B=OpenChartDomains.preimage χ Z' := by
    ext y
    constructor
    · intro hy
      exact ⟨hy.1.1,hy.1.2,(hB y hy.1.1).mp hy.2⟩
    · intro hy
      exact ⟨⟨hy.1,hy.2.1⟩,(hB y hy.1).mpr hy.2.2⟩
  let : ContractibleSpace Z := (convex_ball (0 : ℝ × F) r).contractibleSpace ⟨0,mem_ball_self hr⟩
  let : ContractibleSpace Z' := half_ball r hr
  have hu : x ∈ U := ⟨hx,by change χ x ∈ Z; rw [h0]; exact mem_ball_self hr⟩
  refine ⟨U,hu,preimage_le_of_le_image χ V Z hrV,
    preimage_contractible χ Z (fun _ h ↦ (hrV h).1),?_⟩
  rw [he]
  exact preimage_contractible χ Z' (fun _ h ↦ (hrV h.1).1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem regular_pair {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (x : M)
    (hx : Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x)) (V : Opens M) (hV : x ∈ V) :
    ∃ U : Opens M, x ∈ U ∧ U ≤ V ∧ ContractibleSpace U ∧
      ContractibleSpace (U ⊓ lower f hf.continuous (f x) : Opens M) := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨χ,hxχ,h0,_,_,_,hfst⟩ := ManifoldRegularPoint.exists_normal_coordinates hf x hx
  apply of_normal_form χ x hxχ h0 _ _ V hV
  intro y hy
  rw [hfst y hy]
  change f y<f x ↔ f y-f x<0
  exact sub_neg.symm

end ANNS.RegularHalfBall
