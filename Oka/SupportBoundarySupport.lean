module

public import Oka.SupportBoundaryDiagram

/-! Properness on the middle support is equivalent to properness on both end supports, for an arbitrary base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact) (k : ProperSupport f C.X₂)

include e in
theorem support_eq :
    moduleSupport C.X₂ = moduleSupport C.X₁ ∪ moduleSupport C.X₃ := by
  refine Subset.antisymm ?_ (union_subset (left_le e) (right_le e))
  intro x hx
  by_cases a : x ∈ moduleSupport C.X₁
  · exact Or.inl a
  right
  intro b
  apply hx
  refine ⟨offSupport C.X₁ ⊓ offSupport C.X₃,⟨a,not_not.mpr b⟩,?_⟩
  intro U i s
  obtain ⟨w,hw⟩ := TopCat.Sheaf.sections_exact_of_left_exact (under_exact e).exact
    (under_exact e).mono_f (show ASec (under C.X₂) U from s)
    (zero_off C.X₃ (i.trans inf_le_right) (action C.g U s))
  have z : w = 0 := zero_off C.X₁ (i.trans inf_le_left) _
  rw [z,map_zero] at hw
  exact hw.symm

theorem proper_union {A B : Set X} (r : IsProperMap (fun x : A => f x.val))
    (s : IsProperMap (fun x : B => f x.val)) :
    IsProperMap (fun x : ↥(A ∪ B) => f x.val) := by
  let i : A → ↥(A ∪ B) := Set.inclusion subset_union_left
  let j : B → ↥(A ∪ B) := Set.inclusion subset_union_right
  let g := fun x : ↥(A ∪ B) => f x.val
  have e (K : Set ↥(A ∪ B)) : K = i '' (i ⁻¹' K) ∪ j '' (j ⁻¹' K) := by
    refine Subset.antisymm ?_ (union_subset (image_preimage_subset _ _) (image_preimage_subset _ _))
    rintro ⟨x,hx|hx⟩ h
    · exact Or.inl ⟨⟨x,hx⟩,h,rfl⟩
    · exact Or.inr ⟨⟨x,hx⟩,h,rfl⟩
  have ci : Continuous i := continuous_inclusion _
  have cj : Continuous j := continuous_inclusion _
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨f.hom.continuous.comp continuous_subtypeVal,?_,?_⟩
  · intro K hK
    rw [e K,image_union,image_image,image_image]
    exact (r.isClosedMap _ (hK.preimage ci)).union (s.isClosedMap _ (hK.preimage cj))
  intro y
  rw [e (g ⁻¹' {y})]
  exact ((r.isCompact_preimage (isCompact_singleton (x := y))).image ci).union
    ((s.isCompact_preimage (isCompact_singleton (x := y))).image cj)

include e in
theorem proper_iff :
    ProperSupport f C.X₂ ↔ ProperSupport f C.X₁ ∧ ProperSupport f C.X₃ := by
  refine ⟨fun t => ⟨first e t,last e t⟩,?_⟩
  rintro ⟨t,r⟩
  unfold ProperSupport
  rw [support_eq e]
  exact proper_union t r
end Oka.Grauert.SupportTrace
