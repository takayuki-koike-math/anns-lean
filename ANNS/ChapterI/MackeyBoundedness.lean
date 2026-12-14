module

public import ANNS.ChapterI.TVSBoundedness
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # ANNS I.6.35: weakly bounded and bounded sets coincide

For each continuous seminorm, put its seminormed topology on a separate copy
of the vector space. Its dual is Banach even when that seminormed space is not
complete. Banach–Steinhaus applied to evaluation functionals, together with
the isometric bidual map, bounds the chosen seminorm. I.6.36 then recovers
boundedness in the original topology. Thus Mackey's theorem is proved here.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Topology

namespace ANNS.SeminormModel

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A separate copy carrying just one seminorm, without changing the original topology. -/
@[nolint unusedArguments]
def Space (_p : Seminorm ℂ V) := V

instance (p : Seminorm ℂ V) : AddCommGroup (Space p) := inferInstanceAs (AddCommGroup V)
instance (p : Seminorm ℂ V) : Module ℂ (Space p) := inferInstanceAs (Module ℂ V)
instance (p : Seminorm ℂ V) : SeminormedAddCommGroup (Space p) :=
  p.toAddGroupSeminorm.toSeminormedAddCommGroup
instance (p : Seminorm ℂ V) : TopologicalSpace (Space p) := inferInstance
instance (p : Seminorm ℂ V) : NormedSpace ℂ (Space p) where
  __ := (inferInstance : Module ℂ (Space p))
  norm_smul_le c x := (map_smul_eq_mul p c x).le

/-- The identity algebraic map into the seminormed copy. -/
def toSpace (p : Seminorm ℂ V) : V →ₗ[ℂ] Space p := LinearMap.id

@[simp] theorem norm_toSpace (p : Seminorm ℂ V) (x : V) : ‖toSpace p x‖ = p x := rfl

/-- A continuous seminorm makes the identity map to its seminormed model continuous. -/
def toSpaceCLM [TopologicalSpace V] [IsTopologicalAddGroup V]
    (p : Seminorm ℂ V) (hp : Continuous p) : V →L[ℂ] Space p where
  toLinearMap := toSpace p
  cont := continuous_of_continuousAt_zero (toSpace p) (by
    rw [ContinuousAt, map_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [ContinuousAt, norm_toSpace, map_zero] using hp.continuousAt (x := 0))

@[simp] theorem toSpaceCLM_apply [TopologicalSpace V] [IsTopologicalAddGroup V]
    (p : Seminorm ℂ V) (hp : Continuous p) (x : V) : toSpaceCLM p hp x = toSpace p x := rfl

end ANNS.SeminormModel

namespace ANNS.TVS

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- Weak boundedness is pointwise boundedness for all continuous linear functionals. -/
theorem weak_bounded_iff (B : Set V) :
    Bounded ((toWeakSpace ℂ V) '' B) ↔
      ∀ f : StrongDual ℂ V, ∃ C > 0, ∀ x ∈ B, ‖f x‖ < C := by
  rw [bounded_iff_isVonNBounded]
  have hw := WithSeminorms.isVonNBounded_iff_seminorm_bounded
    (s := (toWeakSpace ℂ V) '' B) (topDualPairing ℂ V).flip.weakBilin_withSeminorms
  constructor
  · intro hB f
    obtain ⟨C, hC, h⟩ := hw.mp hB f
    exact ⟨C, hC, fun x hx ↦ h _ ⟨x, hx, rfl⟩⟩
  · intro hB
    apply hw.mpr
    intro f
    obtain ⟨C, hC, h⟩ := hB f
    refine ⟨C, hC, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

/-- Pointwise bounds in the continuous dual bound every continuous seminorm. -/
theorem seminorm_bounded_of_dual_bounded [IsTopologicalAddGroup V]
    {B : Set V} (hB : ∀ f : StrongDual ℂ V, ∃ C, ∀ x ∈ B, ‖f x‖ ≤ C)
    (p : Seminorm ℂ V) (hp : Continuous p) : BddAbove (p '' B) := by
  let q := SeminormModel.toSpaceCLM p hp
  let ev (x : B) : StrongDual ℂ (StrongDual ℂ (SeminormModel.Space p)) :=
    NormedSpace.inclusionInDoubleDual ℂ (SeminormModel.Space p) (q x.val)
  have hpoint (f : StrongDual ℂ (SeminormModel.Space p)) : ∃ C, ∀ x : B, ‖ev x f‖ ≤ C := by
    obtain ⟨C, hC⟩ := hB (f.comp q)
    exact ⟨C, fun x ↦ hC x.val x.property⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := ev) hpoint
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hn : ‖ev ⟨x, hx⟩‖ = p x :=
    (NormedSpace.inclusionInDoubleDualLi ℂ).norm_map (q x) |>.trans (SeminormModel.norm_toSpace p x)
  exact hn ▸ hC ⟨x, hx⟩

/-- Mackey's theorem, also valid without separation: the original and weak bounded sets agree. -/
theorem bounded_iff_weak_bounded [PolynormableSpace ℂ V] (B : Set V) :
    Bounded B ↔ Bounded ((toWeakSpace ℂ V) '' B) := by
  let : IsTopologicalAddGroup V := PolynormableSpace.isTopologicalAddGroup ℂ V
  constructor
  · intro hB
    apply (bounded_iff_isVonNBounded _).mpr
    exact ((bounded_iff_isVonNBounded B).mp hB).image (toWeakSpaceCLM ℂ V)
  · intro hB
    rw [bounded_iff_seminorm_bddAbove (PolynormableSpace.withSeminorms ℂ V)]
    intro p
    apply seminorm_bounded_of_dual_bounded (p := p.val) ?_ p.property
    intro f
    obtain ⟨C, _, hC⟩ := (weak_bounded_iff B).mp hB f
    exact ⟨C, fun x hx ↦ (hC x hx).le⟩

end ANNS.TVS

namespace ANNS.ChapterI

/-- I.6.35: Mackey's equality of TVS bounded and weakly TVS bounded sets. -/
theorem remark_6_35 {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [PolynormableSpace ℂ V] (B : Set V) :
    TVS.Bounded B ↔ TVS.Bounded ((toWeakSpace ℂ V) '' B) := TVS.bounded_iff_weak_bounded B

end ANNS.ChapterI
