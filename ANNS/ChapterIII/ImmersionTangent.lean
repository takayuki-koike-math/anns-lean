module

public import ANNS.ChapterIII.ImmersionTests
public import ANNS.ChapterIII.NativeComplexDerivative

/-! # ANNS III.2.9. The actual tangent map and its restriction to the +i eigenspace -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

namespace Pure

variable (h : A.Pure n) (k : B.Pure m)

open Function Complex

theorem derivative_test (hF : A.RegularAt B F x) :
    A.ImmersionAt B F x ↔ Injective (h.derivative k F x) :=
  immersionAt_iff hF (h.admitted x) (k.admitted _) (h.mem x) (k.mem _)

theorem tangent_test (hF : A.Regular B F) (x : X) :
    letI := h.charted
    letI := k.charted
    A.ImmersionAt B F x ↔ Injective (mfderiv 𝓘(ℂ,H n) 𝓘(ℂ,H m) F x) := by
  let := h.charted
  let := k.charted
  let e := tangentSpaceCastModel 𝓘(ℂ,H n) x
  let d := tangentSpaceCastModel 𝓘(ℂ,H m) (F x)
  rw [h.derivative_test k (hF x)]
  constructor
  · intro hi v w he
    apply e.injective
    apply hi
    rw [← h.mfderiv_complex k hF,← h.mfderiv_complex k hF,he]
  · intro hi v w he
    obtain ⟨v,rfl⟩ := e.surjective v
    obtain ⟨w,rfl⟩ := e.surjective w
    rw [← h.mfderiv_complex k hF,← h.mfderiv_complex k hF] at he
    exact congrArg e (hi (d.injective he))

/-- Definition III.2.9 with the complexification of the real manifold differential. -/
theorem complexified_test (hF : A.Regular B F) (x : X) :
    letI := h.charted
    letI := k.charted
    A.ImmersionAt B F x ↔ InjOn
      ((mfderiv 𝓘(ℝ,H n) 𝓘(ℝ,H m) F x).toLinearMap.baseChange ℂ)
      (Module.End.eigenspace ((h.complexStructure x).baseChange ℂ) I) := by
  let := h.charted
  let := k.charted
  rw [h.tangent_test k hF]
  constructor
  · intro hi a ha b hb he
    obtain ⟨u,hu'⟩ := (h.tangent10 x).surjective ⟨a,ha⟩
    obtain ⟨v,hv'⟩ := (h.tangent10 x).surjective ⟨b,hb⟩
    rw [← show (h.tangent10 x u).val = a from congrArg Subtype.val hu',
      ← show (h.tangent10 x v).val = b from congrArg Subtype.val hv'] at he ⊢
    rw [h.tangent10_natural k hF,h.tangent10_natural k hF] at he
    rw [hi ((k.tangent10 _).injective (Subtype.ext he))]
  · intro hi u v he
    apply (h.tangent10 x).injective
    apply Subtype.ext
    apply hi (h.tangent10 x u).property (h.tangent10 x v).property
    rw [h.tangent10_natural k hF,h.tangent10_natural k hF,he]

end Pure

end Atlas

end ANNS.ChapterIII.ComplexGeometry
