module

public import ANNS.ChapterIII.CoordinateNormLevi
public import ANNS.ChapterIII.HarmonicSheaves

/-! # ANNS III.2.78. Failure of stability under multiplication by holomorphic functions in every positive dimension. -/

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

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Metric

open Pluriharmonic.Metrics

theorem not_closed_mul (i : Fin n) :
    ∃ f g : H n → ℂ, (∀ z, (plain n).Good f z) ∧ (plain n).AntiholomorphicOn g univ ∧
      (plain n).PluriharmonicOn g univ ∧ ∀ z, ¬ (plain n).PluriharmonicAt (f*g) z := by
  let f := fun z : H n ↦ z i
  let g := fun z : H n ↦ conj (z i)
  have ha (z : H n) : (plain n).Good f z :=
    plain_iff.mpr ((ContinuousLinearMap.proj i : H n →L[ℂ] ℂ).analyticAt z)
  have hb (z : H n) : (plain n).AntiholomorphicAt g z :=
    (ha z).congr (Filter.Eventually.of_forall fun w ↦ (starRingEnd_self_apply (w i)).symm)
  refine ⟨f,g,ha,fun z _ ↦ hb z,fun z _ ↦ (hb z).pluri,?_⟩
  have he : f*g = normCoord i := by
    funext w
    rw [Pi.mul_apply,normCoord,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  rw [he]
  intro z hz
  have hh := (pluri_plain.mp hz).2 (OneOne.e i) (OneOne.e i)
  rw [normCoord_levi] at hh
  simp at hh

end Atlas

end ANNS.ChapterIII.ComplexGeometry
