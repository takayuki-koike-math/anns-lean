module

public import ANNS.ChapterIII.GlobalPotentialPatch
public import ANNS.ChapterIII.MeanRigidity

/-! # ANNS III.2.92. Real pluriharmonic extension is equivalent to a common ambient representative for both signs. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Space

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent TopologicalSpace CategoryTheory
open Oka.Stein Oka.Grauert Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z} {x : X} {y : Y}
    {n m k : ℕ} {D : Type} {u : X → D} {U V : Opens X} {f : TopCat.of X ⟶ TopCat.of Y}

open Hypersurface

def ph : Condition ℝ := fun _ S f ↦ Pluriharmonic.On S (lift f)

theorem restrict_ph : Restricts ph := fun h hp _ hx ↦ hp _ (h hx)

theorem stable_ph : Stable ph := by
  intro n m S T F g _ _ hF hm hg y hy
  exact (Pluriharmonic.At.comp (hg _ (hm hy)) (hF y hy))

variable {w : X → ℝ}

theorem ph_C1 (hw : Extends A ph w x) : CkAt A 1 w x := by
  apply hw.mono
  intro n S g h z hz
  have ha := (h z hz).1
  have hb : ContDiffAt ℝ 2 g z := Complex.reCLM.contDiff.contDiffAt.comp z ha
  exact (hb.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).contDiffWithinAt

theorem ph_in_any (a : Patch A x) :
    Extends A ph w x ↔ ∃ (S : Set (H a.dim)) (f : H a.dim → ℝ),
      IsOpen S ∧ a.j x ∈ S ∧ Psh S (Plane.ofReal f) ∧ Psh S (Plane.ofReal (-f)) ∧
        w =ᶠ[𝓝 x] f ∘ a.j := by
  rw [in_any stable_ph a]
  constructor
  · rintro ⟨S,f,ho,hx,hf,he⟩
    have hp := (Mollifier.lemma_2_84 (f := f) ho).mp hf
    exact ⟨S,f,ho,hx,hp.1,hp.2,he⟩
  rintro ⟨S,f,ho,hx,hp,hm,he⟩
  exact ⟨S,f,ho,hx,(Mollifier.lemma_2_84 ho).mpr ⟨hp,hm⟩,he⟩

theorem ph_both (hw : Extends A ph w x) :
    PshAt A (Plane.ofReal w) x ∧ PshAt A (Plane.ofReal (-w)) x := by
  obtain ⟨a,S,f,ho,hx,hf,he⟩ := hw
  have hp := (Mollifier.lemma_2_84 (f := f) ho).mp hf
  exact ⟨⟨a,S,_,ho,hx,hp.1,he.fun_comp (fun z : ℝ ↦ (z : WithBot ℝ))⟩,
    ⟨a,S,_,ho,hx,hp.2,he.fun_comp (fun z : ℝ ↦ (↑(-z) : WithBot ℝ))⟩⟩

end ANNS.ChapterIII.Plurisubharmonic.Space
