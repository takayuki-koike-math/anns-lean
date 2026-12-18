module

public import ANNS.ChapterIII.ShrinkPresentation

/-! # ANNS III.2.36. A complex space has a chart lifting any prescribed finite family of sections -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace IteratedQuotient

open LocalCoordinates

variable {S : LocRingSpC}

theorem presentation (h : IsComplexSpace R) (s : Fin m → Sections R.space U)
    (p : R.space) (hp : p ∈ U) :
    ∃ (d : ℕ) (Ω : Opens (H d)) (n : ℕ) (g : Fin n → Sections (model Ω).space ⊤)
      (b : (equations (R := model Ω) g).object ⟶ R),
      LocallyRingedSpace.IsOpenImmersion b.val ∧ p ∈ Set.range b.val.base ∧
      ∃ hb : ∀ y, b.val.base y ∈ U, ∃ f : Fin m → Sections (model Ω).space ⊤,
        ∀ i, (equations (R := model Ω) g).restriction ⊤ (f i) =
          ClosedChart.pull b hb (s i) := by
  let P := h.patch p
  let D := (Opens.map P.i.val.base).obj U
  let t : Fin m → Sections P.ideal.object.space D := fun i ↦ P.i.val.c.app (op U) (s i)
  have hd : P.center ∈ D := by
    change P.i.val.base P.center ∈ U
    rw [P.atCenter]
    exact hp
  obtain ⟨d,Ω,n,g,b,hi,⟨q,hq⟩,hb,f,hf⟩ :=
    shrink (Atlas.domain P.domain).modeled P.ideal P.coherent.1 t P.center hd
  refine ⟨d,Ω,n,g,b ≫ P.i,?_,⟨q,(congrArg P.i.val.base hq).trans P.atCenter⟩,hb,f,fun i ↦ ?_⟩
  · change LocallyRingedSpace.IsOpenImmersion (b.val ≫ P.i.val)
    infer_instance
  exact (hf i).trans (pull_app b P.i hb (s i)).symm

end IteratedQuotient

end ANNS.ChapterIII.ComplexGeometry
