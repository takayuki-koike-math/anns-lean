module

public import ANNS.ChapterIII.LiftCompatibility

/-! # ANNS III.2.36. A quotient chart trivializing finitely many prescribed local representatives -/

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

theorem shrink (h : Modeled R) (I : DefiningIdeal R) (hI : LocallyFinitelyGenerated I.asModule)
    {D : Opens I.object.space} (s : Fin m → Sections I.object.space D)
    (p : I.base) (hp : p ∈ D) :
    ∃ (d : ℕ) (Ω : Opens (H d)) (n : ℕ) (g : Fin n → Sections (model Ω).space ⊤)
      (b : (equations (R := model Ω) g).object ⟶ I.object),
      LocallyRingedSpace.IsOpenImmersion b.val ∧ p ∈ Set.range b.val.base ∧
      ∃ hb : ∀ y, b.val.base y ∈ D, ∃ f : Fin m → Sections (model Ω).space ⊤,
        ∀ i, (equations (R := model Ω) g).restriction ⊤ (f i) =
          ClosedChart.pull b hb (s i) := by
  obtain ⟨V,j,hpV,n,f,g,hf,hg⟩ := lift_sections I p hI s hp
  let P := (h.restrict V).patches ⟨p.val,hpV⟩
  let a := P.i ≫ LocRingSpC.inclusion R V
  have ha : LocallyRingedSpace.IsOpenImmersion a.val := by
    let := OpenLift.incl_open R V
    change LocallyRingedSpace.IsOpenImmersion (P.i.val ≫ (LocRingSpC.inclusion R V).val)
    infer_instance
  have hv : ∀ y, a.val.base y ∈ V := fun y ↦ (show V from P.i.val.base y).property
  let b := toFirst I a g hv hg
  have eb : Set.range b.val.base = (ClosedChart.window I a : Set I.object.space) :=
    toFirst_range I a g hv hg
  have hb : ∀ y, b.val.base y ∈ I.pre V := by
    intro y
    obtain ⟨z,ez⟩ := (show b.val.base y ∈ ClosedChart.window I a from eb.le (Set.mem_range_self y))
    change I.j (b.val.base y) ∈ V
    rw [← ez]
    exact hv z
  refine ⟨P.dim,P.V,n,lifted a hv g,b,toFirst_open I a g hv hg,?_,
    fun y ↦ j (hb y),lifted a hv f,fun i ↦ ?_⟩
  · rw [eb]
    exact ⟨P.center,congrArg (fun z : V ↦ z.val) P.atCenter⟩
  exact compatibility I (first a g hv) a b hv hb (toFirst_comp I a g hv hg) j _ _ (hf i)

end IteratedQuotient

end ANNS.ChapterIII.ComplexGeometry
