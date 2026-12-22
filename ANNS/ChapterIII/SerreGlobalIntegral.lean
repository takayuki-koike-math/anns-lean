module

public import ANNS.ChapterIII.SerreRepresentatives

/-! # ANNS III.2.121. Evaluation of the global duality map on closed representatives -/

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

namespace Serre

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000

variable {M : Coefficients A} (h : Modules.FiniteLocallyFree M)
    (b : A.Pure n) [T2Space X] [CompactSpace X]

attribute [local instance] loc_compact

def integralOn (i : ranks h) (u : leftCycles h q i)
    (w : rightCycles h n l i) : ℂ :=
  integral (E := onRank h i) (Tangent.Hermitian.choose (Atlas.open_pure b (locus h i)))
    u.val w.val

theorem integralOn_class (i : ranks h) (hq : q ≤ n)
    (u : leftCycles h q i) (w : rightCycles h n (n-q) i) :
    onLocus h b i q hq (leftClass h b q i u) (rightClass h b (n-q) i w) =
      integralOn h b i u w := by
  dsimp only [onLocus, forRank, leftClass, rightClass, integralOn, onRank, onRankIso]
  exact induced_class (A := A.openAtlas (locus h i)) (b := Atlas.open_pure b (locus h i))
    (E := Gluing.ofModule (restricted_rank h i)) (Gluing.sectionIso (restricted_rank h i))
    (Tangent.Hermitian.choose (Atlas.open_pure b (locus h i))) (Nat.add_sub_of_le hq) u w

variable (x : Group A M q) (y : Group A (twist b M) (n-q))

/-- X is the disjoint union of the rank loci. The value is the sum of
their integrals, for every choice of representatives on these loci. -/
theorem duality_class (hq : q ≤ n)
    (u : ∀ i, leftCycles h q i) (w : ∀ i, rightCycles h n (n-q) i)
    (hu : ∀ i, leftClass h b q i (u i) = splitGroup h M q x i)
    (hw : ∀ i, rightClass h b (n-q) i (w i) = splitTwisted h b (n-q) y i) :
    let _ := (ranks_finite h).fintype
    duality h b q hq x y = ∑ i, integralOn h b i (u i) (w i) := by
  let _ := (ranks_finite h).fintype
  rw [duality_apply h b]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hu,← hw]
  exact integralOn_class h b i hq _ _

theorem representatives :
    ∃ (u : ∀ i, leftCycles h q i) (w : ∀ i, rightCycles h n (n-q) i),
      (∀ i, leftClass h b q i (u i) = splitGroup h M q x i) ∧
        (∀ i, rightClass h b (n-q) i (w i) = splitTwisted h b (n-q) y i) := by
  choose u hu using fun i ↦ left_onto h b q i (splitGroup h M q x i)
  choose w hw using fun i ↦ right_onto h b (n-q) i (splitTwisted h b (n-q) y i)
  exact ⟨u,w,hu,hw⟩

end Serre

end ANNS.ChapterIII.ComplexGeometry
