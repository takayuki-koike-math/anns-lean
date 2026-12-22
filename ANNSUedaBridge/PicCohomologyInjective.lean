module

public import ANNSUedaBridge.PicCohomologyMap

/-! # ANNS IV.6.9. Injectivity on a compact center. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.Trace
open AnalyticGerm
namespace AnalyticPicard
attribute [local instance] has_ext
namespace Atlas
variable (A B : Atlas C)

variable [T2Space X]

/-- The primitive on the ambient refinement supplies a holomorphic change of frames. -/
theorem trivial_of_zero (hc : IsCompact C) (h : A.classH = 0) : A.Same (trivial C) := by
  obtain ⟨J,_,U,hu,r,v,hv⟩ :=
    (multiplicative C).boundary_near hc A.cycle A.cochain A.on_center h
  let b : ∀ i, (ambient X).group (U i) := Cycle.vertex (P := ambient X) v
  apply Same.symm
  refine ⟨{ I := J
            V := fun i => U i
            isOpen := fun i => (U i).isOpen
            covers := fun _ hx => mem_iUnion.mpr (Opens.mem_iSup.mp (hu hx))
            left := fun _ => ()
            right := r.index
            fst := fun _ => subset_univ _
            snd := r.le
            a := fun i => AnalyticGerm.scalar (b i)
            hol := fun i => scalar_hol (b i)
            ne := fun i => scalar_ne (b i)
            eqn := ?_ }⟩
  intro i j x hx
  have hm : x ∈ meet (X := TopCat.of X) U ![i,j] := by
    intro k
    fin_cases k
    · exact hx.1
    · exact hx.2
  have e := Cycle.delta (P := ambient X) v ![i,j] ⟨x,hm⟩
  rw [hv,eq_sub_iff_add_eq'] at e
  have eq := congrArg (fun z : AnalyticGerm.Star x => z.toMul.val) e
  let ev := AnalyticGerm.eval x
  have evm := fun a b c (hab : a * b = c) => (map_mul ev a b).symm.trans (congrArg ev hab)
  change AnalyticGerm.scalar (b i) x * A.line.g (r.index i) (r.index j) x = 1 * AnalyticGerm.scalar (b j) x
  rw [one_mul,AnalyticGerm.scalar,AnalyticGerm.scalar,raw_at _ hx.1,raw_at _ hx.2]
  exact evm ((b i).val ⟨x,hx.1⟩).toMul.val
    (A.line.coefficient (r.index i) (r.index j) x ⟨r.le i hx.1,r.le j hx.2⟩)
    ((b j).val ⟨x,hx.2⟩).toMul.val eq

end Atlas

theorem toH_injective [T2Space X] (hc : IsCompact C) : Injective (toH C) := by
  apply (injective_iff_map_eq_one (toH C)).mpr
  intro x
  refine Quotient.inductionOn x ?_
  intro A hx
  exact Atlas.class_eq.mpr (A.trivial_of_zero hc (congrArg Multiplicative.toAdd hx))

end AnalyticPicard

end
end ANNS.ChapterIV.SmoothCurve
