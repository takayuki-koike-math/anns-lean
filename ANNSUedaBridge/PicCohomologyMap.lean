module

public import ANNSUedaBridge.PicCohomology

/-! # ANNS IV.6.9. Descent through holomorphic changes of trivialization. -/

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

variable {A B}

theorem classH_congr (h : A.Same B) : A.classH = B.classH := by
  obtain ⟨g⟩ := h
  let U : g.I → Opens X := fun i => ⟨g.V i,g.isOpen i⟩
  have hu : C ⊆ (iSup U : Opens X) := fun _ hp => Opens.mem_iSup.mpr
    (mem_iUnion.mp (g.covers hp))
  have ht := (tr_cover_iff (X := TopCat.of X) C U).mpr hu
  let t := Realization.cut C ∘ U
  let a : ∀ i,(along C).group (t i) := fun i =>
    (multiplicative C).trace (U i) (unitOf _ (g.a i) (g.hol i) (g.ne i))
  apply (A.cycle.eq_iff B.cycle ht ⟨g.left,fun i _ h => g.fst i h⟩
    ⟨g.right,fun i _ h => g.snd i h⟩).mpr
  refine ⟨fun i => -(a i),?_⟩
  intro i j p hi hj
  have e : (a i).val ⟨p,hi⟩ +
      B.cycle.val (g.right i) (g.right j) p (g.snd i hi) (g.snd j hj) =
      A.cycle.val (g.left i) (g.left j) p (g.fst i hi) (g.fst j hj) +
        (a j).val ⟨p,hj⟩ := by
    apply Additive.toMul.injective
    apply Units.ext
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    change ∀ᶠ y in 𝓝ˢ ({p.val} : Set X), g.a i y * B.line.g (g.right i) (g.right j) y =
      A.line.g (g.left i) (g.left j) y * g.a j y
    rw [nhdsSet_singleton]
    filter_upwards [((g.isOpen i).inter (g.isOpen j)).mem_nhds
      (show p.val ∈ g.V i ∩ g.V j from ⟨hi,hj⟩)] with y hy
    exact g.eqn i j y hy
  change _ = -(a j).val ⟨p,hj⟩ - -(a i).val ⟨p,hi⟩
  rw [neg_sub_neg,sub_eq_sub_iff_add_eq_add]
  exact e.symm

end Atlas

def toH (C : Set X) : Picard C →* Multiplicative (along C).HOne where
  toFun := Quotient.lift (fun A => Multiplicative.ofAdd (Atlas.classH A))
    (fun _ _ h => congrArg Multiplicative.ofAdd (Atlas.classH_congr h))
  map_one' := congrArg Multiplicative.ofAdd Atlas.classH_trivial
  map_mul' x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro A B
    exact congrArg Multiplicative.ofAdd (A.classH_tensor B)

theorem toH_at (A : Atlas C) : (toH C A.classOf).toAdd = A.cycle.cohomology := rfl

end AnalyticPicard

end
end ANNS.ChapterIV.SmoothCurve
