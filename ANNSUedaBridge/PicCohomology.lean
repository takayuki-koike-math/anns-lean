module

public import ANNSUedaBridge.AmbientScalar
public import ANNSUedaBridge.TraceBoundary
public import ANNSUedaBridge.GermArithmetic
public import ANNSUedaBridge.NeighborhoodPicRestriction

/-! # ANNS IV.6.9. The cohomology class of an analytic atlas. -/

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

def cover (i : A.Index) : Opens X := ⟨A.domain i,A.line.isOpen i⟩

abbrev base := Realization.cut C ∘ A.cover

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem total : C ⊆ (iSup A.cover : Opens X) :=
  fun _ hx => Opens.mem_iSup.mpr (A.contains hx)

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem base_total : iSup A.base = ⊤ :=
  (tr_cover_iff (X := TopCat.of X) C A.cover).mpr A.total

def cycle : Cycle (along C) A.base where
  total := A.base_total
  val i j p hi hj := Additive.ofMul ((A.line.overlap C i j).value ⟨p,hi,hj⟩)
  regular i j p := ⟨_,(A.line.isOpen i).inter (A.line.isOpen j),p.property,
    A.line.g i j,A.line.hol i j,fun _ _ => rfl⟩
  add i j k p hi hj hk :=
    Additive.toMul.injective (Units.ext (A.line.coefficient_law i j k p.val ⟨⟨hi,hj⟩,hk⟩))

def classH := A.cycle.cohomology

theorem classH_tensor : (A.tensor B).classH = A.classH + B.classH := by
  refine A.cycle.class_sum B.cycle _ ⟨Prod.fst,fun _ _ h => h.1⟩
    ⟨Prod.snd,fun _ _ h => h.2⟩ ?_
  intro i j p hi hj
  exact Additive.toMul.injective (Units.ext rfl)

theorem classH_trivial : (trivial C).classH = 0 := by
  apply (trivial C).cycle.zero_iff.mpr
  refine ⟨fun _ => 0,fun _ _ p _ _ => ?_⟩
  change _ = (0 : AnalyticGerm.Star p.val) - 0
  rw [sub_zero]
  exact Additive.toMul.injective (Units.ext rfl)

def cochain : OrderedCech.Comparison.A (ambient X).sheaf A.cover 1 := fun t =>
  unitOf (meet (X := TopCat.of X) A.cover t) (A.line.g (t 0) (t 1))
    ((A.line.hol _ _).mono (fun _ h => ⟨h 0,h 1⟩))
    (fun x h => A.line.ne _ _ x ⟨h 0,h 1⟩)

theorem on_center :
    cm _ (multiplicative C).iso.hom 1
      (onC C (ambient X).sheaf A.cover 1 A.cochain) = A.cycle.edges := by
  funext t
  exact ((multiplicative C).restrict_value A.cochain t).trans
    (Subtype.ext (funext (fun _ => Additive.toMul.injective (Units.ext rfl))))

end Atlas
end AnalyticPicard

end
end ANNS.ChapterIV.SmoothCurve
