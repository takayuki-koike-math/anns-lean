module

public import ANNSUedaBridge.Ueda81LinearCriterion

/-! # ANNS IV.8.1. Using the defining systems of (311) as input to IV.8.1. -/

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
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

variable [T2Space X]

theorem normal_coefficient (A : System C J Ω) (i j : J) (p : C)
    (hi : p ∈ A.W i) (hj : p ∈ A.W j) :
    A.normalExtension.coefficient i j p.val ⟨hi,hj⟩ = scalar p.val (A.transition i j p.val) := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  exact A.eventually_transition i j _ ⟨hi,hj⟩

def coordinateSection (A : System C J Ω) (i : J) (n : ℕ) :
    S (A.normalExtension.patches C i) n :=
  representativeSection ⟨_,A.isOpen i,fun p => p.property,A.coord i,A.holomorphic i⟩ n

/-- The defining equations themselves give the images of the flat frames. -/
def coordinateImages (ho : A.Order m) : A.normalExtension.JetSection C m := by
  refine ⟨fun i => A.coordinateSection i m,?_⟩
  intro i j p hi hj
  rw [normal_coefficient A i j p hi hj]
  exact (Ideal.Quotient.eq.mpr (ho i j p.val ⟨p.property,hi,hj⟩)).symm.trans (map_mul _ _ _)

theorem coordinateImages_cut (ho : A.Order m) (l : n ≤ m) :
    (coordinateImages ho).cut l = coordinateImages (ho.mono l) := by
  apply Line.JetSection.ext
  intro i
  apply Subtype.ext
  funext p
  rfl

/-- The flat presentation of the conormal bundle induced by a system
of order at least one. All data come from the given system. -/
def flatData (ha : A.Order 1) : FlatData C J where
  V := A.domain
  cover := A.covers
  line := A.normalExtension
  locally_constant := A.locally_constant
  unit_norm := A.unit_norm
  first := coordinateImages ha
  vanishes i p hi := by
    change Ideal.Quotient.mk (ideal C p.val ^ (0+1)) (germ A.toCover i p.val hi) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa only [zero_add,pow_one] using germ_mem A.toCover i p.val ⟨p.property,hi⟩
  spans i p hi g hg := by
    have gen : ideal C p.val = Ideal.span {germ A.toCover i p.val hi} :=
      (A.generates i p.val ⟨p.property,hi⟩).symm
    rw [gen,Ideal.mem_span_singleton'] at hg
    obtain ⟨a,rfl⟩ := hg
    exact ⟨a,map_mul (Ideal.Quotient.mk (ideal C p.val ^ 2)) a (germ A.toCover i p.val hi)⟩

def fromEquations (ho : A.Order (n+1)) :
    (flatData (ho.mono (Nat.succ_pos n))).DefiningJet n :=
  ⟨coordinateImages ho,coordinateImages_cut ho (Nat.succ_pos n)⟩

/-- No choice of further charts is needed to pass from (311) to the
sheaf-morphism statement. -/
def definingMap (ho : A.Order (n+1)) :
    (flatData (ho.mono (Nat.succ_pos n))).DefiningMap n :=
  FlatData.DefiningMap.ofJet (fromEquations ho)

theorem self_represents (ho : A.Order (n+1)) :
    FlatData.Represents (definingMap ho).toJet A id := by
  rw [definingMap,FlatData.DefiningMap.toJet_ofJet]
  exact ⟨fun _ => Subset.rfl,fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩

end System

end
end ANNS.ChapterIV.SmoothCurve
