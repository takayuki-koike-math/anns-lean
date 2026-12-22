module

public import ANNSUedaBridge.LayerSheaf

/-! # ANNS IV.6.13. The appropriate power of a local equation gives a section. -/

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
open Line.InfinitesimalLayer
namespace Center.Layer
set_option maxHeartbeats 240000
set_option Elab.async false
variable {J : Type} {Ω : Set X} {U V W : Opens C} {n : ℕ} {p : C}


open Opposite Oka.Grauert
attribute [local instance] module

variable (A : Cover C J Ω) (i : J)

def patch : Opens C :=
  ⟨Subtype.val ⁻¹' A.domain i,(A.isOpen i).preimage continuous_subtypeVal⟩

def equation : Representative (E := ℂ × ℂ) C (patch A i) :=
  ⟨A.domain i,A.isOpen i,fun q => q.property,A.coord i,A.holomorphic i⟩

def generator (n : ℕ) : H (patch A i) n := by
  let b := representativeSection (equation A i) (n+1)
  let a := b^(n+1)
  refine ⟨a.val,(degree_test _).mpr ⟨a.property,?_⟩⟩
  intro q
  have e : FormalCoefficient.quotient q.val (n+1)
      (germ A i q.val.val q.property ^ (n+1)) = a.val q :=
    (map_pow (FormalCoefficient.quotient q.val (n+1)) _ _).trans (map_pow (evaluation C (n+1) (patch A i) q) b (n+1)).symm
  exact (lower_eq_zero _ _).mpr ⟨_,Ideal.pow_mem_pow (germ_mem A i _ ⟨q.val.property,q.property⟩) _,e⟩

theorem generator_value (n : ℕ) (q : patch A i) :
    (generator A i n).val q = FormalCoefficient.quotient q.val (n+1)
      (germ A i q.val.val q.property ^ (n+1)) := by
  let b := representativeSection (equation A i) (n+1)
  exact (map_pow (evaluation C (n+1) (patch A i) q) b (n+1)).trans
    (map_pow (FormalCoefficient.quotient q.val (n+1)) _ _).symm

end Center.Layer

end
end ANNS.ChapterIV.SmoothCurve
