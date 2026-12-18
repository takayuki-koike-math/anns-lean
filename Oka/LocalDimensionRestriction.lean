module

public import Oka.LocalDimensionStrata

/-! Fibre-dimensional jumps under open excision on the source and open base restriction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}

theorem jump_source (A : Functions X) (f : TopCat.of X ⟶ TopCat.of Y)
    (i : E ⊆ U) (q : ℕ) :
    jump (onOpen A U) (inclusion U ≫ f) (Subtype.val ⁻¹' E) q = jump A f E q := by
  rw [jump,stratum_source]
  ext y
  exact ⟨by rintro ⟨x,hx,rfl⟩; exact ⟨x.val,hx,rfl⟩,
    by rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,i hx.1⟩,hx,rfl⟩⟩

theorem jump_target (A : Functions X) (f : TopCat.of X ⟶ TopCat.of Y)
    (E : Set X) (V : Opens Y) (q : ℕ) :
    jump (onOpen A (pre f V)) (part f V) (Subtype.val ⁻¹' E) q =
      Subtype.val ⁻¹' jump A f E q := by
  rw [jump,stratum_target]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,hx,rfl⟩
  rintro ⟨x,hx,e⟩
  have t : x ∈ pre f V := show f x ∈ V by rw [e]; exact y.property
  exact ⟨⟨x,t⟩,hx,Subtype.ext e⟩

theorem fibre_target (f : TopCat.of X ⟶ TopCat.of Y) (E : Set X) (y : V) :
    Subtype.val ⁻¹' E ∩ Fiber (part f V) y =
      Subtype.val ⁻¹' (E ∩ Fiber f y.val) := by
  ext x
  exact and_congr_right fun _ => Subtype.ext_iff
end Oka.Grauert.LocalDimension
