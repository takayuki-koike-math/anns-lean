module

public import ANNS.ChapterIII.FiberScalarDegree

/-! # ANNS III.2.209. In an untwisted degree compare actual classes on two fiber regions via the global base group. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2160000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
open ComplexGeometry.AnalyticGeometry
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
variable (S : IsComplexSpace B.object) {i j : I} {m : ℕ}
variable (r : Radial A) (q : Radial D)
variable (l₀ : OrderedCech.Leray (Scalar.ab B S) U)
variable (f : Cocycle B a A F₁) (g : Cocycle B a D F₂) (e : Untwisted a n)

theorem scalar_boundary (t : Scalar.cycles B S U) (l : I → I → X → ℂ)
    (h : ∀ i j x, x ∈ U i → x ∈ U j → Scalar.entry B S t i j x = l i j x)
    (e : Untwisted a n) :
    (∃ v, Scalar.differential B S U 0 v = t.val) ↔ SolvableAt B a n l := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun i => Scalar.extend B S (Scalar.component B S v i),
      fun i _ hx => Scalar.good B S _ hx,?_⟩
    intro i j x hi hj
    specialize h i j x hi hj
    rw [Scalar.entry_eq B S t hi hj] at h
    rw [e i j x hi hj,one_mul]
    have d := Scalar.delta_values B S v i j ⟨x,hi,hj⟩
    rw [hv] at d
    exact (congrArg₂ (fun a b : ℂ => a - b)
      (Scalar.extend_eq B S (Scalar.component B S v j) ⟨x,hj⟩)
      (Scalar.extend_eq B S (Scalar.component B S v i) ⟨x,hi⟩)).trans (d.symm.trans h)
  rintro ⟨s,hs,he⟩
  refine ⟨Scalar.vertices B S (U := U) (fun i => Scalar.make B S _ (s i) (hs i)),?_⟩
  apply Scalar.ext_one
  intro i j y
  have g := h i j y y.property.1 y.property.2
  rw [Scalar.entry_eq B S t y.property.1 y.property.2] at g
  rw [Scalar.delta_values,Scalar.vertices_apply,Scalar.vertices_apply]
  specialize he i j y y.property.1 y.property.2
  rw [e i j y y.property.1 y.property.2,one_mul] at he
  exact he.trans g.symm

theorem degree_eq (hu : iSup U = ⊤) (ha : Closed a) :
    Scalar.globalClass B S l₀ (degree S r f e) =
      Scalar.globalClass B S l₀ (degree S q g e) ↔
      f.coefficientClass hu ha r n = g.coefficientClass hu ha q n := by
  rw [Scalar.globalClass_eq,f.coefficient_eq hu ha g r q n]
  refine scalar_boundary S (degree S r f e - degree S q g e) _ ?_ e
  intro i j x hi hj
  rw [← degree_value S r f e hi hj,← degree_value S q g e hi hj,
    Scalar.entry_eq B S _ hi hj,Scalar.entry_eq B S _ hi hj,Scalar.entry_eq B S _ hi hj]
  rfl

theorem degree_zero (hu : iSup U = ⊤) (ha : Closed a) :
    Scalar.globalClass B S l₀ (degree S r f e) = 0 ↔ f.coefficientClass hu ha r n = 0 := by
  rw [Scalar.globalClass_zero,f.coefficient_zero hu ha r n]
  exact scalar_boundary S _ _ (fun _ _ _ hi hj => degree_value S r f e hi hj) e

end ANNS.ChapterIII.FiberExpansion.Overlap

