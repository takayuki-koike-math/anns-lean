module

public import Oka.SteinFactorExtension

/-! Sections on the inverse image of an open set are constant on the connected fibres, even over a single sheet. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (hf : IsProperMap f)


structure Descent (A : Functions X) (j : TopCat.of X ⟶ TopCat.of W) : Prop where
  quotient : Topology.IsQuotientMap j
  constant : ∀ (P : Opens W) (s : Coeff A.R (pre j P)) (x y : pre j P),
    j x = j y → A.ev x s = A.ev y s

include a b g hf

theorem equal_values (s : Coeff A.R (pre f V)) (x y : pre f V)
    (h : point f x = point f y) : A.ev x s = A.ev y s := by
  have e := ((related a b g hf x y).mp h).2 V x.property y.property trivial trivial
    (action (Remmert.quotientMap A univ) _ s)
  exact (Remmert.value_map x trivial s).symm.trans (e.trans (Remmert.value_map y trivial s))

theorem descent : Descent A (π f) := by
  have := hausdorff a b g hf
  have := locally_compact a b g hf
  have := second_countable a b g hf
  refine ⟨quotient f,?_⟩
  intro P s x y e
  let w := π f x
  obtain ⟨D,_,hd,Q,hq,_,t,ht⟩ := local_extension (finite_out a b g hf)
    (show δ f w ∈ (⊤ : Opens Y) from trivial) (show w ∈ P from x.property) s
  have hy : π f y ∈ Q := e ▸ hq
  have h' : δ f (π f y) ∈ D := by rw [← e]; exact hd
  exact (ht ⟨x.val,hd⟩ hq x.property).symm.trans
    ((equal_values a b g hf (V := D) t ⟨x.val,hd⟩ ⟨y.val,h'⟩ e).trans
      (ht ⟨y.val,h'⟩ hy y.property))
end Oka.Grauert.SteinFactor
