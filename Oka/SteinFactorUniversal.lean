module

public import Oka.SteinFactorization

/-! The universal property with respect to holomorphic maps to spaces finite over the base. -/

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
variable {j : TopCat.of X ⟶ TopCat.of W} {k : TopCat.of W ⟶ TopCat.of Y}
variable {P Q : Opens W} {w : W}


def comparison (j : TopCat.of X ⟶ TopCat.of W)
    (h : ∀ x y, point f x = point f y → j x = j y) :
    TopCat.of (Middle f) ⟶ TopCat.of W := by
  have e : (fun z => j (select z)) ∘ (point f) = j :=
    funext fun _ => h _ _ (point_select _)
  exact TopCat.ofHom ⟨fun z => j (select z),(quotient f).continuous_iff.mpr
    (by rw [e]; exact j.hom.continuous)⟩

theorem triangle (h : ∀ x y, point f x = point f y → j x = j y) :
    π f ≫ comparison j h = j := by
  ext1 x
  exact h _ _ (point_select _)

theorem unique {r s : TopCat.of (Middle f) ⟶ TopCat.of W}
    (e : π f ≫ r = π f ≫ s) : r = s := by
  ext1 z
  obtain ⟨x,rfl⟩ := (quotient f).surjective z
  exact congrArg (fun t : TopCat.of X ⟶ TopCat.of W => t x) e

theorem point_constant [T1Space W] (hk : ∀ y, (Fiber k y).Finite)
    (e : j ≫ k = f) : ∀ x y, point f x = point f y → j x = j y := by
  intro x y h
  let z := point f y
  let P := Fiber (π f) z
  let Q := Fiber k (out z)
  have hi (t : P) : j t ∈ Q := by
    change k (j t) = out z
    have e' : k (j t) = f t := congrArg (fun l : TopCat.of X ⟶ TopCat.of Y => l t) e
    exact e'.trans (congrArg out t.property)
  let u := fun t : P => (⟨j t,hi t⟩ : Q)
  have hu : Continuous u := (j.hom.continuous.comp continuous_subtypeVal).subtype_mk _
  have : Finite Q := (hk (out z)).to_subtype
  have : ConnectedSpace P := isConnected_iff_connectedSpace.mp (connected z)
  let a : P := ⟨x,h⟩
  let b : P := ⟨y,rfl⟩
  have c := isPreconnected_univ.image u hu.continuousOn
  have H := c.subset_connectedComponent (mem_image_of_mem u (mem_univ b))
    (mem_image_of_mem u (mem_univ a))
  rw [connectedComponent_eq_singleton] at H
  exact congrArg (fun t : Q => t.val) (show u a = u b from H)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (hf : IsProperMap f)
include a b g hf

theorem universal [T1Space W] (u : Map A C j) (hk : ∀ y, (Fiber k y).Finite)
    (e : j ≫ k = f) : ∃! r : TopCat.of (Middle f) ⟶ TopCat.of W,
      Nonempty (Map (functions a b g hf) C r) ∧ π f ≫ r = j ∧ r ≫ k = δ f := by
  let r := comparison j (point_constant hk e)
  have t : π f ≫ r = j := triangle _
  have v : Map A C (π f ≫ r) := t.symm ▸ u
  refine ⟨r,⟨⟨(descent a b g hf).descended r v⟩,t,unique ?_⟩,fun y hy => unique (hy.2.1.trans t.symm)⟩
  rw [← Category.assoc,t,e,factor]
end Oka.Grauert.SteinFactor
