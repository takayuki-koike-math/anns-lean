module

public import Oka.NormalizeDescentFactors
public import Oka.NormalizeFactorProper
public import Oka.NormalizeIsomorphismLocus

/-! A local isomorphism factors as local isomorphisms when the first map is surjective. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable {T : Type} [TopologicalSpace T] {C : Functions T}
variable {l : TopCat.of Y ⟶ TopCat.of T} {k : TopCat.of T ⟶ TopCat.of X}
variable {v : Grauert.Map B C l} {w : Grauert.Map C A k} {z : T}

variable (a : Atlas A) (b : Atlas B) (c : Atlas C)
variable (v : Grauert.Map B C l) (w : Grauert.Map C A k)

theorem single_right (d : (Fiber j p).Subsingleton)
    (e : l ≫ k = j) (s : Function.Surjective l) : (Fiber k p).Subsingleton := by
  intro x hx y hy
  obtain ⟨r,rfl⟩ := s x
  obtain ⟨t,rfl⟩ := s y
  rw [← e] at d
  exact congrArg l (d hx hy)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable [T2Space T] [LocallyCompactSpace T] [SecondCountableTopology T]

include a b c in
theorem IsoNear.factors (d : IsoNear u p) (h : IsProperMap j) (t : Function.Surjective j)
    (e : l ≫ k = j) (s : Function.Surjective l) :
    IsoNear w p ∧ ∀ x, k x = p → IsoNear v x := by
  have r : Function.Surjective k := Function.Surjective.of_comp (g := l)
    (show Function.Surjective (l ≫ k) by rwa [e])
  have i := single_right d.single e s
  have f := ((isoNear_iff a b u h t).mp d).1
  refine ⟨(isoNear_iff a c w (proper_right e h s) r).mpr
    ⟨f.right e v w s,i.finite⟩,?_⟩
  rintro x rfl
  refine (isoNear_iff c b v (proper_left e h) s).mpr ⟨f.left e v w i,?_⟩
  apply d.single.finite.subset
  intro y hy
  rw [← e]
  exact congrArg k (show l y = x from hy)

include a b c in
theorem IsoNear.comp (d : IsoNear w p) (i : ∀ x, k x = p → IsoNear v x)
    (g : IsProperMap l) (h : IsProperMap k) (s : Function.Surjective l)
    (t : Function.Surjective k) : IsoNear (v.comp w) p := by
  have m := ((isoNear_iff a c w h t).mp d).1
  have n (x : T) (hx : k x = p) := ((isoNear_iff c b v g s).mp (i x hx)).1
  have z : (Fiber (l ≫ k) p).Subsingleton := by
    intro y hy z hz
    exact (i (l z) hz).single (show l y = l z from d.single hy hz) rfl
  exact (isoNear_iff a b (v.comp w) (h.comp g) (t.comp s)).mpr
    ⟨m.comp h.isClosedMap n s,z.finite⟩
end Oka.Grauert.Normalize
