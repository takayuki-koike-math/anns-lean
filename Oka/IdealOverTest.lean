module

public import Oka.IdealOverQuotient

/-! Testing a comparison of two reductions on the original stalks, without a finiteness assumption. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealOver
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule IdealFamily JetInterpolation Ringed
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Ringed.Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)
variable {P P₁ : Ideals S} {Q Q₁ : Ideals R}

/-- Lifting modulo the target ideal and reflection of its multiples. -/
structure Modulo (P : Ideals S) (Q : Ideals R) : Prop where
  lift : ∀ y : G d N x, ∃ z : G c M (f x), stalkMap σ c d x v z - y ∈ part d Q N x
  reflect : ∀ z : G c M (f x), stalkMap σ c d x v z ∈ part d Q N x → z ∈ part c P M (f x)

variable (a : M ⟶ M') (b : N ⟶ N') (w : M' ⟶ push σ N')
variable (e : a ≫ w = v ≫ (direct σ).map b)
variable (i : Presents c P a) (j : Presents d Q b)

include e i j in
theorem bijective_iff :
    Function.Bijective (stalkMap σ c d x w) ↔ Modulo σ c d x v P Q := by
  have := i.1
  have := j.1
  have t := Ringed.natural σ c d x v a b w e
  constructor
  · intro k
    constructor
    · intro y
      obtain ⟨s,hs⟩ := k.2 (morph d x b y)
      obtain ⟨z,rfl⟩ := onto c (f x) a s
      refine ⟨z,(j.2 x _).mp ?_⟩
      rw [map_sub,← t,hs,sub_self]
    · intro z hz
      apply (i.2 (f x) z).mp
      apply k.1
      rw [t,(j.2 x _).mpr hz,map_zero]
  · intro k
    constructor
    · intro y z h
      obtain ⟨y,rfl⟩ := onto c (f x) a y
      obtain ⟨z,rfl⟩ := onto c (f x) a z
      apply sub_eq_zero.mp
      rw [← map_sub]
      apply (i.2 (f x) _).mpr
      apply k.reflect
      apply (j.2 x _).mp
      rw [← t,map_sub,map_sub,h,sub_self]
    · intro y
      obtain ⟨y,rfl⟩ := onto d x b y
      obtain ⟨z,hz⟩ := k.lift y
      have eq := (j.2 x _).mpr hz
      rw [map_sub,← t] at eq
      exact ⟨_,sub_eq_zero.mp eq⟩
end Oka.Grauert.IdealOver
