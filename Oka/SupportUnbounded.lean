module

public import Oka.SupportFibreRank
public import Oka.AdicFiniteSupport

/-! A numerical dichotomy on each fibre part of a proper support. In the infinite case the first direct-image dimensions contain a full tail of the natural numbers. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportedFibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Remmert Fibres
variable {Z E : Set X} {U' W' : Opens X}

open Serre
variable (a : Atlas A)
variable (b : Atlas B) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y]
open ComplexStalk
variable (M) (hf : ProperSupport f M) (hM : Coherent R M)


include a b hc hf hM in
theorem infinite_iff_unbounded : (moduleSupport M ∩ Fiber f p).Infinite ↔
    ∀ k : ℕ, ∃ N : SheafOfModules.{0} R, Coherent R N ∧
      moduleSupport N ⊆ moduleSupport M ∩ Fiber f p ∧ k ≤ stalkRank u c p N := by
  constructor
  · intro hi k
    obtain ⟨F,_,h,_,hN,hs,e⟩ := every_rank u M a b c p hc hf hM hi k
    exact ⟨relativeIdeal T h,hN,hs,(Nat.le_add_left k _).trans_eq e.symm⟩
  · intro h he
    obtain ⟨N,_,hs,hk⟩ := h 1
    have ho : OverPoint f p N := fun _ hx => (hs hx).2
    have hz := Adic.finite_support N (he.subset hs) 0
    let e := Canonical.ambient u.σ ho 1 c
    have h₀ : Subsingleton (G c (Parameter.image u N 1) p) :=
      ⟨fun x y => e.injective (hz.elim _ _)⟩
    have hr : stalkRank u c p N = 0 := Module.finrank_zero_of_subsingleton
    exact Nat.not_succ_le_zero _ (hk.trans_eq hr)
end Oka.Grauert.SupportedFibres
