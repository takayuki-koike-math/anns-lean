module

public import Oka.NormalizeRepresentWeak
public import Oka.NormalizeDenominator

/-! The conductor consists precisely of the germs clearing every weakly holomorphic germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]

theorem conductor_iff (a : Atlas A) (h : p ∈ U) (s : Coeff A.R U) :
    germ A.R h s ∈ conductorIdeal A p ↔
      ∀ f, Weak A p f → ∃ g, Hol A p g ∧ g =ᶠ[𝓝[reg A] p] sectionFn A U s * f := by
  rw [conductorIdeal,Conductor.lower_iff]
  constructor
  · intro t f hf
    obtain ⟨V,k,r,e⟩ := weak_represent a hf
    have i : RepresentsWeak a (germ (imageRing A) k r) f := ⟨V,k,r,rfl,e⟩
    exact ((RepresentsWeak.scalar a h s).mul i).range_iff.mp (t _)
  intro t z
  obtain ⟨V,_,k,r,rfl⟩ := StalkRing.repr z h
  have i : RepresentsWeak a (germ (imageRing A) k r) (descend a r) :=
    ⟨V,k,r,rfl,EventuallyEq.rfl⟩
  exact ((RepresentsWeak.scalar a h s).mul i).range_iff.mpr (t _ (descend_weak a r k))

theorem Clears.mem_conductor (a : Atlas A) (h : p ∈ U) (s : Coeff A.R U)
    (t : Clears A p (sectionFn A U s)) : germ A.R h s ∈ conductorIdeal A p :=
  (conductor_iff a h s).mpr t.divide
end Oka.Grauert.Normalize
