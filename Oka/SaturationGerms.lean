module

public import Oka.SaturationAdjunction
public import Oka.JetInterpolationDiscrete

/-! Stalk description of the closure operator. Equality on all stalks detects equality of saturated submodules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E F Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)
variable (b : Atlas B) (H : IsStein B) (hM : Coherent S M)
variable (hs : Coherent S (SheafOfModules.unit S))

abbrev localSpan (p : Y) := Uniformity.spanOf c (family P) p

theorem local_mono {P Q : Submodule (Coeff S ⊤) (Sec M ⊤)} (e : P ≤ Q) (p : Y) :
    localSpan c P p ≤ localSpan c Q p :=
  Uniformity.subfamily c (family Q) (fun t : P => ⟨t.val,e t.property⟩) p

theorem element {s : Sec M ⊤} (h : s ∈ P) (p : Y) :
    atPoint c M p s ∈ localSpan c P p := Uniformity.family_mem c (family P) trivial ⟨s,h⟩

include D b hM

theorem stalk_eq (p : Y) : Uniformity.stalkImage c (associated P) p = localSpan c P p := by
  rw [associated,Uniformity.hull_eq D c b _ hM]
  exact Uniformity.stalk_range c (family P) p

theorem mem (s : Sec M ⊤) :
    s ∈ saturate P ↔ ∀ y, atPoint c M y s ∈ localSpan c P y := by
  refine (Uniformity.germ_test c (associated P) s).trans ?_
  simp only [stalk_eq D c P b hM,atPoint]
  exact ⟨fun h y => h y trivial,fun h y _ => h y⟩

theorem same_span (p : Y) : localSpan c (saturate P) p = localSpan c P p := by
  rw [← stalk_eq D c (saturate P) b hM,retract,stalk_eq D c P b hM]

theorem compare :
    saturate P ≤ saturate Q ↔ ∀ y, localSpan c P y ≤ localSpan c Q y := by
  constructor
  · intro h y
    rw [← same_span D c P b hM y,← same_span D c Q b hM y]
    exact local_mono c h y
  intro h s hs
  exact (mem D c Q b hM s).mpr (fun y => h y ((mem D c P b hM s).mp hs y))
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

include c in
theorem coherent : Coherent S (associated P).toSheafOfModules :=
  Uniformity.hull_coherent D c b _ hM

end Oka.Grauert.Saturation
