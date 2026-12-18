module

public import Oka.NormalizeDescentChart
public import Oka.NormalizeModification
public import Oka.FiniteLocus

/-! The non-isomorphism locus of a proper surjective holomorphic map. -/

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

open Locality

/-- Local isomorphism over a whole neighbourhood of a point of the base. -/
def IsoNear (_ : Grauert.Map B A j) (p : X) : Prop :=
  ∃ U : Opens X, p ∈ U ∧ Function.Surjective (part j U) ∧
    Chart (onOpen B (pre j U)) (onOpen A U) (part j U)

theorem IsoNear.single (h : IsoNear u p) : (Fiber j p).Subsingleton := by
  obtain ⟨U,hp,_,e⟩ := h
  intro y hy z hz
  have i : j y = p := hy
  have k : j z = p := hz
  exact congrArg Subtype.val (e.emb.injective (a₁ := ⟨y,show j y ∈ U by rwa [i]⟩)
    (a₂ := ⟨z,show j z ∈ U by rwa [k]⟩) (Subtype.ext (i.trans k.symm)))

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (c : Atlas B) (u : Grauert.Map B A j)
variable (l : IsProperMap j) (t : Function.Surjective j)
include a c l t

/-- Only the one fibre over p needs to be finite. -/
theorem isoNear_iff : IsoNear u p ↔ DescendsAt u p ∧ (Fiber j p).Finite := by
  constructor
  · intro b
    have z := b.single.finite
    obtain ⟨U,hp,_,e⟩ := b
    exact ⟨chart_descends u t e hp,z⟩
  rintro ⟨d,k⟩
  let D : Opens X := ⟨(descentFailure u)ᶜ,(failure_analytic a c l u).closed.isOpen_compl⟩
  let U := D ⊓ Fibres.finiteLocus u c a l
  have b : ∀ x ∈ U, DescendsAt u x := fun _ i => not_not.mp i.1
  exact ⟨U,⟨fun i => i d,k⟩,(full_open t b).onto,chart_of_descent t l b (fun _ i => i.2)⟩
end Oka.Grauert.Normalize
