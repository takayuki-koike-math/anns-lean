module

public import Oka.FibreClopenExtension

/-! Connected components of supported fibres are detected by local direct-image functions. Their numbers are locally uniformly bounded. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibrePairs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Remmert Fibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E : Set X} {p : Y} {x y : X} {U W : Opens X} {V D : Opens Y}
variable {I : Type} [Fintype I]


abbrev components (Z : Set X) (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) :=
  ConnectedComponents (points Z f p)

def rep (q : components Z f p) : points Z f p :=
  (ConnectedComponents.surjective_coe q).choose

theorem mk_rep (q : components Z f p) : ConnectedComponents.mk (rep q) = q :=
  (ConnectedComponents.surjective_coe q).choose_spec

theorem character_injective [T2Space X] [NormalSpace X] [T1Space Y]
    (a : Atlas A) (hz : IsClosed Z) (hf : IsProperMap (fun x : Z => f x.val)) (p : Y) :
    Function.Injective (fun q : components Z f p => character a (rep q)) := by
  intro x y e
  rw [← mk_rep x,← mk_rep y]
  exact connected_of_agree hz hf _ _ ((character_iff a _ _).mp e)

theorem component_bound [T2Space X] [NormalSpace X] [T1Space Y]
    (a : Atlas A) (hz : IsClosed Z) (hf : IsProperMap (fun x : Z => f x.val)) (p : Y)
    [FiniteDimensional ℂ (algebra a f Z p)] :
    Finite (components Z f p) ∧ Nat.card (components Z f p) ≤ Module.finrank ℂ (algebra a f Z p) := by
  have : Finite (algebra a f Z p →ₐ[ℂ] ℂ) :=
    (linearIndependent_algHom_toLinearMap ℂ (algebra a f Z p) ℂ).finite
  have hi := character_injective a hz hf p
  exact ⟨Finite.of_injective _ hi,(Nat.card_le_card_of_injective _ hi).trans
    (card_algHom_le_finrank ℂ (algebra a f Z p) ℂ)⟩

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f)
variable (hz : AnalyticSubset A Z) (hf : IsProperMap (fun x : Z => f x.val))
include a b g hz hf

theorem finite_dimensional (p : Y) : FiniteDimensional ℂ (algebra a f Z p) := by
  obtain ⟨_,h,_,t⟩ := bounded a g (generators a b g hz hf) p
  exact (t p h).1

theorem connected_iff (x y : points Z f p) :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔ Agree A f Z x.val y.val :=
  let _ := finite_dimensional a b g hz hf p
  ⟨agree_of_connected a x y,connected_of_agree hz.closed hf x y⟩

theorem locally_bounded (p : Y) :
    ∃ (V : Opens Y) (_ : p ∈ V) (m : ℕ), ∀ q ∈ V,
      Finite (components Z f q) ∧ Nat.card (components Z f q) ≤ m := by
  obtain ⟨V,hv,m,t⟩ := bounded a g (generators a b g hz hf) p
  refine ⟨V,hv,m,fun q hq => ?_⟩
  obtain ⟨hd,he⟩ := t q hq
  obtain ⟨h,j⟩ := component_bound a hz.closed hf q
  exact ⟨h,j.trans he⟩

theorem finite (p : Y) : Finite (components Z f p) := by
  obtain ⟨_,h,_,t⟩ := locally_bounded a b g hz hf p
  exact (t p h).1
end Oka.Grauert.FibrePairs
