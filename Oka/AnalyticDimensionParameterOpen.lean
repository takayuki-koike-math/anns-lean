module

public import Oka.AnalyticDimensionParameters
public import Oka.FibreDimensionOpen

/-! A fixed system of parameters continues to isolate the nearby fibres on an analytic set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {d n : ℕ}

open AnalyticSpace AnalyticSpace.FibreDimension

theorem Parameters.near (a : Atlas A) (h : AnalyticSubset A E)
    (hp : p ∈ E) {s : Fin n → A.Global} (g : Parameters A E p s) :
    ∀ᶠ z in 𝓝 p, z ∈ E → Parameters A E z s := by
  let Z := ofReduced a
  let f := AnalyticSpace.Coordinates.morphism (X := Z) s
  have e (x y : X) : f.base x = f.base y ↔ A.tuple s x = A.tuple s y :=
    ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  have r (x : X) (hx : x ∈ E) : x ∉ onSet f E 1 ↔ Parameters A E x s := by
    rw [not_onSet_one f h hx]
    exact eventually_congr (Eventually.of_forall fun z =>
      imp_congr_right fun _ => imp_congr_left (e z x))
  have u : IsOpen ((onSet f E 1)ᶜ : Set X) := (onSet_analytic f h 1).closed.isOpen_compl
  filter_upwards [u.mem_nhds ((r p hp).mpr g)] with z hz hE
  exact (r z hE).mp hz

theorem open_localDim (a : Atlas A) (h : AnalyticSubset A E) (x : U) :
    localDim (onOpen A U) (Subtype.val ⁻¹' E) x = localDim A E x.val :=
  open_preimage (OpenPart.inclusion (X := ofReduced a) U) (OpenPart.immersion _) h x

theorem open_analytic (a : Atlas A) (h : AnalyticSubset A E) (U : Opens X) :
    AnalyticSubset (onOpen A U) (Subtype.val ⁻¹' E) :=
  analytic_preimage (OpenPart.inclusion (X := ofReduced a) U).hol h

theorem open_atlas (a : Atlas A) (U : Opens X) : Atlas (onOpen A U) :=
  (OpenPart.space (X := ofReduced a) U).atlas
end Oka.Grauert.AnalyticDimension
