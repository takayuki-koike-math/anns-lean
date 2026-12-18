module

public import Oka.SteinFactorBasis
public import Oka.GlobalConstants

/-! Scalar holomorphic germs on an abstract reduced space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]

/-- The germ of a total function comes from the given sheaf. Values far from p are irrelevant. -/
def Hol (A : Functions X) (p : X) (f : X → ℂ) : Prop :=
  ∃ U : Opens X, p ∈ U ∧ ∃ a : Coeff A.R U, ∀ y : U, A.ev y a = f y

theorem Hol.near (h : Hol A p f) : ∀ᶠ y in 𝓝 p, Hol A y f := by
  obtain ⟨U,hp,a,e⟩ := h
  exact Filter.Eventually.mono (U.isOpen.mem_nhds hp) fun y hy => ⟨U,hy,a,e⟩

theorem Hol.congr (h : Hol A p f) (e : f =ᶠ[𝓝 p] g) : Hol A p g := by
  obtain ⟨U,hp,a,t⟩ := h
  obtain ⟨s,hs,ho,h⟩ := mem_nhds_iff.mp e
  let D : Opens X := U ⊓ ⟨s,ho⟩
  have i : D ≤ U := inf_le_left
  refine ⟨D,⟨hp,h⟩,ρ A.R i a,fun y => ?_⟩
  rw [A.res,t]
  exact hs y.property.2

theorem Hol.continuousAt (h : Hol A p f) : ContinuousAt f p := by
  obtain ⟨U,hp,a,t⟩ := h
  have e : (fun y : U => A.ev y a) = (fun y : U => f y) := funext t
  have c := A.cont a
  rw [e] at c
  exact (continuousOn_iff_continuous_domRestrict.mpr c).continuousAt (U.isOpen.mem_nhds hp)

theorem glue (h : ∀ p ∈ U, Hol A p f) :
    ∃ a : Coeff A.R U, ∀ y : U, A.ev y a = f y := by
  apply A.glue
  intro p hp
  obtain ⟨D,hd,a,t⟩ := h p hp
  refine ⟨U ⊓ D,inf_le_left,⟨hp,hd⟩,ρ A.R inf_le_right a,fun y => ?_⟩
  rw [A.res,t]

theorem hol_of_section (a : Coeff A.R U) (hp : p ∈ U)
    (e : ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ U, A.ev ⟨y,hy⟩ a = f y) : Hol A p f := by
  obtain ⟨s,hs,ho,h⟩ := mem_nhds_iff.mp e
  let D : Opens X := U ⊓ ⟨s,ho⟩
  have i : D ≤ U := inf_le_left
  refine ⟨D,⟨hp,h⟩,ρ A.R i a,fun y => ?_⟩
  rw [A.res]
  exact hs y.property.2 (i y.property)
end Oka.Grauert.Normalize
