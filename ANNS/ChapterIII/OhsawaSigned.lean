module

public import ANNS.ChapterIII.OhsawaLocalBarrier
public import ANNS.ChapterIII.NemirovskiRegular
public import ANNS.ChapterIII.OhsawaPointDensity
public import ANNS.ChapterIII.HypersurfacePull
public import ANNS.ChapterIII.LeviChange

/-! # ANNS III.2.192. Oriented smooth defining germs and the two Levi conditions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2440000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}
open Nemirovski
variable {Ω : Opens X} {ρ σ : X → ℝ} {y : X} {a : OpenPartialHomeomorph X (H n)}
local notation "∂₀" Ω:arg => frontier (Ω : Set X)

structure Signed (A : Atlas X) (Ω : Opens X) (ρ : X → ℝ) (x : X) : Prop where
  edge : x ∈ ∂₀ Ω
  smooth : ∀ᶠ y in 𝓝 x, A.RealCAt ∞ ρ y
  regular : RegularPoint A ρ x
  side : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ ρ y < 0
  zero : ∀ᶠ y in 𝓝 x, y ∈ ∂₀ Ω ↔ ρ y = 0

theorem Signed.value (h : Signed A Ω ρ x) : ρ x = 0 :=
  h.zero.self_of_nhds.mp h.edge

theorem Signed.near (h : Signed A Ω ρ x) :
    ∀ᶠ y in 𝓝 x, y ∈ ∂₀ Ω → Signed A Ω ρ y := by
  filter_upwards [h.smooth.eventually_nhds,h.regular.near h.smooth.self_of_nhds,
    h.side.eventually_nhds,h.zero.eventually_nhds] with y a b c d e
  exact ⟨e,a,b,c,d⟩

theorem real_near_coord (d : ∀ᶠ y in 𝓝 x, A.RealCAt ∞ ρ y)
    (ha : A.Admits ⟨n,a⟩) (m : x ∈ a.source) :
    Near ⊤ (ρ ∘ a.symm) (a x) := by
  filter_upwards [(a.tendsto_symm m).eventually d,
    a.open_target.eventually_mem (a.map_source m)] with z hz t
  have k : ContDiffAt ℝ ∞ (ρ ∘ a.symm) (a (a.symm z)) :=
    (Atlas.realC_iff ha (a.map_target t)).mp hz
  rwa [a.right_inv t] at k

theorem Signed.chart (h : Signed A Ω ρ x) (ha : A.Admits ⟨n,a⟩) (m : x ∈ a.source) :
    Defines (a.symm ⁻¹' (∂₀ Ω)) 2 (ρ ∘ a.symm) (a x) := by
  refine ⟨by rw [mem_preimage,a.left_inv m];exact h.edge,
    ?_,(a.tendsto_symm m).eventually h.zero,h.regular.chart h.smooth.self_of_nhds ha m⟩
  exact (real_near_coord h.smooth ha m).mono fun _ y =>
    ContDiffAt.of_le (show ContDiffAt ℝ ∞ _ _ from y) (by simp)

def LeviGood (b : A.Pure n) (ρ : X → ℝ) (x : X) : Prop :=
  TangentialNonnegative (ρ ∘ (b.coord x).symm) (b.coord x x)

def LeviSome (b : A.Pure n) (ρ : X → ℝ) (x : X) : Prop :=
  ∃ v ∈ tangent (ρ ∘ (b.coord x).symm) (b.coord x x),
    0 < Hypersurface.form (ρ ∘ (b.coord x).symm) (b.coord x x) v v

def SmoothBoundary (A : Atlas X) (Ω : Opens X) : Prop :=
  ∀ x ∈ ∂₀ Ω, ∃ ρ, Signed A Ω ρ x

def LeviBoundary (b : A.Pure n) (Ω : Opens X) : Prop :=
  ∀ x ∈ ∂₀ Ω, ∃ ρ, Signed A Ω ρ x ∧ LeviGood b ρ x

def PositivePoint (b : A.Pure n) (Ω : Opens X) : Prop :=
  ∃ x ρ, Signed A Ω ρ x ∧ LeviSome b ρ x

theorem LeviBoundary.smooth (h : LeviBoundary b Ω) : SmoothBoundary A Ω := by
  intro x m
  obtain ⟨ρ,s,_⟩ := h x m
  exact ⟨ρ,s⟩

end ANNS.ChapterIII.Ohsawa.Hartogs
