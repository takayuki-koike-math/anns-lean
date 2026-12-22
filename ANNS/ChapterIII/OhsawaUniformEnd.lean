module

public import ANNS.ChapterIII.OhsawaNormalGrowth

/-! # ANNS III.2.192–193. From the normal direction on the collar to a uniform trace estimate. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1290000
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
open Atlas Atlas.Pure
variable {j : OpenPartialHomeomorph X (H n)}
open Serre
local notation "𝒪ₚ" b:arg Ω:arg => Atlas.open_pure b Ω
variable {τ : ℝ}
open scoped Bundle InnerProductSpace
set_option synthInstance.maxSize 65536
open Bidegree.FiberHodge
variable {m : Fundamental.Metric b} {D : H n →ₗ[ℂ] ℂ}

theorem collar_threshold {P : X → Prop} (k : IsCompact (closure (Ω : Set X)))
    (d : ContinuousOn φ Ω) (l : ∀ x ∈ Ω, φ x < 0)
    (u : ∀ x ∈ ∂₀ Ω, ∀ᶠ y in 𝓝 x, y ∈ Ω → P y) :
    ∃ a : ℝ, a < 0 ∧ ∀ x ∈ Ω, a < φ x → P x := by
  let V := interior {x | x ∈ Ω → P x}
  let K := closure (Ω : Set X) \ V
  have m : K ⊆ Ω := by
    intro x hx
    by_contra h
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (u x ⟨hx.1,by rwa [Ω.isOpen.interior_eq]⟩))
  have e : ∃ a : ℝ, a < 0 ∧ ∀ x ∈ K, φ x ≤ a := by
    rcases K.eq_empty_or_nonempty with t|t
    · exact ⟨-1,by norm_num,by simp [t]⟩
    obtain ⟨x,hx,r⟩ := (show IsCompact K from k.diff isOpen_interior).exists_isMaxOn t (d.mono m)
    exact ⟨_,l x (m hx),fun _ b => r b⟩
  obtain ⟨a,p,j⟩ := e
  refine ⟨a,p,fun y hy i => ?_⟩
  have b : y ∈ V := by_contra fun h => i.not_ge (j y ⟨subset_closure hy,h⟩)
  exact interior_subset b hy

theorem Equation.threshold (d : Equation A Ω ρ) (k : IsCompact (closure (Ω : Set X)))
    (τ : ℝ) :
    ∃ a : ℝ, a < 0 ∧ ∀ x ∈ Ω, a < profile (ρ x) → Large g (profile ∘ ρ) τ x :=
  collar_threshold (φ:=profile ∘ ρ) k
    (fun _ i => (d.real_comp i Hartogs.profile_smooth).continuousAt.continuousWithinAt)
    (fun _ i => profile_neg (d.thin _ i)) (fun _ e => d.normal g e τ)

theorem Equation.end_trace [T2Space X] (d : Equation A Ω ρ)
    (k : IsCompact (closure (Ω : Set X))) {m : Fundamental.Metric (𝒪ₚ b Ω)}
    (u : Adjusted (openMetric g Ω) (profile ∘ inside Ω ρ) (height ∘ inside Ω ρ) τ m) :
    EndTrace m := by
  obtain ⟨a,p,i⟩ := d.threshold g k τ
  obtain ⟨r,j,l⟩ := exists_between p
  refine ⟨profile ∘ inside Ω ρ,a,r,0,1/4,d.profile_smooth b,fun x =>
    (profile_neg (d.thin x.val x.property)).le,j,d.profile_levels b k l,by norm_num,?_⟩
  intro x hx
  apply u.trace (openMetric g Ω) (d.profile_smooth b)
  have e := Large.inside g (Ω:=Ω) (i x.val x.property hx) x.property
  rw [show profile ∘ inside Ω ρ = inside Ω (profile ∘ ρ) from rfl]
  exact e

theorem end_metric [T2Space X] (kg : g.Kahler) (h : LeviBoundary b Ω)
    (k : IsCompact (closure (Ω : Set X))) :
    ∃ m : Fundamental.Metric (𝒪ₚ b Ω), m.Complete ∧ m.Kahler ∧
      HodgeVolume.Dominates m (openMetric g Ω) ∧ EndTrace m := by
  obtain ⟨ρ,d⟩ := h.smooth.normalized k
  obtain ⟨_,m,u⟩ := d.metric g kg h k
  exact ⟨m,u.complete,u.kahler,u.dominates,d.end_trace g k u⟩

end ANNS.ChapterIII.Ohsawa.Hartogs
