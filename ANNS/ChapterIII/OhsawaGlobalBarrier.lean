module

public import ANNS.ChapterIII.OhsawaChartBarrier

/-! # ANNS III.2.192. A single lower bound including the radial derivative term throughout the domain. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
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

theorem interior_bound (p : A.RealCOn ∞ φ Ω) (q : A.RealCOn ∞ ψ Ω) (m : x ∈ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, y ∈ Ω → BarrierAt g φ ψ C y := by
  have ha := b.admitted x
  have u := b.mem x
  have w := (b.coord x).map_source u
  obtain ⟨C,j,l⟩ := interior_227 (g.property.2 (b.coord x) ha _ w) (g.in_frame ha w)
    ((Atlas.realC_iff ha u).mp (p _ m)) ((Atlas.realC_iff ha u).mp (q _ m))
  refine ⟨C,j,?_⟩
  filter_upwards [(b.coord x).open_source.mem_nhds u,
    ((b.coord x).continuousAt u).eventually l] with y t e k
  exact barrier_at g ha t (p _ k) (q _ k) e

theorem Equation.boundary_bound (d : Equation A Ω ρ) (h : LeviBoundary b Ω) (m : x ∈ ∂₀ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, y ∈ Ω → BarrierAt g (profile ∘ ρ) (height ∘ ρ) C y := by
  have ha := b.admitted x
  have u := b.mem x
  have w := (b.coord x).map_source u
  obtain ⟨C,j,l⟩ := local_227 (g.property.2 (b.coord x) ha _ w) (g.in_frame ha w)
    (real_near_coord (d.signed x m).smooth ha u)
    (d.regular m ha u) (d.nonnegative h m ha u)
  refine ⟨C,j,?_⟩
  filter_upwards [(b.coord x).open_source.mem_nhds u,
    ((b.coord x).continuousAt u).eventually l] with y t e k
  exact barrier_at g ha t (d.real_comp k profile_smooth) (d.real_comp k height_smooth)
    (e (by rw [Function.comp_apply,(b.coord x).left_inv t];exact d.thin _ k))

theorem compact_bound {P : ℝ → X → Prop} (k : IsCompact (closure (Ω : Set X)))
    (i : ∀ a c : ℝ, 0 ≤ a → a ≤ c → ∀ x, P a x → P c x)
    (h : ∀ x ∈ closure (Ω : Set X),
      ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ y in 𝓝 x, y ∈ Ω → P c y) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ y ∈ Ω, P c y := by
  obtain ⟨c,u,t⟩ := uniform_near (P:=fun c y => y ∈ Ω → P c y) k
    (fun _ _ z l y h m => i _ _ z l y (h m)) h
  exact ⟨c,u,fun y m => (t y (subset_closure m)).self_of_nhds m⟩

theorem Equation.global_bound (d : Equation A Ω ρ) (h : LeviBoundary b Ω)
    (k : IsCompact (closure (Ω : Set X))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Ω, BarrierAt g (profile ∘ ρ) (height ∘ ρ) C y := by
  apply compact_bound (P:=BarrierAt g (profile ∘ ρ) (height ∘ ρ)) k
    (fun _ _ _ l _ e => BarrierAt.mono g l e)
  intro x m
  by_cases e : x ∈ Ω
  · exact interior_bound g (fun _ j => d.real_comp j profile_smooth)
      (fun _ j => d.real_comp j height_smooth) e
  exact d.boundary_bound g h ⟨m,by rwa [Ω.isOpen.interior_eq]⟩

end ANNS.ChapterIII.Ohsawa.Hartogs
