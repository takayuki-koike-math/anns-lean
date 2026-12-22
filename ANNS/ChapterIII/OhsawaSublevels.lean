module

public import ANNS.ChapterIII.OhsawaOpenBarrier

/-! # ANNS III.2.192. Compactness of the proper sublevels of the height and profile. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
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

theorem Equation.rho_levels (d : Equation A Ω ρ)
    (k : IsCompact (closure (Ω : Set X))) (p : t < 0) :
    IsCompact {x : Ω | inside Ω ρ x ≤ t} := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have e : (Subtype.val : Ω → X) '' {x : Ω | inside Ω ρ x ≤ t} =
      closure (Ω : Set X) ∩ {x | ρ x ≤ t} := by
    ext x
    constructor
    · rintro ⟨y,m,rfl⟩
      exact ⟨subset_closure y.property,m⟩
    rintro ⟨l,(m : ρ x ≤ t)⟩
    have u : x ∈ Ω := by
      by_contra b
      exact (m.trans_lt p).ne (d.zero ⟨l,by rwa [Ω.isOpen.interior_eq]⟩)
    exact ⟨⟨x,u⟩,m,rfl⟩
  rw [e]
  exact k.inter_right (isClosed_le (real_cont d.smooth) continuous_const)

theorem Equation.bounded_above (d : Equation A Ω ρ)
    (k : IsCompact (closure (Ω : Set X))) {u : ℝ → ℝ}
    (s : Continuous (u ∘ inside Ω ρ)) (e : ∀ᶠ r in 𝓝[<] (0:ℝ), t < u r) :
    IsCompact {x : Ω | (u ∘ inside Ω ρ) x ≤ t} := by
  obtain ⟨a,p,b⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp e
  apply (d.rho_levels k p).of_isClosed_subset (isClosed_le s continuous_const)
  intro x h
  exact le_of_not_gt fun l => (b (show inside Ω ρ x ∈ Ioo a 0 from
    ⟨l,(d.thin x x.property).1⟩)).not_ge h

theorem Equation.profile_levels (b : A.Pure n) (d : Equation A Ω ρ)
    (k : IsCompact (closure (Ω : Set X))) (p : t < 0) :
    IsCompact {x : Ω | (profile ∘ inside Ω ρ) x ≤ t} :=
  d.bounded_above k (real_cont (d.profile_smooth b)) (profile_limit.eventually (lt_mem_nhds p))

theorem Equation.exhausts [T2Space X] (b : A.Pure n) (d : Equation A Ω ρ)
    (k : IsCompact (closure (Ω : Set X))) (t : ℝ) :
    IsCompact (closure {x : Ω | (height ∘ inside Ω ρ) x < t}) := by
  have l := real_cont (d.height_smooth b)
  apply (d.bounded_above k l (height_limit.eventually
    (eventually_gt_atTop t))).of_isClosed_subset isClosed_closure
  exact closure_minimal (fun x (h : (height ∘ inside Ω ρ) x < t) => le_of_lt h) (isClosed_le l continuous_const)

end ANNS.ChapterIII.Ohsawa.Hartogs
