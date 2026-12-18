module

public import Oka.NormalizeRegular
public import Oka.NormalizePresentation
public import Oka.GrauertEmbedded
public import Oka.SteinFactorBasis

/-! Intrinsic models and regularity for locally analytic subsets of a finite dimensional space. -/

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
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable [FiniteDimensional ℂ V]

variable (h : ∀ z ∈ Z, AnalyticSetAt Z z)
include h

theorem subspace_atlas : Atlas (Stein.subspace Z) := by
  have := (Stein.locallyClosed h).locallyCompactSpace
  exact SteinFactor.atlas_iff_embeddings.mpr (embeddings (subspace_presentation h))

theorem subspace_model (x : Z) :
    ∃ k : V → Z, Model (Stein.subspace Z) Z Subtype.val k x := by
  have : Nonempty Z := ⟨x⟩
  obtain ⟨k,hk⟩ := Function.injective_iff_hasLeftInverse.mp
    (Subtype.val_injective : Function.Injective (Subtype.val : Z → V))
  refine ⟨k,Eventually.of_forall fun y => ?_⟩
  have e := param_of_presentation (subspace_presentation h) hk y
  rwa [Subtype.range_val] at e

theorem subspace_reg (x : Z) : x ∈ reg (Stein.subspace Z) ↔ x.val ∈ Third.smooth Z := by
  obtain ⟨_,m⟩ := subspace_model h x
  exact m.reg_iff

theorem subspace_hol (x : Z) (r : Z → ℂ) :
    Hol (Stein.subspace Z) x r ↔ ∃ g : V → ℂ, AnalyticAt ℂ g x.val ∧
      r =ᶠ[𝓝 x] g ∘ Subtype.val := by
  obtain ⟨_,m⟩ := subspace_model h x
  exact m.atPoint.represent r

omit h in
theorem open_reg_subspace (e : IsOpen Z) (x : Z) : x ∈ reg (Stein.subspace Z) := by
  have l : ∀ z ∈ Z, AnalyticSetAt Z z := by
    intro z hz
    exact ⟨0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      (e.eventually_mem hz).mono fun _ hi => iff_of_true hi (fun i => Fin.elim0 i)⟩
  exact (subspace_reg l x).mpr ⟨x.property,id,analyticAt_id,
    (e.eventually_mem x.property).mono fun _ hi => ⟨hi,fun _ => rfl⟩⟩
end Oka.Grauert.Normalize
