module

public import Oka.NormalizeEmbedded
public import Oka.NormalizeIntegrallyClosed
public import Oka.NormalizeExceptional

/-! Identification of normality in an analytic model and in an embedded subspace. -/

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

theorem Model.normal_iff (m : Model A Z u v p) (a : Atlas A) :
    NormalAt A p ↔ Function.Surjective
      (algebraMap (Third.LocalRing Z (u p)) (Third.WeakLocal Z (u p))) := by
  rw [normalAt_iff_surjective a]
  constructor
  · intro h b
    obtain ⟨s,rfl⟩ := (m.imageEquiv a).surjective b
    obtain ⟨r,rfl⟩ := h s
    exact ⟨_,(m.scalar a r).symm⟩
  intro h b
  obtain ⟨s,e⟩ := h (m.imageEquiv a b)
  obtain ⟨r,rfl⟩ := m.baseEquiv.surjective s
  exact ⟨r,(m.imageEquiv a).injective ((m.scalar a r).trans e)⟩

theorem subspace_normal (h : ∀ z ∈ Z, AnalyticSetAt Z z) (x : Z) :
    NormalAt (Stein.subspace Z) x ↔ Function.Surjective
      (algebraMap (Third.LocalRing Z x.val) (Third.WeakLocal Z x.val)) := by
  obtain ⟨_,m⟩ := subspace_model h x
  exact m.normal_iff (subspace_atlas h)

theorem open_normal_subspace (e : IsOpen Z) : Normal (Stein.subspace Z) :=
  fun x => regular_normal (open_reg_subspace e x)
end Oka.Grauert.Normalize
