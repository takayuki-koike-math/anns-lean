module

public import Oka.DimensionVanishingAvoid

/-! Local vanishing on compact subsets of a Stein chart with discrete support fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVanishing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan SiteSections Resolution
variable {X : Type} [TopologicalSpace X] {k : ℕ} {C K L E F G : Set X}
variable {U V W : Opens X} {t : X → Fin k → ℂ} {D B : Fin k → Set ℂ}
variable {A : Functions X} [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {M : SheafOfModules.{0} R}
variable (J : InjectiveResolution M) (T : Thickening R A) (m : Coherent R M)

include T m

theorem one_window (v : SteinOpen A V) (a : Coordinates A V t)
    (l : ∀ x ∈ V, x ∈ moduleSupport M → x ∈ C)
    (h : Window V C t U) : U ≤ V ∧ Above J U k := by
  obtain ⟨E,⟨ce,F,B,cf,e,b,g⟩,rfl⟩ := h
  have c : IsClosed (block C t B) := g.symm ▸ ce.union cf
  have ei : outside V ce ⊓ outside V cf = outside V c := by
    ext x
    change (x ∈ V ∧ x ∉ E) ∧ (x ∈ V ∧ x ∉ F) ↔ x ∈ V ∧ x ∉ block C t B
    rw [g,mem_union]
    tauto
  have eu : outside V ce ⊔ outside V cf = V := by
    ext x
    change (x ∈ V ∧ x ∉ E) ∨ (x ∈ V ∧ x ∉ F) ↔ x ∈ V
    have di : x ∈ E → x ∉ F := fun i => Set.disjoint_left.mp e i
    tauto
  refine ⟨fun _ i => i.1,part J (V := outside V cf) ?_ ?_⟩
  · rw [eu]
    exact acyclic_above J (Perfect.acyclic T m v) _
  · rw [ei]
    exact whole J T m v a b c l

theorem chart (v : SteinOpen A V) (a : Coordinates A V t)
    (h : IsCompact C) (c : ContinuousOn t C) (f : DiscreteFibres C t)
    (l : ∀ x ∈ V, x ∈ moduleSupport M → x ∈ C)
    (r : IsCompact K) (i : K ⊆ V) {n : ℕ} (b : k ≤ n+1) :
    Near J K n := by
  apply near_of_basis J
  intro U mU
  obtain ⟨s,Ω,w,e,g⟩ := windows h c f r i mU
  let P := V ⊓ s.inf Ω
  have z : Above J P k :=
    DimensionVanishing.finite J (Window V C t)
      (acyclic_above J (Perfect.acyclic T m v) _)
      (fun _ => one_window J T m v a l)
      (fun _ _ h₁ h₂ => Window.union h₁ h₂) s Ω (fun j _ => w j)
  have y : Carries M P U := fun x j sx => g ⟨j,l x j.1 sx⟩
  exact ⟨P ⊓ U,fun _ j => ⟨e j,mU j⟩,inf_le_right,carried J y.restrict inf_le_left (z n b)⟩
end Oka.Grauert.DimensionVanishing
