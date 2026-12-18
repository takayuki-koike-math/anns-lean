module

public import Oka.TraceChangeModule

/-! Transport of the submodule of multiples and of surjectivity. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (p : Y)
variable {M N : SheafOfModules.{0} R}
variable (q : ℕ) (J : Ideal (StalkRing.stalk S p)) (v : M ⟶ N)

section
variable {A : Type} [Ring A] {H K : Type} [AddCommGroup H] [AddCommGroup K]
variable [Module A H] [Module A K]

theorem mem_transport (J : Ideal A) (e : H ≃ₗ[A] K) (x : H) :
    e x ∈ J • (⊤ : Submodule A K) ↔ x ∈ J • (⊤ : Submodule A H) := by
  have move {F G : Type} [AddCommGroup F] [AddCommGroup G] [Module A F] [Module A G]
      (a : F ≃ₗ[A] G) (y : F) (hy : y ∈ J • (⊤ : Submodule A F)) :
      a y ∈ J • (⊤ : Submodule A G) := by
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro z hz x _
      rw [map_smul]
      exact Submodule.smul_mem_smul hz Submodule.mem_top
    · intro b c hb hc
      rw [map_add]
      exact Submodule.add_mem _ hb hc
  refine ⟨fun h => ?_,move e x⟩
  simpa using move e.symm (e x) h
end

variable [T2Space X] (h : ProperSupport f M) (k : ProperSupport f N)
variable (c : ℂ →+* Coeff S ⊤)

theorem mem (P : Ideals S) (x : source σ c p M q) :
    let _ := TraceGerm.moduleAt σ p M q
    SupportTrace.equiv σ c p M h q x ∈ multiples σ p q (P p) M ↔
      x ∈ part c P (im σ M q) p := by
  let _ := StalkModule.structureAt c (im σ M q) p
  let _ := TraceGerm.moduleAt σ p M q
  exact mem_transport (P p) (TraceGerm.linear σ c p M h q) x

include h k in
theorem surjective :
    Function.Surjective (rightMap f p v q) ↔ Function.Surjective (leftMap σ c p v q) := by
  constructor
  · intro t x
    obtain ⟨y,hy⟩ := t (SupportTrace.equiv σ c p N k q x)
    obtain ⟨z,rfl⟩ := (SupportTrace.equiv σ c p M h q).surjective y
    exact ⟨z,(SupportTrace.equiv σ c p N k q).injective
      ((SupportTrace.natural σ c p h k v q z).trans hy)⟩
  intro t x
  obtain ⟨y,rfl⟩ := (SupportTrace.equiv σ c p N k q).surjective x
  obtain ⟨z,rfl⟩ := t y
  exact ⟨_,(SupportTrace.natural σ c p h k v q z).symm⟩
end Oka.Grauert.TraceChange
