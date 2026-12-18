module

public import Oka.SupportTraceSupport

/-! A flasque sheaf restricts acyclically to any subspace meeting its support in a compact set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (h : ProperSupport f M)

include h in
theorem compact : IsCompact (part (Fiber f p) M) := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have e : Subtype.val '' part (Fiber f p) M = moduleSupport M ∩ f ⁻¹' {p} := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨hy,y.property⟩,fun hx => ⟨⟨x,hx.2⟩,hx.1,rfl⟩⟩
  rw [e]
  exact h.compact isCompact_singleton

variable [T2Space X]

theorem acyclic_part (Z : Set X) (a : IsCompact (part Z M))
    (k : TopCat.Sheaf.IsFlasque (under M)) (n : ℕ) :
    Subsingleton ((CompactTrace.inv Z (under M)).H (n+1)) := by
  let _ := isCompact_iff_compactSpace.mp a
  have j : Topology.IsClosedEmbedding (CompactTrace.incl (part Z M)) :=
    (part_closed M Z).isClosedEmbedding_subtypeVal
  have t := CompactTrace.soft Z (CompactSoft.flasque k)
  have v := (CompactTrace.soft (part Z M) t).acyclic n
  have e := ClosedSupport.cohomology j (supported M Z) (n+1)
  exact ⟨fun _ _ => e.injective (v.elim _ _)⟩

include h in
theorem acyclic (k : TopCat.Sheaf.IsFlasque (under M)) (n : ℕ) :
    Subsingleton (target f p M (n+1)) :=
  acyclic_part M (Fiber f p) (compact p M h) k n
end Oka.Grauert.SupportTrace
