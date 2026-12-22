module

public import ANNS.ChapterIII.SerreSmoothSchwartz
public import ANNS.ChapterIII.DolbeaultTopologicalGroups

/-! # ANNS III.2.132. Schwartz property for global forms and closed forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
variable {P : Presentation A V r} (C : FormTopology.Cover P) (p q : ℕ)
open ANNS.NonnegativeCohomology DolbeaultQuotient

theorem global_schwartz : IsSchwartz (C.Global p q) := by
  have h : IsSchwartz (C.Family p q) := schwartz_pi fun j =>
    schwartz_pi fun _ => schwartz_pi fun _ => schwartz_pi fun _ =>
      open_smooth_schwartz (C.chart j).domain.isOpen
  exact h.inducing ⟨C.jetMap p q,(C.induced p q).continuous⟩ (C.induced p q)

theorem cycles_schwartz : IsSchwartz (cycles (delta (C.differential p)) q) :=
  (global_schwartz C p q).submodule _

end ANNS.ChapterIII.SupportDuality
