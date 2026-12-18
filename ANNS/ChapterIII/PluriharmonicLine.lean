module

public import ANNS.ChapterIII.AtlasPrimitive
public import ANNS.ChapterIII.RiemannSurfaces

/-! # ANNS III.2.79. Open subsets of the complex line in the atlas and ordinary derivative conventions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Metric

theorem anti_line {u : ℂ → ℂ} {z : ℂ} : line.AntiholomorphicAt u z ↔ AntiAt u z := line_good

theorem split_line {u : ℂ → ℂ} {W : Set ℂ} : line.SplitOn u W ↔ Splits W u := by
  constructor
  · rintro ⟨g,k,hg,hk,he⟩
    exact ⟨g,k,fun _ hz ↦ line_good.mp (hg _ hz),fun _ hz ↦ anti_line.mp (hk _ hz),he⟩
  rintro ⟨g,k,hg,hk,he⟩
  exact ⟨g,k,fun _ hz ↦ line_good.mpr (hg _ hz),fun _ hz ↦ anti_line.mpr (hk _ hz),he⟩

theorem pluri_line {u : ℂ → ℂ} {W : Set ℂ} (ho : IsOpen W) :
    line.PluriharmonicOn u W ↔ On W u := by
  constructor
  · intro h z hz
    obtain ⟨_,hz',hv,_,_,hs⟩ := h.split_near ho hz
    exact (split_line.mp hs).onSet hv _ hz'
  intro h z hz
  obtain ⟨_,hr,_,hs⟩ := h.local_split ho hz
  exact (split_line.mpr hs).pluri isOpen_ball _ (mem_ball_self hr)

theorem lift_pluri (A : Atlas X) {p : Y → X} (hp : IsLocalHomeomorph p)
    {u : X → ℂ} {y : Y} :
    (Lift.atlas A hp).PluriharmonicAt (u ∘ p) y ↔ A.PluriharmonicAt u (p y) := by
  refine ⟨fun h ↦ ?_,fun h ↦ h.comp (Lift.projection A hp y)⟩
  have hh : (Lift.atlas A hp).PluriharmonicAt (u ∘ p) (hp.localInverseAt y (p y)) := by
    rw [hp.localInverseAt_apply_self]
    exact h
  apply (hh.comp (Lift.inverse A hp y hp.apply_self_mem_localInverseAt_source)).congr
  filter_upwards [(hp.localInverseAt y).open_source.mem_nhds hp.apply_self_mem_localInverseAt_source]
    with z hz
  exact congrArg u (hp.apply_localInverseAt_of_mem hz)

theorem plane_good {W : Opens ℂ} {u : ℂ → ℂ} {z : W} :
    (planeOpen W).Good (fun y ↦ u y) z ↔ AnalyticAt ℂ u z := by
  let h := W.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  exact ⟨fun e ↦ line_good.mp (Lift.reflects line h z u e),
    fun e ↦ (line_good.mpr e).comp (Lift.projection line h z)⟩

theorem plane_pluri {W : Opens ℂ} {u : ℂ → ℂ} :
    (planeOpen W).PluriharmonicOn (fun y ↦ u y) univ ↔ On W u := by
  let h := W.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  rw [← pluri_line W.isOpen]
  exact ⟨fun e z hz ↦ (lift_pluri line h).mp (e ⟨z,hz⟩ (mem_univ _)),
    fun e z _ ↦ (lift_pluri line h).mpr (e _ z.property)⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
