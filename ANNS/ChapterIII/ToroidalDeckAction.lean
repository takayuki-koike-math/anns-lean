module

public import ANNS.ChapterIII.ToroidalRatios

/-! # ANNS III.2.202. Independence of the factor of automorphy from choices of frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ComplexGeometry ComplexTangent ComplexGeometry.AnalyticGeometry HolBundle
open Picard (Classes Z O c1 picIso c1_iff toPic)
attribute [local instance] OrderedCech.has_ext


namespace Multipliers
variable {X : Type} [TopologicalSpace X] {B : Atlas X} {I J : Type} {U : I → Opens X}
  {V : J → Opens X} {W D : Opens X} {z : X}
open FiberExpansion


variable {R : Windows a} {U : I → Opens (Space R θ)} {V : J → Opens (Space R θ)}

variable {C D : Cycle (structureAtlas R θ) U} {F G : Factor (periods a θ)}
variable {S : Frames C} {T : Frames D}


namespace Frames

theorem factor (hu : iSup U = ⊤) (S : Frames C) :
    ∃ F : Factor (periods a θ), S.Acts F := by
  choose m hm e using fun k => ratio hu (S.translate k) S
  have h (k : Lattice) (i : I) (x : E) (hi : proj R θ x ∈ U i) :
      S.t i (x + periods a θ k) = m k x * S.t i x := e k i x hi
  refine ⟨⟨m,hm,?_⟩,h⟩
  intro k l x
  let i := indexAt hu (proj R θ x)
  have hi : proj R θ x ∈ U i := index_mem hu _
  apply mul_right_cancel₀ (S.nz _ _ hi)
  rw [← h _ i _ hi,map_add,add_comm (periods a θ k),← add_assoc,h _ i _ (by rwa [proj_period]),
    h _ i _ hi,mul_assoc]

theorem cobordant (hu : iSup U = ⊤) {T : Frames C} (s : S.Acts F) (t : T.Acts G) :
    F.Cobordant G := by
  obtain ⟨b,hb,h⟩ := ratio hu S T
  refine ⟨b,hb,fun k x => ?_⟩
  let i := indexAt hu (proj R θ x)
  have hi : proj R θ x ∈ U i := index_mem hu _
  apply mul_right_cancel₀ (T.nz _ _ hi)
  rw [mul_assoc,← h i x hi,← s k i x hi,h _ _ (by rwa [proj_period]),t k i x hi,mul_assoc]

theorem change_frame (e : C.Equivalent D) (t : T.Acts G) :
    ∃ T' : Frames C,T'.Acts G := by
  obtain ⟨u,h,hc⟩ := e
  let B : Frames C := {
    t i x := u i (proj R θ x) * T.t i x
    hol i x hx := ((good_proj R θ _ _).mp ((h i).hol _ hx)).mul (T.hol _ _ hx)
    nz i x hx := mul_ne_zero ((h i).nz _ hx) (T.nz _ _ hx)
    change i j x hi hj := by rw [T.change i j x hi hj,← mul_assoc,← hc _ _ _ hi hj,mul_assoc] }
  refine ⟨B,fun k i x hi => ?_⟩
  simp only [B,proj_period,t k i x hi,mul_left_comm]

theorem cobordant_of_eq (hu : iSup U = ⊤) (s : S.Acts F) (t : T.Acts G)
    (h : C.bundle hu = D.bundle hu) : F.Cobordant G := by
  obtain ⟨T',e⟩ := change_frame (C.equiv_of_eq D hu h) t
  exact cobordant hu s e

end Frames

end Multipliers

end ANNS.ChapterIII.Kazama.Toroidal
