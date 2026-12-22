module

public import ANNS.ChapterIII.ToroidalFrames

/-! # ANNS III.2.202. The ratio between two lifted frames is an entire unit -/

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


variable {C D : Cycle (structureAtlas R θ) U} {q : E → ℂ}

def indexAt {U : I → Opens X} (hu : iSup U = ⊤) (z : X) : I :=
  (Opens.mem_iSup.mp (show z ∈ iSup U by rw [hu]; trivial)).choose

theorem index_mem {U : I → Opens X} (hu : iSup U = ⊤) (z : X) :
    z ∈ U (indexAt hu z) :=
  (Opens.mem_iSup.mp (show z ∈ iSup U by rw [hu]; trivial)).choose_spec

theorem agglomerate (hu : iSup U = ⊤) (s : I → E → ℂ)
    (h : ∀ i x,proj R θ x ∈ U i → AnalyticAt ℂ (s i) x)
    (l : ∀ i x,proj R θ x ∈ U i → s i x ≠ 0)
    (e : ∀ i j x,proj R θ x ∈ U i → proj R θ x ∈ U j → s i x = s j x) :
    ∃ b, HolUnit b ∧ ∀ i x,proj R θ x ∈ U i → b x = s i x := by
  let b (x : E) := s (indexAt hu (proj R θ x)) x
  have eq (i : I) (x : E) (hx : proj R θ x ∈ U i) : b x = s i x :=
    e _ _ x (index_mem hu _) hx
  refine ⟨b,⟨fun x => ?_,fun x => l _ _ (index_mem hu _)⟩,eq⟩
  let i := indexAt hu (proj R θ x)
  have k : proj R θ x ∈ U i := index_mem hu _
  apply (h i x k).congr
  filter_upwards [(proj_quotient R θ).continuous.continuousAt.eventually
    ((U i).isOpen.eventually_mem k)] with y hy
  exact (eq i y hy).symm

namespace Frames

theorem ratio (hu : iSup U = ⊤) (S T : Frames C) :
    ∃ b, HolUnit b ∧ ∀ i x,proj R θ x ∈ U i → S.t i x = b x * T.t i x := by
  have he (i j : I) (x : E) (hi : proj R θ x ∈ U i) (hj : proj R θ x ∈ U j) :
      S.t i x / T.t i x = S.t j x / T.t j x := by
    rw [S.change i j x hi hj,T.change i j x hi hj,
      mul_div_mul_left _ _ ((C.unit i j).nz _ ⟨hi,hj⟩)]
  obtain ⟨b,hb,e⟩ := agglomerate hu (fun i x => S.t i x / T.t i x)
    (fun i x hx => (S.hol i x hx).div (T.hol i x hx) (T.nz i x hx))
    (fun i x hx => div_ne_zero (S.nz i x hx) (T.nz i x hx)) he
  exact ⟨b,hb,fun i x hx => (div_eq_iff (T.nz i x hx)).mp (e i x hx).symm⟩

def translate (S : Frames C) (k : Lattice) : Frames C where
  t i x := S.t i (x + periods a θ k)
  hol i x hx := (S.hol i (x + periods a θ k) (by rwa [proj_period])).comp (f:=fun y => y + periods a θ k) (analyticAt_id.add analyticAt_const)
  nz i x hx := S.nz i (x + periods a θ k) (by rwa [proj_period])
  change i j x hi hj := by
    rw [S.change i j (x + periods a θ k) (by rwa [proj_period]) (by rwa [proj_period]),proj_period]

def Acts (S : Frames C) (F : Factor (periods a θ)) : Prop :=
  ∀ k i x,proj R θ x ∈ U i → S.t i (x + periods a θ k) = F.value k x * S.t i x

end Frames

end Multipliers

end ANNS.ChapterIII.Kazama.Toroidal
