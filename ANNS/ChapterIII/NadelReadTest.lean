module

public import ANNS.ChapterIII.NadelDescribes
public import ANNS.ChapterIII.ComplementPairing

/-! # ANNS III.2.135. Dual test functions for the scalar coefficient currents -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem read_action {D : Opens (H m)} (T : Field (Current D) m) (ψ : Test D)
    (J : Index p m) (K : Index q m) :
    action D T (ψ ⊗ₜ[ℂ] complementary (code J K)) = readCoeff J K T ψ := by
  induction T using TensorProduct.inductionOn with
  | tmul t v =>
    rw [action_basic,read_density,readCoeff_apply]
    rfl
  | add _ _ e h => rw [map_add,LinearMap.add_apply,e,h,map_add]; rfl

variable {d : P.Inside ⊤}
    (hc : IsCompact S) (hd : S ⊆ d.val.base)

def densityTest {v : Tests P p q} (hv : Supported v.val S) (u : Tests P p q) :
    Test d.val.domain where
  toFun := clip d (densityRead g h d v u)
  contDiff' := (densityRead_fn g h hv u).contDiff hc hd
  hasCompactSupport' := (densityRead_fn g h hv u).compact hc hd
  tsupport_subset' := by
    refine (closure_minimal ?_ (image_compact hc hd).isClosed).trans (image_sub hd)
    intro z hz
    exact Classical.byContradiction fun hn => hz ((densityRead_fn g h hv u).zero_out hn)

omit [MeasurableSpace X] [BorelSpace X] in
theorem unit_cut (b : A.Pure n) (hc : IsCompact S) (hd : S ⊆ d.val.base) :
    ∃ c : Cut d, ∀ y ∈ S,c.val y = 1 := by
  let := b.charted
  let := b.real ∞
  have : LocallyCompactSpace X := A.locallyCompact
  obtain ⟨L,hL,he,hk⟩ := exists_compact_between hc d.val.base.isOpen hd
  obtain ⟨f,hf,hs,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,H n) (n := ⊤) hc.isClosed he
  have hu : tsupport (⇑f) ⊆ L := closure_minimal
    (fun y hy => Classical.byContradiction fun hn => hy (hs y hn)) hL.isClosed
  exact ⟨⟨f,Hodge.smooth_weight P b f.contMDiff,HasCompactSupport.intro hL hs,hu.trans hk⟩,
    fun _ hy => (hf.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds⟩


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
