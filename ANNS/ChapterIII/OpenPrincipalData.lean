module

public import ANNS.ChapterIII.PicardExactSequence
public import ANNS.ChapterIII.FiberCechDegreeOne

/-! # ANNS III.2, pp. 515 and 517–518. Holomorphic differences and the additive Cousin problem. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)



open LocalCoordinates

namespace OpenCurve

open Function OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison Descent
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

open Picard ANNS.ChapterIII.FiberExpansion.CechOne
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {ι : Type}
  {V : ι → Opens X} {P : ι → X → ℂ} {x : X}

/-- Local representatives, with no conditions on their point values at poles.
The functions themselves may have singularities. -/
def Compatible (M : Atlas X) (V : ι → Opens X) (P : ι → X → ℂ) : Prop :=
  ∀ i j x,x ∈ V i → x ∈ V j → M.Good (P j - P i) x

abbrev functions (M : Atlas X) := O M.object

def cochain (h : Compatible M V P) (i j : ι) :
    S (functions M).obj (V i ⊓ V j) :=
  M.ofGood _ (P j - P i) (fun x hx => h i j x hx.1 hx.2)

theorem closed (h : Compatible M V P) :
    d (functions M) V 1 (pairs (functions M) V (cochain h)) = 0 := by
  apply (closed_iff _).mpr
  intro i j k W hi hj hk
  rw [pairs_apply,pairs_apply,pairs_apply]
  apply Subtype.ext
  funext x
  change (P k x.val - P j x.val) - (P k x.val - P i x.val) +
    (P j x.val - P i x.val) = 0
  abel

theorem exact_cochain (ho : iSup V = ⊤) (h : Compatible M V P)
    (h0 : Subsingleton (Hs (functions M) 1)) :
    ∃ v,d (functions M) V 0 v = pairs (functions M) V (cochain h) := by
  apply (cl_zero_iff _ (closed h)).mp
  apply degree_one_inj _ ho
  exact h0.elim _ _

def regular (v : A (functions M) V 0) (i : ι) : X → ℂ :=
  Atlas.extend (A:=M) (point (functions M).obj V v i le_rfl)

theorem values (h : Compatible M V P) {v : A (functions M) V 0}
    (hv : d (functions M) V 0 v = pairs (functions M) V (cochain h))
    (i j : ι) (x : X) (hi : x ∈ V i) (hj : x ∈ V j) :
    P i x - regular v i x = P j x - regular v j x := by
  have he := delta_zero (functions M).obj V v i j
    (show V i ⊓ V j ≤ V i from inf_le_left) inf_le_right
  change coboundary (functions M).obj V 0 v = _ at hv
  rw [hv,pairs_apply] at he
  have eq : P j x - P i x = regular v j x - regular v i x := by
    unfold regular
    rw [Atlas.extend_eq _ ⟨x,hj⟩,Atlas.extend_eq _ ⟨x,hi⟩]
    exact congrArg (fun y : M.Ring (V i ⊓ V j) => y.val ⟨x,hi,hj⟩) he
  linear_combination -eq

theorem additive_cousin (ho : iSup V = ⊤) (h : Compatible M V P)
    (h0 : Subsingleton (Hs (functions M) 1)) :
    ∃ f : X → ℂ,∀ i x,x ∈ V i → M.Good (f - P i) x := by
  have ha (x : X) : ∃ i,x ∈ V i :=
    Opens.mem_iSup.mp (show x ∈ iSup V by rw [ho]; exact trivial)
  choose a ha using ha
  obtain ⟨v,hv⟩ := exact_cochain ho h h0
  refine ⟨fun y => P (a y) y - regular v (a y) y,fun i x hx => ?_⟩
  have hg : M.Good (regular v i) x := Atlas.extend_good _ hx
  apply (show M.Good (-(regular v i)) x from AnalyticAt.neg hg).congr
  filter_upwards [(V i).isOpen.mem_nhds hx] with y hy
  rw [Pi.neg_apply,Pi.sub_apply,values h hv (a y) i y (ha y) hy]
  ring

end OpenCurve

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
