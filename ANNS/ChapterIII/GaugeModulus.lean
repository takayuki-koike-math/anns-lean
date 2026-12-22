module

public import ANNS.ChapterIII.UnitModulus

/-! # ANNS III.2.130. A holomorphic zero-cochain trivialising a circle cocycle has a global log modulus -/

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

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

namespace FlatLines
open Plurisubharmonic.Poles
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
open scoped Classical
set_option synthInstance.maxHeartbeats 260000

variable {ι : Type} {O : ι → Opens R.space} {c : Comparison.A (loc R) O 1}
    {b : Comparison.A (hol R) O 0}

def gauge (R : LocRingSpC) {ι : Type} {O : ι → Opens R.space}
    (b : Comparison.A (hol R) O 0) (i : ι) : UnitSec R (O i) :=
  point (hol R).obj O b i le_rfl

theorem edge_inclusion (c : Comparison.A (loc R) O 1) (i j : ι) (hi : W ≤ O i) (hj : W ≤ O j) :
    edge (hol R).obj O (cm O (inclusion R) 1 c) i j hi hj =
      (inclusion R).hom.app (op W) (edge (loc R).obj O c i j hi hj) := by
  have hk : W ≤ meet O ![i,j] := by
    intro p hp k
    fin_cases k
    · exact hi hp
    · exact hj hp
  exact (ConcreteCategory.congr_hom ((inclusion R).hom.naturality (homOfLE hk).op) (c ![i,j])).symm

theorem gauge_relation (hb : d (hol R) O 0 b = cm O (inclusion R) 1 c)
    (i j : ι) (hi : W ≤ O i) (hj : W ≤ O j) (p : W) :
    valAt R (gauge R b j) ⟨p.val,hj p.property⟩ =
      phase R (edge (loc R).obj O c i j hi hj) p *
        valAt R (gauge R b i) ⟨p.val,hi p.property⟩ := by
  have h := delta_zero (hol R).obj O b i j hi hj
  change edge _ _ (d _ _ _ _) _ _ _ _ = _ at h
  rw [hb,edge_inclusion,← point_res,← point_res (hol R) O b i hi] at h
  rw [← valAt_res _ hj p,← valAt_res _ hi p,← valAt_inclusion,← valAt_add]
  exact congrArg (fun t ↦ valAt R t p) (sub_eq_iff_eq_add.mp h.symm)

theorem gauge_norm (hb : d (hol R) O 0 b = cm O (inclusion R) 1 c)
    (i j : ι) (p : R.space) (hi : p ∈ O i) (hj : p ∈ O j) :
    ‖valAt R (gauge R b j) ⟨p,hj⟩‖ = ‖valAt R (gauge R b i) ⟨p,hi⟩‖ := by
  have e := gauge_relation hb i j (inf_le_left : O i ⊓ O j ≤ O i) inf_le_right ⟨p,hi,hj⟩
  rw [e,norm_mul,phase_norm,one_mul]

include h in
theorem gauge_constant [CompactSpace R.space] (ho : iSup O = ⊤)
    (hb : d (hol R) O 0 b = cm O (inclusion R) 1 c) (i : ι) :
    IsLocallyConstant (valAt R (gauge R b i)) := by
  have cov : ∀ x : R.space, ∃ j, x ∈ O j := fun x ↦
    Opens.mem_iSup.mp (by rw [ho]; trivial)
  choose j hj using cov
  let v := fun x ↦ logNorm (valAt R (gauge R b (j x)) ⟨x,hj x⟩)
  have e (l : ι) (x : O l) : v x.val = logNorm (valAt R (gauge R b l) x) :=
    logNorm_eq.mpr (gauge_norm hb _ _ x.val x.property (hj x.val))
  refine unit_phase_local h _ (v := v) ?_ (e i)
  intro p _
  refine (unit_log h (gauge R b (j p)) p (hj p)).congr ?_
  filter_upwards [(O (j p)).isOpen.mem_nhds (hj p)] with q hq
  exact congrArg logNorm (extension_val _ ⟨q,hq⟩) |>.trans (e _ ⟨q,hq⟩).symm

end FlatLines

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
