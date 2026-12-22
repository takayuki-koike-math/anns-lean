module

public import ANNS.ChapterIII.KazamaZeroSection

/-! # ANNS III.2.198. Realizing the base as the compact quotient of the punctured plane -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 945000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.BaseCurve

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) {x y : ℂ × ℂ}
variable {C D : Set ℂ}

abbrev unit_norm : ‖(1:ℂ)‖ = 1 := norm_one

/-- This realization of the base has no dependence on the fibre multiplier. -/
abbrev Curve := ↥(centre A unit_norm)

instance curve_compact : CompactSpace (Curve A) := isCompact_iff_compactSpace.mp
  (centre_compact A unit_norm)

theorem over_zero (z : ℂ) : π A unit_norm (z,0) ∈ centre A unit_norm := by
  by_cases p : z = 0
  · subst z
    have e : π A unit_norm (0,0) = π A unit_norm (1,0) := by
      rw [π,π_eq A unit_norm (x:=(1,0)) one_ne_zero]
      exact dite_eq_right (by exact fun h => h rfl)
    rw [e]
    exact (at_centre A unit_norm (x:=(1,0)) one_ne_zero).mpr rfl
  exact (at_centre A unit_norm (x:=(z,0)) p).mpr rfl

def q (z : ℂ) : Curve A := ⟨π A unit_norm (z,0),over_zero A z⟩

theorem q_eq (z : ℂ) : (q A z).val = π A unit_norm (z,0) := rfl

theorem q_fibres (hz : z ≠ 0) (hw : w ≠ 0) :
    q A z = q A w ↔ ∃ n : ℤ,a^n*z = w := by
  rw [Subtype.ext_iff,q_eq,q_eq,π_fibres A unit_norm (x:=(z,0)) (y:=(w,0)) hz hw]
  apply exists_congr
  intro n
  exact ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h (mul_zero _)⟩

theorem q_iter (n : ℤ) (hz : z ≠ 0) : q A (a^n*z) = q A z :=
  ((q_fibres A hz (mul_ne_zero (zpow_ne_zero n A.nz) hz)).mpr ⟨n,rfl⟩).symm

theorem q_inj (p : 0 < r) (j : R ≤ ‖a‖ * r) : InjOn (q A) (annulus r R) := by
  intro z hz w hw h
  exact congrArg Prod.fst (π_inj A unit_norm (x:=(z,0)) (y:=(w,0)) p j hz hw
    (congrArg Subtype.val h))

theorem q_repr (v : Curve A) : ∃ z : ℂ, A.h ≤ ‖z‖ ∧ ‖z‖ < A.top ∧ q A z = v := by
  rcases v with ⟨v,hv⟩
  obtain ⟨⟨z,w⟩,i,j,rfl⟩ := representative A unit_norm v
  have p : z ≠ 0 := norm_pos_iff.mp (A.hpos.trans_le i)
  have e : w = 0 := (at_centre A unit_norm (x:=(z,w)) p).mp hv
  subst w
  exact ⟨z,i,j,rfl⟩

theorem q_cont : ContinuousOn (q A) (starPlane : Set ℂ) := by
  have h : ContinuousOn (fun z : ℂ => π A unit_norm (z,0)) (starPlane : Set ℂ) :=
    (π_cont A unit_norm).comp
      (show Continuous (fun z : ℂ => (z,(0:ℂ))) from continuous_id.prodMk continuous_const).continuousOn
      (fun _ hz => star_mem.mp hz)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (continuousOn_iff_continuous_domRestrict.mp h).subtype_mk _

theorem q_open (h : IsOpen D) (i : D ⊆ (starPlane : Set ℂ)) : IsOpen (q A '' D) := by
  have e : q A '' D = Subtype.val ⁻¹' (π A unit_norm '' (D ×ˢ (univ : Set ℂ))) := by
    ext v
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(z,0),⟨hz,trivial⟩,rfl⟩
    rintro ⟨⟨z,w⟩,hx,b⟩
    have p : z ≠ 0 := star_mem.mp (i hx.1)
    have k : w = 0 := (at_centre A unit_norm (x:=(z,w)) p).mp (b.symm ▸ v.property)
    subst w
    exact ⟨z,hx.1,Subtype.ext b⟩
  rw [e]
  exact (π_open A unit_norm (h.prod isOpen_univ)
    (fun _ hx => star_mem.mp (i hx.1))).preimage continuous_subtypeVal

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
