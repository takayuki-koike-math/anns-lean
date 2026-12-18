module

public import Oka.CurveStalkResolution
public import Oka.LinearReduction

/-! Local index of a coherent sheaf. The excess in the minimal number of generators equals the dimension of parameter torsion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}
variable (c : Coordinate B)
open ComplexStalk PowerBound Presentation
variable [Fintype I] [Fintype J]


theorem index_of_resolution {s : I → Sec N U} {t : J → Sec (tuples B.R I) V}
    (hu : p ∈ U) (hv : p ∈ V) (he : ShortLinear (matrix c t hv) (matrix c s hu)) :
    FiniteDimensional ℂ ↥(mult c N p).ker ∧
      Fintype.card I + defect c N p = Fintype.card J + size c N p := by
  have fi : FiniteDimensional ℂ (Fibre c (tuples B.R I) p) := finite c (tuples_finite c).1 p
  have fj : FiniteDimensional ℂ (Fibre c (tuples B.R J) p) := finite c (tuples_finite c).1 p
  rw [← tuples_rank (I := I) c p,← tuples_rank (I := J) c p]
  exact LinearReduction.index he (matrix_mult c t hv) (matrix_mult c s hu) (tuples_injective c p)

theorem finite_defect (h : Coherent B.R N) (p : Y) :
    FiniteDimensional ℂ ↥(mult c N p).ker := by
  obtain ⟨U,V,W,i,j,hw,I,J,fI,fJ,s,t,_,he⟩ := resolution c h p
  exact (index_of_resolution c _ _ (he p hw)).1

theorem defect_eq_zero_iff (h : Coherent B.R N) (p : Y) :
    defect c N p = 0 ↔ Function.Injective (mult c N p) := by
  have := finite_defect c h p
  exact Module.finrank_zero_iff.trans
    (Submodule.subsingleton_iff_eq_bot.trans LinearMap.ker_eq_bot)

def rank (N : SheafOfModules.{0} B.R) (p : Y) := size c N p - defect c N p

theorem local_index (h : Coherent B.R N) (p : Y) :
    ∃ (V : Opens Y), p ∈ V ∧ ∀ y ∈ V, size c N y = rank c N p + defect c N y := by
  obtain ⟨U,V,W,i,j,hw,I,J,fI,fJ,s,t,_,he⟩ := resolution c h p
  obtain ⟨P,hp,r,_,hP⟩ := generic c h p
  obtain ⟨x,hx,hn⟩ := c.other (show p ∈ P ⊓ W from ⟨hp,hw⟩)
  have hl := (index_of_resolution c _ _ (he x hx.2)).2
  rw [defect_zero c (hP x hx.1 hn).2] at hl
  have h0 := (index_of_resolution c _ _ (he p hw)).2
  refine ⟨W,hw,?_⟩
  intro y hy
  have hy' := (index_of_resolution c _ _ (he y hy)).2
  unfold rank
  omega

theorem size_eq_rank_add_defect (h : Coherent B.R N) (p : Y) :
    size c N p = rank c N p + defect c N p := by
  obtain ⟨V,hv,he⟩ := local_index c h p
  exact he p hv

theorem rank_locally_constant (h : Coherent B.R N) : IsLocallyConstant (rank c N) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  obtain ⟨V,hv,he⟩ := local_index c h p
  filter_upwards [V.isOpen.mem_nhds hv] with y hy
  exact Nat.add_right_cancel ((size_eq_rank_add_defect c h y).symm.trans (he y hy))

end Oka.Grauert.Curve
