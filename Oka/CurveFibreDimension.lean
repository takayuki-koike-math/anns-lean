module

public import Oka.CurveFibreKernel

/-! Dimension of the stalk modulo the coordinate. Upper semicontinuity and the frame criterion for finite type modules. -/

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
open ComplexStalk PowerBound
variable [Fintype I] {s : I → Sec N U}


def fibreBasis (hp : p ∈ U) (hs : Spans s p) (h : Minimal s p) :
    (I → ℂ) ≃ₗ[ℂ] Fibre c N p :=
  LinearEquiv.ofBijective (fromRows c s hp) ⟨injective c hp hs h,onto c hp hs⟩

theorem size_le (hp : p ∈ U) (hs : Spans s p) :
    size c N p ≤ Fintype.card I :=
  (LinearMap.finrank_le_finrank_of_surjective (onto c hp hs)).trans_eq (Module.finrank_pi ℂ)

theorem size_eq (hp : p ∈ U) (hs : Spans s p) (h : Minimal s p) :
    size c N p = Fintype.card I :=
  (fibreBasis c hp hs h).finrank_eq.symm.trans (Module.finrank_pi ℂ)

theorem finite (h : N.IsFiniteType) (p : Y) : FiniteDimensional ℂ (Fibre c N p) := by
  obtain ⟨U,hp,I,fI,s,hs⟩ := generating h p
  exact Module.Finite.of_surjective (fromRows c s hp) (onto c hp (spans_of_generates hs p))

theorem minimal_iff (hp : p ∈ U) (hs : Spans s p) :
    Minimal s p ↔ size c N p = Fintype.card I := by
  refine ⟨size_eq c hp hs,fun he => ?_⟩
  by_contra hn
  obtain ⟨V,i,hv,a,ha,r,hr⟩ := not_minimal hn
  have ht := size_le c hp (Spans.drop hs c.atlas hv ha r hr)
  exact (smaller r).not_ge (he ▸ ht)

theorem rank_criterion (hs : Generates N s) :
    Frame s ↔ ∀ y ∈ U, size c N y = Fintype.card I := by
  constructor
  · intro h y hy
    exact size_eq c hy (spans_of_generates hs y) (Independent.minimal (h.independent y))
  · intro hr
    refine ⟨hs,?_⟩
    intro V i a ha
    funext j
    apply B.ext
    intro x
    rw [Pi.zero_apply,map_zero]
    exact (minimal_iff c (i x.property) (spans_of_generates hs x.val)).mpr
      (hr x.val (i x.property)) i x.property a ha j

theorem upper (h : N.IsFiniteType) (p : Y) :
    ∃ U : Opens Y, p ∈ U ∧ ∀ y ∈ U, size c N y ≤ size c N p := by
  obtain ⟨U,hp,I,fI,s,hs,ha⟩ := minimal_generators c.atlas h p
  rw [size_eq c hp (spans_of_generates hs p) ha]
  exact ⟨U,hp,fun y hy => size_le c hy (spans_of_generates hs y)⟩

theorem free_iff (h : N.IsFiniteType) (p : Y) (r : ℕ) :
    FreeNear N p r ↔ ∃ U : Opens Y, p ∈ U ∧ ∀ y ∈ U, size c N y = r := by
  constructor
  · rintro ⟨U,hp,I,fi,s,rfl,hs⟩
    exact ⟨U,hp,(rank_criterion c hs.1).mp hs⟩
  · rintro ⟨V,hv,he⟩
    obtain ⟨U,hp,I,fi,s,hs,ha⟩ := minimal_generators c.atlas h p
    have hr := (size_eq c hp (spans_of_generates hs p) ha).symm.trans (he p hv)
    let i : U ⊓ V ≤ U := inf_le_left
    refine ⟨U ⊓ V,⟨hp,hv⟩,I,fi,shrink s i,hr,?_⟩
    exact (rank_criterion c (Generates.cut hs i)).mpr fun y hy => (he y hy.2).trans hr.symm

end Oka.Grauert.Curve
