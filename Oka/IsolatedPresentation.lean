module

public import Oka.TraceBaseCriterion

/-! Finite lists representing a family on an open chart give finite local generators on the original base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Isolated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {D : Thickening S B}
variable {P : Ideals S} {p : Y} {U : Opens Y} {J : Ideal (stalk S p)}

abbrev sections (U : Opens Y) (L : List (Coeff (Open.ring U S) ⊤)) (j : ↥L.toFinset) :
    Coeff S U :=
  ρ S (Open.up_top U) j.val

theorem generated_eq (y : U) (L : List (Coeff (Open.ring U S) ⊤)) :
    Locality.generated (S := S) y L = Nullstellensatz.generated (sections U L) y.property := by
  have r (j : ↥L.toFinset) :
      StalkRing.fromOpen S U y (StalkRing.global (Open.ring U S) y j.val) =
        StalkRing.germ S y.property (sections U L j) := by
    rw [StalkRing.global,StalkRing.fromOpen_germ,sections,StalkRing.restrict]
  refine le_antisymm ((generated_le y L _).mpr ?_) (Ideal.span_le.mpr ?_)
  · intro z hz
    let j : ↥L.toFinset := ⟨z,List.mem_toFinset.mpr hz⟩
    rw [show z = j.val from rfl,r]
    exact Ideal.subset_span (Set.mem_range_self _)
  · rintro _ ⟨j,rfl⟩
    change StalkRing.germ S y.property (sections U L j) ∈ Locality.generated (S := S) y L
    rw [← r]
    exact (generated_le y L _).mp le_rfl j.val (List.mem_toFinset.mp j.property)

theorem defines (W : Equations S p (P p)) (w : TraceChart.Fits W) :
    Defines P (sections W.U W.list) := by
  intro y hy
  let z : W.U := ⟨y,hy⟩
  exact (((inside_iff W.U).mp w z).symm.trans (generated_eq z W.list))

theorem local_iff : Local P ↔ ∀ y, ∃ W : Equations S y (P y), TraceChart.Fits W := by
  refine ⟨TraceChart.exists_chart,fun h y => ?_⟩
  obtain ⟨W,w⟩ := h y
  exact ⟨W.U,W.mem,↥W.list.toFinset,inferInstance,_,defines W w⟩
end Oka.Grauert.Isolated
