module

public import ANNSUedaBridge.FormalCylinderFiber

/-! # ANNS IV.2.10. Local representatives of a section give regular Taylor coefficients -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalCylinder

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

open Oka.AnalyticSheaf
open FormalDisc
variable {d r : ℕ} {U : Opens (E d)} {V W : Opens U}

abbrev Family (V : Opens U) (r : ℕ) :=
  Model.Family (equations U r) (sliceOpen V r)

abbrev Sec (V : Opens U) (r : ℕ) :=
  Model.Sec (equations U r) (sliceOpen V r)

def expansion (f : Family V r) (z : V) : PS r (G d) :=
  expand (up r z).val (f (up r z))

/-- Restrict a representative to the moving centers at which it is defined.
Only the values near x are used. -/
def around {A : Opens (tube U r)} (s : HolRing A) (z : V) : G (d+r) :=
  if b : (up r z).val.val ∈ A then readSection A ⟨_,b⟩ s else 0

theorem around_eq {A : Opens (tube U r)} (s : HolRing A) (z : V)
    (b : (up r z).val.val ∈ A) : around s z =
      localChart (up r z).val.val (germAt (ambient U r) b s) := by
  rw [around,dite_eq_left b,chart_germ (U:=tube U r) (V:=A) ⟨_,b⟩]

theorem around_regular {A : Opens (tube U r)} (s : HolRing A) (x : V)
    (b : (up r x).val.val ∈ A) :
    (around (V:=V) s) ∈ regular (along (addr V) r) x := by
  obtain ⟨g,hg,e⟩ := (Atlas.domain_section_iff s.val).mp s.property
  refine ⟨g,?_⟩
  filter_upwards [(up_cont V r).continuousAt.eventually
    (show ∀ᶠ y in 𝓝 (up r x).val.val, y ∈ A from A.isOpen.mem_nhds b)] with z hz
  rw [around,dite_eq_left hz]
  exact ⟨_,readSection_spec s g hg e ⟨_,hz⟩⟩

theorem extract_regular {f : Family V r} (h : Model.Regular (equations U r) f)
    (x : V) : JetRegular (addr V) x (expansion f) := by
  intro n
  obtain ⟨A,s,b,t⟩ := h (up r x) n
  refine ⟨⟨_,around_regular s x b⟩,?_⟩
  filter_upwards [(up_cont V r).continuousAt.eventually
    (show ∀ᶠ y in 𝓝 (up r x).val.val, y ∈ A from A.isOpen.mem_nhds b),
    (up_open V r).continuous.continuousAt.eventually t] with z hz ht
  change Tower.take _ _ (around s z) = _
  rw [around_eq s z hz]
  exact (expand_order _ _ n _).mp (ht (up r z).property hz)

theorem extract (s : Sec V r) : ∃! t : Series V r, ∀ z, pointSeries r z t = expansion s.val z :=
  (series_criterion _).mp (extract_regular s.property)

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
