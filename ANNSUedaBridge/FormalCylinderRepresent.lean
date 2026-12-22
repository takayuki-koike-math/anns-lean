module

public import ANNSUedaBridge.FormalCylinderExtract

/-! # ANNS IV.2.10. Ambient representatives of finite jets of a series of holomorphic functions -/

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

theorem ambient_rep {x : V} (v : regular (along (addr V) r) x) :
    ∃ (A : Opens (tube U r)) (s : HolRing A), (up r x).val.val ∈ A ∧
      ∀ᶠ z in 𝓝 x, ∀ b : (up r z).val.val ∈ A,
        read (along (addr V) r) x z v =
          localChart (up r z).val.val (germAt (ambient U r) b s) := by
  obtain ⟨g,hg⟩ := v.property
  let D : Set (E (d+r)) := {u | AnalyticAt ℂ g u}
  have ho : IsOpen D := isOpen_iff_mem_nhds.mpr fun _ h =>
    AnalyticAt.eventually_analyticAt h
  let A : Opens (tube U r) := ⟨Subtype.val ⁻¹' D,ho.preimage continuous_subtypeVal⟩
  have ha : AnalyticOnNhd ℂ g (ambientOpen (tube U r) A) := by
    rintro _ ⟨y,hy,rfl⟩
    exact hy
  refine ⟨A,analyticSection A g ha,hg.self_of_nhds.choose,?_⟩
  filter_upwards [hg] with z hz b
  rw [chart_germ (U:=tube U r) (V:=A) ⟨_,b⟩,readSection_spec _ g ha (fun _ => rfl)]
  exact hz.choose_spec

theorem family_regular {f : Family V r} (h : ∀ x, JetRegular (addr V) x (expansion f)) :
    Model.Regular (equations U r) f := by
  intro p n
  obtain ⟨x,rfl⟩ := up_surjective V r p
  obtain ⟨v,hv⟩ := h x n
  obtain ⟨A,s,hA,hs⟩ := ambient_rep v
  refine ⟨A,s,hA,?_⟩
  rw [← (up_open V r).map_nhds_eq x,Filter.eventually_map]
  filter_upwards [hv,hs] with z hz ht h b
  apply (expand_order (up r z).val (f (up r z)) n (germAt (ambient U r) b s)).mpr
  rw [← ht b]
  exact hz

theorem family_criterion (f : Family V r) :
    Model.Regular (equations U r) f ↔
      ∃! s : Series V r, ∀ z : V, pointSeries r z s = expansion f z :=
  (show Model.Regular (equations U r) f ↔ ∀ x, JetRegular (addr V) x (expansion f)
    from ⟨extract_regular,family_regular⟩).trans (series_criterion _)

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
