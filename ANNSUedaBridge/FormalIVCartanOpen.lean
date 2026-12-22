module

public import ANNSUedaBridge.FormalIVOpenSpan
public import ANNSUedaBridge.FormalAdicPowers

/-! # ANNS IV.2.14. Cartan A and B over a basis of Stein open neighbourhoods -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Oka.Grauert Oka.Stein
open Oka.Transfer (rst rst_rst)
namespace Near
variable {R : LocRingSpC} {K L : Set R.space} {U V W : Opens R.space}
variable {M : SheafOfModules.{0} (ComplexGeometry.structureSheaf R)} {I : Type} [Fintype I]

/-- A compactum with arbitrarily small Stein neighbourhoods, without a
semianalyticity condition. This suffices for the lifting arguments. -/
structure SteinAround (h : IsComplexSpace R) (K : Set R.space) : Prop where
  compact : IsCompact K
  basis : NearOpen K (SteinOpen (ThickModel.functions h))

theorem compact_open (h : IsComplexSpace R)
    (u : SteinOpen (ThickModel.functions h) U) (m : Coherent M)
    (k : IsCompact K) (i : K ⊆ (U : Set R.space)) :
    ∃ (r : ℕ) (s : Fin r → Coherence.Sec M U) (V : Opens R.space) (j : V ≤ U),
      K ⊆ (V : Set R.space) ∧ Spans M (fun l => rst M j (s l)) := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := ANNS.ChapterIII.ComplexGeometry.remark_2_30 h
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let A : Set U := Subtype.val ⁻¹' K
  have ka : IsCompact A := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    have e : Subtype.val '' A = K := by
      refine Subset.antisymm (image_subset_iff.mpr Subset.rfl) ?_
      exact fun x hx => ⟨⟨x,i hx⟩,hx,rfl⟩
    rwa [e]
  have hm := (coherent_iff_oka _).mpr (Open.coherent U ((coherent_iff_oka _).mp m))
  obtain ⟨r,g,B,d,a⟩ := ANNS.ChapterIII.Cartan.compact_generation
    (Locality.openThick (ThickModel.thickening h) U) u hm A ka
  exact ⟨r,fun l => rst M (Open.up_top U) (Open.sec U M ⊤ (g l)),Open.up U B,
    Open.up_le U,fun x hx => (Open.up_mem U ⟨x,i hx⟩).mpr (d hx),span_inside a⟩

namespace SteinAround
variable {h : IsComplexSpace R} (a : SteinAround h K)
include a

theorem generators (m : Coherent M) (i : K ⊆ (U : Set R.space)) :
    ∃ (V : Opens R.space) (_ : V ≤ U) (_ : K ⊆ (V : Set R.space)),
      SteinOpen (ThickModel.functions h) V ∧ ∃ (r : ℕ) (s : Fin r → Coherence.Sec M V), Spans M s := by
  obtain ⟨W,w,j,b⟩ := a.basis U i
  obtain ⟨r,t,P,l,u,v⟩ := compact_open h b m a.compact w
  obtain ⟨B,p,q,c⟩ := a.basis P u
  exact ⟨B,q.trans (l.trans j),p,c,r,_,spans_shrink q v⟩

theorem solve (m : Coherent M) {s : I → Coherence.Sec M U}
    (g : Spans M s) (i : K ⊆ (U : Set R.space)) (f : Coherence.Sec M U) :
    ∃ (V : Opens R.space) (j : V ≤ U), K ⊆ (V : Set R.space) ∧
      ∃ b : I → Coherence.Coeff (ComplexGeometry.structureSheaf R) V,
        ∑ l, b l • rst M j (s l) = rst M j f := by
  obtain ⟨V,v,j,b⟩ := a.basis U i
  exact ⟨V,j,v,FormalSpace.OpenTower.solve h b m (spans_shrink j g) (rst M j f)⟩
end SteinAround

end Near

end ANNS.ChapterIV.SteinLimit
