module

public import ANNS.ChapterIII.PrincipalDiscreteCompose

/-! # ANNS III.2.71–72. One point blow-up per center for reductions of arbitrary powers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
open Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.VanishingOrder IsLocalRing ComplexTangent
open PointBlowup
open QuotientCoherence (germAt)
open scoped ENat nonZeroDivisors
variable {n m k : ℕ} {I : DefiningIdeal R} {x : R.space}
open IdentityGluing
open Crossings LocalCoordinates
variable {W Z : Set R.space} {π : T ⟶ R} {ρ : S ⟶ T}

/-- No common exponent or common dimension is required. -/
def ReductionsOn (I : DefiningIdeal R) (W : Set R.space) : Prop :=
  ∀ x ∈ W, ∃ m, ReducesPower (I.atPoint x) m

theorem ReductionsOn.away (a : ReductionsOn I W) (b : Over π Z) (hs : Disjoint W Z) :
    ReductionsOn (extendIdeal π I) (π.val.base ⁻¹' W) := by
  intro y hy
  obtain ⟨m,hm⟩ := a _ hy
  exact ⟨m,reduction_away b (Set.disjoint_left.mp hs hy) hm⟩

theorem finite_steps (h : IsComplexManifold R) (hf : W.Finite) (hd : Dense Wᶜ)
    (a : ReductionsOn I W) (e : W.ncard = n) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), AlongSet I π W n := by
  induction n generalizing R with
  | zero =>
    obtain rfl := (ncard_eq_zero hf).mp e
    exact ⟨_,_,along_empty h I⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := (ncard_pos hf).mp (e.symm ▸ Nat.succ_pos n)
    obtain ⟨m,hm⟩ := a x hx
    obtain ⟨T,π,b⟩ := along_one h hd hx hm
    let Z := W \ {x}
    have hu : {x} ∪ Z = W := union_sdiff_cancel (singleton_subset_iff.mpr hx)
    have he : Z.ncard = n := by
      rw [show Z = W \ {x} from rfl,ncard_sdiff_singleton_of_mem hx,e,Nat.add_sub_cancel]
    have hs : Disjoint ({x} : Set R.space) Z :=
      Set.disjoint_left.mpr fun _ h z => z.2 h
    have hb := away_bij b.modification hs
    have hD := (b.modification.enlarge (finite_analytic b.modification.target hf) hd
      (singleton_subset_iff.mpr hx)).dense
    have hZ : ReductionsOn I Z := fun y hy => a y hy.1
    obtain ⟨S,ρ,c⟩ := ih b.smooth (hf.sdiff.preimage hb.injOn)
      (hD.mono (compl_subset_compl.mpr (preimage_mono sdiff_subset)))
      (hZ.away b.modification hs.symm) (hb.ncard_eq.trans he)
    have t := b.comp c (finite_analytic b.modification.target hf.sdiff) (by rwa [hu]) hs
    rw [hu,Nat.add_comm] at t
    exact ⟨_,_,t⟩

theorem resolve_finite (h : IsComplexManifold R) (hc : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hf : I.support.Finite)
    (a : ReductionsOn I I.support) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Steps π I.support I.support.ncard ∧ LogResolution I π := by
  obtain ⟨T,π,t⟩ := finite_steps h hf (hn.dense h hc.1) a rfl
  exact ⟨T,π,t.steps,t.toResolution hc⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
