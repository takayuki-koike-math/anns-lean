module

public import ANNS.ChapterIII.CupActiveTuple
public import ANNS.ChapterIII.CupSampleWindows

/-! # From active simplex separation to smooth oriented triangulation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext


open TopParameters OrderedCarrier
namespace SmoothRetract
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {b : A.Pure n} (R : SmoothRetract b E)
    {δ t : ℝ} (B : Sample (range R.emb) (2*n) δ t)

theorem order_unique {I : Type} [LinearOrder I] {u v : Fin p → I}
    (hu : StrictMono u) (hv : StrictMono v) (hr : range u = range v) : u = v := by
  have le {f g : Fin p → I} (hf : StrictMono f) (hg : StrictMono g)
      (he : range f = range g) (i : Fin p) : f i ≤ g i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      obtain ⟨j,hej⟩ := (show g i ∈ range f from he.symm ▸ mem_range_self i)
      rw [← hej]
      apply hf.monotone
      by_contra! h
      exact (not_lt_of_ge (ih j h)) ((hg h).trans_eq hej.symm)
  exact funext fun i => le_antisymm (le hu hv hr i) (le hv hu hr.symm i)

theorem active_of_top [LinearOrder B.P] (v : Realizer.Top (R.windows B) (2*n)) :
    R.ActiveTuple B (fun i => (v.val i).val) := by
  obtain ⟨x,hx⟩ := v.property.2
  exact ⟨Subtype.val_injective.comp v.property.1.injective,R.emb x,⟨x,rfl⟩,hx⟩

theorem order_unique_sites [LinearOrder B.P] {u v : Realizer.Top (R.windows B) (2*n)}
    (he : range (fun i => (u.val i).val) = range (fun i => (v.val i).val)) : u = v := by
  apply Subtype.ext
  apply order_unique u.property.1 v.property.1
  ext a
  have ha (w : Realizer.Top (R.windows B) (2*n)) :
      a ∈ range w.val ↔ a.val ∈ range (fun i => (w.val i).val) :=
    ⟨fun ⟨i,h⟩ => ⟨i,congrArg Subtype.val h⟩,fun ⟨i,h⟩ => ⟨i,Subtype.ext h⟩⟩
  rw [ha u,ha v,he]

theorem of_sample [T2Space M] [CompactSpace M] :
    ∃ η : ℝ, 0 < η ∧ ∀ {δ t : ℝ} (B : Sample (range R.emb) (2*n) δ t),
      t < η → R.AllSigned B → R.AllInjective B → R.AllDisjoint B →
      Triangulable A (2*n) := by
  obtain ⟨r,hr,H⟩ := R.transport
  obtain ⟨ρ,hρ,hG⟩ := R.uniform_realizer r hr
  refine ⟨min (r/4) (ρ/2),lt_min (by linarith) (by linarith),?_⟩
  intro δ t B ht hs hi hd
  obtain ⟨hm,hρ⟩ := lt_min_iff.mp ht
  obtain ⟨h,hc⟩ := hG B (by linarith)
  let _ : LinearOrder B.P := LinearOrder.lift' (Fintype.equivFin B.P)
    (Fintype.equivFin B.P).injective
  obtain ⟨c,w,hw⟩ := H (R.windows_cover B) (R.realizeSample B h)
    (R.windows_small B (by linarith)) hc
  let T := Realizer.Top (R.windows B) (2*n)
  let s := fun v : T => R.param (R.points B v.val)
  have sign (v : T) : ∃ o : ℤ, (o = 1 ∨ o = -1) ∧ Signed A (s v) o :=
    hs _ (R.active_of_top B v)
  choose o hu ho using sign
  have hv (v : T) : InjOn (s v) (simplex (2*n)) := hi _ (R.active_of_top B v)
  have he : Pairwise fun v u : T => Disjoint (s v '' interior (simplex (2*n)))
      (s u '' interior (simplex (2*n))) :=
    fun v u hne => hd _ _ (R.active_of_top B v) (R.active_of_top B u)
      (fun e => hne (R.order_unique_sites B e))
  intro I V hV
  refine triangulable_of_carried b ho hu hv he c w ?_ V hV
  exact hw

end SmoothRetract

end ANNS.ChapterIII.IntersectionCup
