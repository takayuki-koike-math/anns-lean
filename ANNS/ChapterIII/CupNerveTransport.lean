module

public import ANNS.ChapterIII.CupNerveRealization
public import ANNS.ChapterIII.CupCarrierPush
public import ANNS.ChapterIII.CupCarrierTower
public import ANNS.ChapterIII.CupDisjointTiling
public import ANNS.ChapterIII.CupSmallFundamental

/-! # Carrying the integral orientation class on a small realized nerve -/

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


open SmallCarrier OrderedCarrier ChartedSubdivision LocalChains

namespace SmoothRetract
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {b : A.Pure n} (R : SmoothRetract b E)

theorem in_simplex_zero (p : ℕ) : (0 : ModelSpace p) ∈ simplex p := by simp [simplex]

def anchor (D : Diagram A Y) (s : Y _⦋q⦌) := D.param s 0

variable {I : Type} [LinearOrder I] {U : I → Opens M} {D : Diagram A Y} {l : Y _⦋0⦌ → I}
    {δ : ℝ} (C : Realizer A U)

def SmallDiameter (δ : ℝ) (U : I → Opens M) : Prop :=
  ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist (R.emb x) (R.emb y) < δ

def NearLabels (δ : ℝ) (C : Realizer A U) : Prop :=
  ∀ q (v : Fin (q+1) → I) (h : Common U v) x, (∀ i,x ∈ U (v i)) →
    ∀ t, dist (R.emb ((C.obj v h).val.down.hom t)) (R.emb x) < δ

omit [LinearOrder I] in
theorem anchor_close (hd : R.SmallDiameter δ U) (hs : D.Small U l)
    (s : Y _⦋q⦌) (x : ModelSpace q) (hx : x ∈ simplex q) :
    dist (R.emb (D.param s x)) (R.emb (anchor D s)) < δ :=
  hd _ _ (hs s 0 hx) _ (hs s 0 (in_simplex_zero q))

theorem exists_carried [T2Space M] [CompactSpace M] (p : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {I : Type} [LinearOrder I] {U : I → Opens M},
      iSup U = ⊤ → ∀ C : Realizer A U, R.SmallDiameter δ U → R.NearLabels δ C →
      ∀ (P : PairedCycle A p) (l : P.Y _⦋0⦌ → I), P.D.Small U l →
        ∃ v : LocalChains.C A (p+1), LocalChains.d p v =
          P.cycle - C.carried l p (chain P.cell P.o) := by
  obtain ⟨δ,W,hδ,hw,hface⟩ := R.tower p 1 one_pos
  refine ⟨δ,hδ,?_⟩
  intro I lo U _ C hd hc P l hs
  let K : Carrier A P.Y p := {
    K := fun q s => W q (anchor P.D s)
    face := by
      intro q hq s i
      apply hface _ hq
      unfold anchor
      rw [P.D.faces s i (in_simplex_zero q)]
      exact R.anchor_close hd hs s _ (face_mem q i (in_simplex_zero q))
    fill := fun q hq s => (hw q hq (anchor P.D s)).1 }
  have h₁ : Supported K (push (lift P.D P.charted)) := by
    refine ⟨?_,fun q _ => push_comm _ q,?_⟩
    · intro q hq s
      rw [push_gen]
      apply gen_loc
      intro t
      exact (hw q hq (anchor P.D s)).2.1 _ (R.anchor_close hd hs s _
        (fromStandard q t.down).property)
    · intro s
      rw [push_gen]
      exact aug_gen _
  have h₂ : Supported K (C.carried l) := by
    refine ⟨?_,fun _ _ => C.carried_boundary hs,C.carried_aug hs⟩
    intro q hq s
    apply C.carried_mem hs
    intro v hv _ hv'
    apply gen_loc
    intro t
    apply (hw q hq (anchor P.D s)).2.1
    apply hc q v hv
    intro i
    obtain ⟨j,e⟩ := hv' i
    rw [← e]
    exact hs s j (in_simplex_zero q)
  rw [← push_cycle P]
  exact homologous h₁ h₂ (chain P.cell P.o) P.incidence.closed

theorem transport [T2Space M] [CompactSpace M] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {I : Type} [LinearOrder I] [Fintype I] {U : I → Opens M},
      iSup U = ⊤ → ∀ C : Realizer A U, R.SmallDiameter δ U → R.NearLabels δ C →
      ∃ (c : Realizer.Top U (2*n) → ℤ) (v : LocalChains.C A (2*n+1)),
        LocalChains.d (2*n) v = (integralCycle b).z -
          chain (fun j : Realizer.Top U (2*n) => C.obj j.val j.property.2) c := by
  obtain ⟨δ,hδ,H⟩ := R.exists_carried (2*n)
  refine ⟨δ,hδ,?_⟩
  intro I lo fi U hU C hd hc
  obtain ⟨P,l,hs,h⟩ := small_fundamental_cycle b U hU
  let S : IntegralCycle b := {
    z := P.cycle
    closed := P.closed
    integral := fun g α => (h g α).trans (P.eval_period α).symm }
  obtain ⟨w,hw⟩ := (integralCycle b).homologous S
  obtain ⟨z,hz⟩ := H hU C hd hc P l hs
  obtain ⟨c,he⟩ := C.top_expansion hs (chain P.cell P.o)
  refine ⟨c,w+z,?_⟩
  rw [map_add,hw,hz,he,show S.z = P.cycle from rfl]
  abel

end SmoothRetract

end ANNS.ChapterIII.IntersectionCup
