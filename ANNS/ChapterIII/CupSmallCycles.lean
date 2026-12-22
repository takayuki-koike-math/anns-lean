module

public import ANNS.ChapterIII.CupCoarseComparison
public import ANNS.ChapterIII.CupRecoverIncidence

/-! # Subordinate paired representatives of integral charted cycles -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace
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

variable {K : Type} {f : K → Factor A} {X : SSet.{0}}

namespace ChartedSubdivision
open SubcomplexChains SubcomplexSubdivision

def signedChains (Y : SSet.{0}) (p : ℕ) : AddSubgroup (Chain Y p) where
  carrier := {z | ∃ (T : Type) (_ft : Fintype T) (σ : T → Y _⦋p⦌) (o : T → ℤ),
    (∀ t,o t = 1 ∨ o t = -1) ∧ chain σ o = z}
  zero_mem' := by
    refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun t => t.elim,?_⟩
    simp [chain]
  add_mem' := by
    rintro _ _ ⟨T,ft,σ,o,ho,rfl⟩ ⟨U,fu,τ,w,hw,rfl⟩
    refine ⟨T ⊕ U,inferInstance,Sum.elim σ τ,Sum.elim o w,?_,?_⟩
    · rintro (t|u)
      · exact ho t
      · exact hw u
    · rw [chain,Fintype.sum_sum_type]
      rfl
  neg_mem' := by
    rintro _ ⟨T,ft,σ,o,ho,rfl⟩
    refine ⟨T,ft,σ,fun t => -o t,fun t => ?_,?_⟩
    · rcases ho t with h|h <;> simp [h]
    · rw [chain,chain,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => neg_zsmul _ _

theorem signed_presentation (z : Chain Y p) :
    ∃ (T : Type) (_ft : Fintype T) (σ : T → Y _⦋p⦌) (o : T → ℤ),
      (∀ t,o t = 1 ∨ o t = -1) ∧ chain σ o = z := by
  let G := signedChains Y p
  let S : Submodule ℤ (Chain Y p) := {
    carrier := G
    zero_mem' := G.zero_mem
    add_mem' := G.add_mem
    smul_mem' := by
      intro k x hx
      have he := Int.cast_smul_eq_zsmul ℤ k x
      rw [Int.cast_id] at he
      exact (congrArg (fun y => y ∈ (G : Set (Chain Y p))) he).mpr (G.zsmul_mem hx k) }
  apply ANNS.SimplicialCochains.chains_mem_of_generators Y p S _ z
  intro s
  refine ⟨Unit,inferInstance,fun _ => s,fun _ => 1,fun _ => Or.inl rfl,?_⟩
  simp [chain,generator]

theorem paired_presentation (z : Chain Y p) (hz : NoBoundary z) :
    ∃ (T : Type) (_ft : Fintype T) (σ : T → Y _⦋p⦌) (o : T → ℤ),
      (∀ t,o t = 1 ∨ o t = -1) ∧ Pairable σ o ∧ chain σ o = z := by
  obtain ⟨T,ft,σ,o,ho,rfl⟩ := signed_presentation z
  exact ⟨T,ft,σ,o,ho,(pairable_iff_closed σ o ho).mpr hz,rfl⟩

theorem noBoundary_iff (z : Chain Y p) :
    NoBoundary z ↔ ((integerComplex Y).sc p).g.hom z = 0 := by
  change NoBoundary z ↔ ((integerComplex Y).d p ((ComplexShape.down ℕ).next p)).hom z = 0
  constructor
  · intro h
    by_cases e : (ComplexShape.down ℕ).Rel p ((ComplexShape.down ℕ).next p)
    · exact h _ (Eq.symm e)
    · rw [(integerComplex Y).shape _ _ e]
      rfl
  · intro h m e
    subst p
    rwa [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (m+1) m from rfl)] at h

/-- Keep the actual bounding chain, so every closed form and every integral
cocycle have the same evaluation on the two representatives. -/
theorem small_representative (S : Y.Subcomplex) (D : Data S) (z : Chain Y p) (hz : NoBoundary z) :
    ∃ y : Chain (S : SSet) p, NoBoundary y ∧ ∃ b : Chain Y (p+1),
      ((integerComplex Y).d (p+1) p).hom b = z - ((inclusion S).f p).hom y := by
  obtain ⟨w,⟨y,hy⟩,hw,b,hb⟩ := Subdivision.small_cycle_representative
    ((integerComplex Y).sc p).f.hom ((integerComplex Y).sc p).g.hom
    (chains S p) (correction S D p) (D.subdivision.f p).hom
    (subdivision_closed S D p) (correction_boundary S D p) (D.eventually_small p)
    ((noBoundary_iff z).mp hz)
  subst w
  refine ⟨y,?_,?_⟩
  · intro m e
    apply inclusion_injective S m
    rw [inclusion_boundary,map_zero]
    exact (noBoundary_iff _).mpr hw m e
  · have H : ∃ a : Chain Y ((ComplexShape.down ℕ).prev p),
        ((integerComplex Y).d ((ComplexShape.down ℕ).prev p) p).hom a =
          z - ((inclusion S).f p).hom y := ⟨b,hb⟩
    rwa [ChainComplex.prev] at H

variable {T : Type} [Fintype T]

theorem inclusion_chain (S : Y.Subcomplex) (σ : T → (S : SSet) _⦋p⦌) (o : T → ℤ) :
    ((inclusion S).f p).hom (chain σ o) = chain (fun i => (σ i).val) o := by
  rw [chain,chain,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_zsmul]
  exact congrArg (o t • ·) (SimplicialChains.pushforward_generator S.ι p (σ t))

theorem eq_on_cycles {z w : Chain Y p} (b : Chain Y (p+1))
    (hb : ((integerComplex Y).d (p+1) p).hom b = z - w) {F : Type} [Ring F] (a : Z Y F p) :
    valueAt F z a.val = valueAt F w a.val := by
  let v := (functionEquiv Y F p).symm a.val
  have h : differential Y F p (functionEquiv Y F p v) = 0 := by
    rw [show functionEquiv Y F p v = a.val from LinearEquiv.apply_symm_apply _ _]
    exact a.property
  rw [← functionEquiv_differential] at h
  have he := (functionEquiv Y F (p+1)).injective (h.trans (map_zero _).symm)
  have h0 : v (((integerComplex Y).d (p+1) p).hom b) = 0 := DFunLike.congr_fun he b
  rw [hb,map_sub,sub_eq_zero] at h0
  exact h0


end ChartedSubdivision

/-- Signed finite chain with the exact incidence convention of OrientedCells.
No assertion of embedding, local Jacobian sign or a geometric tiling. -/
structure PairedCycle (A : Atlas M) (p : ℕ) where
  Y : SSet.{0}
  T : Type
  [finite : Fintype T]
  D : Diagram A Y
  charted : D.Charted
  cell : T → Y _⦋p⦌
  o : T → ℤ
  unit : ∀ t,o t = 1 ∨ o t = -1
  incidence : Pairable cell o

attribute [instance] PairedCycle.finite

namespace PairedCycle
open ChartedSubdivision SubcomplexChains

variable (P : PairedCycle A p)

def cycle : Chain (Space A) p :=
  chain (fun i => (lift P.D P.charted).app (P.cell i)) P.o

theorem closed : NoBoundary P.cycle :=
  (map_pairable P.incidence (lift P.D P.charted)).closed

def ordinary : Chain (singular M) p :=
  chain (fun i => (P.D.ordinary P.charted).app (P.cell i)) P.o

theorem to_ordinary : ((inclusion (ChartedSubdivision.charted A)).f p).hom P.cycle = P.ordinary :=
  inclusion_chain _ _ _

theorem eval_period (η : ScalarForm A) :
    valueAt ℂ P.cycle ((diagram A).periods p η) =
      valueAt ℂ (chain P.cell P.o) (P.D.periods p η) := by
  rw [cycle,valueAt_chain,valueAt_chain]
  exact Finset.sum_congr rfl fun i _ => congrArg (P.o i • ·) (P.D.lift_periods_eq P.charted η _)

def Homologous (Q : PairedCycle A p) : Prop :=
  ∃ b : Chain (Space A) (p+1),
    ((integerComplex (Space A)).d (p+1) p).hom b = P.cycle - Q.cycle

variable {P} {Q : PairedCycle A p}

theorem Homologous.ordinary (h : P.Homologous Q) :
    ∃ b : Chain (singular M) (p+1),
      ((integerComplex (singular M)).d (p+1) p).hom b = P.ordinary - Q.ordinary := by
  obtain ⟨b,hb⟩ := h
  exact ⟨((inclusion (ChartedSubdivision.charted A)).f (p+1)).hom b,by
    rw [← inclusion_boundary,hb,map_sub,to_ordinary,to_ordinary]⟩

theorem Homologous.period (h : P.Homologous Q) (η : ScalarForm A) (hd : ClosedTest η) :
    valueAt ℂ (chain P.cell P.o) (P.D.periods p η) =
      valueAt ℂ (chain Q.cell Q.o) (Q.D.periods p η) := by
  obtain ⟨b,hb⟩ := h
  rw [← P.eval_period,← Q.eval_period]
  exact eq_on_cycles b hb ((diagram A).closedPeriods (charted_diagram A) p η hd)

/-- Actual small finite representative with the same ordinary class and
all closed periods, constructed by subdivision inside the charted complex. -/
theorem exists_subordinate [T2Space M] [CompactSpace M] (P : PairedCycle A p)
    {I : Type} (B : I → Opens M) (hB : iSup B = ⊤) :
    ∃ (Q : PairedCycle A p) (l : Q.Y _⦋0⦌ → I), Q.D.Small B l ∧ P.Homologous Q := by
  obtain ⟨V,l,ho,hc,d⟩ := subordinate A B hB
  obtain ⟨y,hy,b,hb⟩ := small_representative (small A V) (data A V ho hc) _ P.closed
  obtain ⟨T,ft,σ,o,hu,hp,rfl⟩ := paired_presentation y hy
  let Q : PairedCycle A p := {
    Y := small A V
    T := T
    finite := ft
    D := restricted A V
    charted := restricted_charted A V
    cell := σ
    o := o
    unit := hu
    incidence := hp }
  refine ⟨Q,l,d,b,?_⟩
  have he (t : T) : (lift Q.D Q.charted).app (Q.cell t) = (σ t).val := by
    apply Subtype.ext
    apply ULift.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    exact fun x => ((realize (σ t).val).choose_spec.2.2 x).symm
  rw [hb,inclusion_chain]
  exact congrArg (fun f => P.cycle - chain f o) (funext he).symm

end PairedCycle

variable {T : Type} [Fintype T]

def OrientedCells.paired (R : OrientedCells A p Y T) : PairedCycle A p where
  Y := Y
  T := T
  finite := inferInstance
  D := R.D
  charted := R.charted
  cell := R.cell
  o := R.o
  unit := R.unit
  incidence := R.incidence

/-- All integral cohomology classes and all closed scalar periods can thus
be evaluated on small paired terms. This does not construct OrientedCells. -/
theorem OrientedCells.small_cycle [T2Space M] [CompactSpace M]
    (R : OrientedCells A p Y T) {I : Type} (B : I → Opens M) (hB : iSup B = ⊤) :
    ∃ (Q : PairedCycle A p) (l : Q.Y _⦋0⦌ → I), Q.D.Small B l ∧
      (∃ b : Chain (singular M) (p+1),
        ((integerComplex (singular M)).d (p+1) p).hom b = R.singularChain - Q.ordinary) ∧
      (∀ η : ScalarForm A, ClosedTest η →
        valueAt ℂ R.fundamental (R.D.periods p η) =
          valueAt ℂ (chain Q.cell Q.o) (Q.D.periods p η)) := by
  obtain ⟨Q,l,d,h⟩ := R.paired.exists_subordinate B hB
  exact ⟨Q,l,d,h.ordinary,h.period⟩

end ANNS.ChapterIII.IntersectionCup
