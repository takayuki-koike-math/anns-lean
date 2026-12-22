module

public import ANNS.ChapterIII.WeakLimitGraph
public import Oka.CoherentMaps

/-! # ANNS III.2.157. Descending a weak section via the coherent quotient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge.Singular

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)
open Oka.Grauert.AnalyticSpace
open scoped ANNS.ChapterIII.SectionTopology

open Oka.Grauert.Normalize Oka.Grauert.Cut ANNS.ChapterIII.SectionTopology
open scoped Oka.Grauert.Cut.Charts

attribute [local instance] localCompact

/-- The inclusion of actual analytic germs in the weak sheaf. -/
abbrev embed (a : Atlas A) : unitSheaf a ⟶ weak a :=
  Normalize.unitMap A ≫ (moduleEquiv a).hom

theorem embed_value (s : Sec (unitSheaf a) U) (y : regularPart A U) :
    sample a y (Transfer.action (embed a) U s) = A.ev ⟨y.val,y.property.1⟩ s :=
  weakScalar_value a s y

theorem quotient_coherent :
    Oka.AnalyticSheaf.Coherent (ofReduced a).R (cokernel (embed a)) :=
  cokernel_coherent _ a.coherent.1 (weak_coherent a)

def obstruction (U : Opens X) (t : limits a U) : Sec (cokernel (embed a)) U :=
  Transfer.action (cokernel.π (embed a)) U (readLimit a t)

theorem obstruction_continuous (D : System (X := ofReduced a) (cokernel (embed a))) (U : Opens X) :
    let _ := D.topology U
    Continuous (obstruction a U) := by
  let W : System (X := ofReduced a) (weak a) := system (weak_coherent a)
  let _ := W.topology U
  let _ := D.topology U
  exact (W.continuous_action D (cokernel.π (embed a)) U).comp (continuous_read a W U)

theorem obstruction_of_regular (t : limits a U) (s : Regular A t.val) :
    obstruction a U t = 0 := by
  obtain ⟨b,h⟩ := s
  have e : readLimit a t = Transfer.action (embed a) U b := by
    apply ext_sample a
    intro x
    rw [read_value,embed_value,h]
  unfold obstruction
  rw [e,action_comp,cokernel.condition]
  rfl

/-- Vanishing of the local obstruction yields sections on an open cover.
    They agree with the original function on the entire chart by density. -/
theorem regular_of_obstruction (t : limits a U) (e : obstruction a U t = 0) :
    Regular A t.val := by
  have l := coker_exact (embed a) (x := readLimit a t) e
  apply regular_iff.mpr
  apply Convexity.hol_local
  intro x hx
  obtain ⟨V,i,h,s,d⟩ := l x hx
  refine ⟨V,i,h,s,?_⟩
  let g (z : V) := t.val ⟨z.val,i z.property⟩
  have c : Continuous g := t.val.continuous.comp (continuous_inclusion i)
  have y : Dense ((Subtype.val : V → X) ⁻¹' reg A) :=
    (dense_reg a).preimage V.isOpen.isOpenMap_subtypeVal
  have b : EqOn (fun z : V => A.ev z s) g ((Subtype.val : V → X) ⁻¹' reg A) := by
    intro z j
    let w : regularPart A V := ⟨z.val,z.property,j⟩
    exact (embed_value a s w).symm.trans (congrArg (sample a w) d)
  intro z
  exact (b.closure (A.cont s) c (y z)).trans (extend_val t.val ⟨z.val,i z.property⟩).symm

end ANNS.ChapterIII.Bumping.Runge.Singular

