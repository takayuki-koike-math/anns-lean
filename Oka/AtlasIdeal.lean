module

public import Oka.AnalyticAnnihilator
public import Oka.AtlasCoherence

/-! Full ideal sheaves on a reduced complex space with a basis of Stein opens. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {E : Set X}



theorem analytic_open (h : AnalyticSubset A E) (U : Opens X) :
    AnalyticSubset (onOpen A U) (Subtype.val ⁻¹' E) := by
  intro p
  obtain ⟨W,hw,n,g,hg⟩ := h p
  refine ⟨Open.down U W,hw,n,fun i => ρ A.R (Open.cut U W) (g i),?_⟩
  intro x
  change x.val.val ∈ E ↔ ∀ i, A.ev (⟨x.val.val,_⟩ : Open.up U (Open.down U W))
    (ρ A.R (Open.cut U W) (g i)) = 0
  simp only [A.res]
  exact hg ⟨x.val.val,x.property⟩

theorem vanishes_open {U : Opens X} {W : Opens U} {a : Coeff A.R (Open.up U W)} :
    (onOpen A U).vanishes (W := W) (Subtype.val ⁻¹' E) a ↔ A.vanishes E a := by
  constructor
  · rintro h ⟨_,x,hx,rfl⟩ hx'
    exact h ⟨x,hx⟩ hx'
  · exact fun h x hx => h ⟨x.val.val,(Open.up_mem U x.val).mpr x.property⟩ hx

theorem Atlas.ideal_finite (a : Atlas A) (h : AnalyticSubset A E) :
    (A.vanishingIdeal E).IsFiniteType := by
  apply Thickening.finite_of
  intro p
  obtain ⟨U,_,hu,hs⟩ := a p ⊤ trivial
  let C := onOpen A U
  let D : Set U := Subtype.val ⁻¹' E
  obtain ⟨V,hv,I,fi,g,hg⟩ := Thickening.generating
    (IsStein.ideal_finite hs (analytic_open h U)) ⟨p,hu⟩
  let t (i : I) : Sec (A.vanishingIdeal E) (Open.up U V) :=
    ⟨(g i).val,(vanishes_open (U := U) (W := V)).mp (g i).property⟩
  refine ⟨Open.up U V,(Open.up_mem U ⟨p,hu⟩).mpr hv,I,fi,t,?_⟩
  intro W k b q hq
  let y : U := ⟨q,Open.up_le U (k hq)⟩
  let b' := rst (A.vanishingIdeal E) (Open.cut U W) b
  let c : Sec (C.vanishingIdeal D) (Open.down U W) :=
    ⟨b'.val,(vanishes_open (U := U) (W := Open.down U W)).mpr b'.property⟩
  obtain ⟨T,l,ht,d,hd⟩ := hg.expand (Open.lift U k) c y hq
  let m := (Open.up_mono U l).trans (Open.cut U W)
  refine ⟨Open.up U T,m,(Open.up_mem U y).mpr ht,
    (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨d,?_⟩⟩
  apply Subtype.ext
  change (∑ i, d i • rst (A.vanishingIdeal E) (m.trans k) (t i)).val = _
  rw [Submodule.coe_sum]
  have he := congrArg (fun z : Sec (C.vanishingIdeal D) T => z.val) hd
  change (∑ i, d i • rst (C.vanishingIdeal D) (l.trans (Open.lift U k)) (g i)).val = _ at he
  rw [Submodule.coe_sum] at he
  exact he.trans (Transfer.rr (Open.up_mono U l) (Open.cut U W) b.val)

theorem Atlas.analytic_iff (a : Atlas A) :
    AnalyticSubset A E ↔ IsClosed E ∧ (A.vanishingIdeal E).IsFiniteType :=
  ⟨fun h => ⟨h.closed,a.ideal_finite h⟩,fun h => Remmert.analytic_of_finite h.1 h.2⟩

theorem Atlas.ideal_coherent [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (a : Atlas A) (h : AnalyticSubset A E) : Coherent A.R (A.vanishingIdeal E) :=
  coherent_of_mono A.R (A.ideal E).ι (a.ideal_finite h) a.coherent

end Oka.Grauert
