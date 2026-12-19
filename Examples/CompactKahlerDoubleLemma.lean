import ANNS.ChapterIII.CompactKahlerDoubleLemma

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open ANNS.ChapterIII.ComplexGeometry HolBundle Presentation Hodge

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A : Atlas X} {n r : ℕ} {b : A.Pure n} (g : Fundamental.Metric b) (hg : g.Kahler)
    (E : Object A r) (u : E.data.IsUnitaryFlat) (p q k : ℕ)


include hg in
example {v : E.data.MixedForm ⊤} (hv : E.data.ofDegree p q v.val)
    (hc : u.metric.connection.D ⊤ v = 0)
    (he : v ∈ LinearMap.range (Hodge.anti E.data ⊤)) :
    v ∈ LinearMap.range (u.metric.connection.D ⊤) :=
  let e := lemma_2_125 g u hg hv hc
  e.1.mpr (e.2.2.mp he)

include hg in
example {v : E.data.MixedForm ⊤} (hv : E.data.ofDegree (p+1) (q+1) v.val)
    (he : v ∈ LinearMap.range (u.metric.connection.D ⊤)) :
    ∃ f : E.data.Form ⊤ p q, v = Hodge.hol u.metric ⊤
      (Hodge.anti E.data ⊤ (E.data.asMixed ⊤ p q f)) :=
  typed_potential g u hg hv he

open Dolbeault.ScalarForms.Smooth

include hg in
example {v : Sections A ⊤ 1 1} (he : Exact v) (hr : bar v = v) :
    ∃ f : Sections A ⊤ 0 0, bar f = f ∧ v = Complex.I • hessian f :=
  lemma_2_125_real g hg he hr

#check real_function_potential
