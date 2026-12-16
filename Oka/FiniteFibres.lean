module

public import Oka.LocalGraph

/-! Separate the finitely many germs and work uniformly on neighbouring fibres. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.FiniteMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second Metric HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

variable {π : V → B} {Z : Set V} {p : B}

structure Separation (π : V → B) (Z : Set V) (p : B) where
  U : Points π Z p → Set V
  mem : ∀ a, (a : V) ∈ U a
  isOpen : ∀ a, IsOpen (U a)
  unique : ∀ a b z, z ∈ U a → z ∈ U b → a = b
  cover : ∀ᶠ x in 𝓝 p, ∀ z ∈ Points π Z x, ∃ a, z ∈ U a
  small : ∀ a, Concentrated π (Z ∩ U a) p a
  analytic : ∀ a, AnalyticSetAt (Z ∩ U a) a

theorem FiniteAt.separation (h : FiniteAt π Z p) : Nonempty (Separation π Z p) := by
  obtain ⟨U,hU,hd⟩ := h.finite.t2_separation
  refine ⟨⟨fun a => U a, fun a => (hU a).1, fun a => (hU a).2,
    fun a b z hz hw => Subtype.ext (hd.elim_set a.property b.property z hz hw),?_,?_,?_⟩⟩
  · apply h.closed
    intro a ha
    filter_upwards [(hU a).2.mem_nhds (hU a).1] with z hz using ⟨⟨a,ha⟩,hz⟩
  · intro a F hf
    have he : ∀ b ∈ Points π Z p, ∀ᶠ z in 𝓝 b, z ∈ U a → F z := by
      intro b hb
      by_cases e : b = a
      · subst b
        exact hf.mono (fun _ hz _ => hz)
      filter_upwards [(hU b).2.mem_nhds (hU b).1] with z hz hu
      exact (e (hd.elim_set hb a.property z hz hu)).elim
    filter_upwards [h.closed he] with x hx z hz using hx z ⟨hz.1.1,hz.2⟩ hz.1.2
  · intro a
    obtain ⟨n,f,hf,he⟩ := h.space a a.property
    refine ⟨n,f,hf,?_⟩
    filter_upwards [he,(hU a).2.mem_nhds (hU a).1] with z hz hu
    exact (and_iff_left hu).trans hz

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]

theorem FiniteAt.relations (h : FiniteAt π Z p) {I : Type} [Fintype I] (f : I → V → ℂ)
    (hf : ∀ z ∈ Points π Z p, ∀ i, Regular Z (f i) z) :
    Restricts p (Along π Z (LinearTest f)) := by
  let : Fintype (Points π Z p) := h.finite.fintype
  obtain ⟨S⟩ := h.separation
  have hr (a : Points π Z p) (i) : Regular (Z ∩ S.U a) (f i) a := by
    obtain ⟨g,hg,he⟩ := hf _ a.property i
    exact ⟨g,hg,he.mono (fun _ hz hw => hz hw.1)⟩
  apply restrict_congr (Restricts.all _ (fun a => local_relations (S.small a) a.property.2
    (S.analytic a) (h.hol _ a.property) f (hr a)))
  filter_upwards [S.cover] with x hx v
  constructor
  · intro he z hz hπ
    obtain ⟨a,ha⟩ := hx z ⟨hz,hπ⟩
    exact he a z ⟨hz,ha⟩ hπ
  · exact fun he _ z hz => he z hz.1

/-- A common finite family on a neighbourhood, with no fixed cardinality of the fibres. -/
theorem FiniteAt.sections (h : FiniteAt π Z p) :
    ∃ (I : Type) (_ : Fintype I) (G : I → V → ℂ),
      (∀ z ∈ Points π Z p, ∀ i, AnalyticAt ℂ (G i) z) ∧ GeneratesAt π Z p G := by
  let : Fintype (Points π Z p) := h.finite.fintype
  obtain ⟨S⟩ := h.separation
  choose n G hg he using fun a => local_sections (S.small a) a.property.2
    (S.analytic a) (h.hol _ a.property)
  let I := Σ a, Fin (n a)
  let H (i : I) (z : V) := if z ∈ S.U i.1 then G i.1 i.2 z else 0
  refine ⟨I,inferInstance,H,?_,?_⟩
  · intro z hz i
    let a : Points π Z p := ⟨z,hz⟩
    rcases i with ⟨b,j⟩
    by_cases e : a = b
    · subst b
      apply (hg a j).congr
      filter_upwards [(S.isOpen a).mem_nhds (S.mem a)] with w hw
      simp [H,hw]
    · apply (show AnalyticAt ℂ (fun _ : V => (0 : ℂ)) z from analyticAt_const).congr
      filter_upwards [(S.isOpen a).mem_nhds (S.mem a)] with w hw
      simp [H,show w ∉ S.U b from fun h => e (S.unique _ _ _ hw h)]
  · filter_upwards [S.cover,Filter.eventually_all.mpr he] with x hx hxe f hf
    have hr (a) (z) (hz : z ∈ Points π (Z ∩ S.U a) x) : Regular (Z ∩ S.U a) f z := by
      obtain ⟨g,hg,he⟩ := hf _ ⟨hz.1.1,hz.2⟩
      exact ⟨g,hg,he.mono (fun _ ht hw => ht hw.1)⟩
    choose c hc hce using fun a => hxe a f (hr a)
    refine ⟨fun i => c i.1 i.2, fun i => hc _ _, ?_⟩
    intro z hz
    obtain ⟨a,ha⟩ := hx z hz
    filter_upwards [(S.isOpen a).mem_nhds ha, hce a z ⟨⟨hz.1,ha⟩,hz.2⟩] with w hw hh hw'
    rw [Fintype.sum_sigma, Fintype.sum_eq_single a]
    · simpa only [H,ite_eq_left hw] using hh ⟨hw',hw⟩
    · intro b hb
      have hn : w ∉ S.U b := fun h => hb (S.unique b a w h hw)
      simp [H,hn]

end Oka.FiniteMap
