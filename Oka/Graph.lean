module

public import Oka.FiniteProjection

/-! The centred graph replaces an arbitrary finite holomorphic map by a projection. -/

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

variable {I : Type} {π : V → B} {Z : Set V} {p : B} {a : V}

def Regular (Z : Set V) (f : V → ℂ) (z : V) :=
  ∃ g : V → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝 z, w ∈ Z → g w = f w

def Points (π : V → B) (Z : Set V) (p : B) : Set V := {z | z ∈ Z ∧ π z = p}

/-- Closedness over p is expressed by the neighbourhood criterion for a closed map. -/
structure FiniteAt (π : V → B) (Z : Set V) (p : B) : Prop where
  finite : (Points π Z p).Finite
  closed : ∀ {F : V → Prop}, (∀ a ∈ Points π Z p, ∀ᶠ z in 𝓝 a, F z) →
    ∀ᶠ x in 𝓝 p, ∀ z ∈ Points π Z x, F z
  space : ∀ a ∈ Points π Z p, AnalyticSetAt Z a
  hol : ∀ a ∈ Points π Z p, AnalyticAt ℂ π a

theorem generated_move {A : B → (I → ℂ) → Prop} (h : Generated p A)
    (b : B) : Generated (p - b) (fun x v => A (x+b) v) := by
  obtain ⟨n,G,hg,hz,he⟩ := h
  have ht : Tendsto (fun x => x + b) (𝓝 (p-b)) (𝓝 p) := by
    simpa using (show Continuous (fun x : B => x+b) from continuous_id.add continuous_const).tendsto (p-b)
  refine ⟨n, fun j i x => G j i (x+b), fun j i =>
    (hg j i).comp_of_eq (analyticAt_id.add analyticAt_const) (sub_add_cancel _ _), ht.eventually hz, ?_⟩
  filter_upwards [ht.eventually he] with q hq f hf hv
  have hs : Tendsto (fun x => x - b) (𝓝 (q+b)) (𝓝 q) := by
    simpa using (show Continuous (fun x : B => x - b) from continuous_id.sub continuous_const).tendsto (q+b)
  obtain ⟨c,hc,hc'⟩ := hq (fun i x => f i (x-b))
    (fun i => (hf i).comp_of_eq (analyticAt_id.sub analyticAt_const) (add_sub_cancel_right _ _))
    (by filter_upwards [hs.eventually hv] with x hx; simpa using hx)
  refine ⟨fun j x => c j (x+b), fun j => (hc j).comp_of_eq (analyticAt_id.add analyticAt_const) rfl, ?_⟩
  have ht' : Tendsto (fun x => x + b) (𝓝 q) (𝓝 (q+b)) := (continuous_id.add continuous_const).tendsto _
  filter_upwards [ht'.eventually hc'] with x hx i
  simpa only [add_sub_cancel_right, combine] using hx i

theorem restrict_shift {A : B → (I → ℂ) → Prop}
    (h : Restricts (0 : B) (fun x v => A (x+p) v)) : Restricts p A := by
  intro D hd
  have h' := generated_move hd p
  rw [sub_self] at h'
  have he := generated_move (h _ h') (-p)
  simpa using he

def Graph (π : V → B) (Z : Set V) (p : B) (a : V) : Set (B × V) :=
  {z | z.2+a ∈ Z ∧ π (z.2+a) = z.1+p}

def embed (π : V → B) (p : B) (a : V) (z : V) := (π z - p, z - a)

omit [NormedSpace ℂ V] [NormedSpace ℂ B] in
theorem embed_mem (hz : a ∈ Z) (p : B) (b : V) : embed π p b a ∈ Graph π Z p b := by
  simp [embed, Graph, hz]

theorem graph_analytic [FiniteDimensional ℂ B] (hz : AnalyticSetAt Z a)
    (hf : AnalyticAt ℂ π a) : AnalyticSetAt (Graph π Z p a) 0 := by
  let L := Module.finBasis ℂ B
  let F := fun z : B × V => z.2 + a
  have hF : AnalyticAt ℂ F 0 := analyticAt_snd.add analyticAt_const
  have h0 : F 0 = a := zero_add a
  have hZ := AnalyticSetAt.pullback F hF (show AnalyticSetAt Z (F 0) by rwa [h0])
  let d (z : B × V) := π (F z) - (z.1 + p)
  have hd : AnalyticAt ℂ d 0 := (hf.comp_of_eq hF h0).sub (analyticAt_fst.add analyticAt_const)
  let g := fun i z => L.coord i (d z)
  have hg (i) : AnalyticAt ℂ (g i) 0 :=
    ((LinearMap.toContinuousLinearMap (L.coord i)).analyticAt _).comp hd
  have he : Graph π Z p a = {z | z ∈ F ⁻¹' Z ∧ ∀ i, g i z = 0} := by
    ext z
    change _ ∧ π (F z) = z.1 + p ↔ _ ∧ _
    rw [← sub_eq_zero]
    change F z ∈ Z ∧ d z = 0 ↔ F z ∈ Z ∧ _
    rw [L.ext_elem_iff (x := d z)]
    simp only [map_zero, Finsupp.zero_apply]
    rfl
  rw [he]
  exact hZ.cuts g hg

def Concentrated (π : V → B) (Z : Set V) (p : B) (a : V) : Prop :=
  ∀ {F : V → Prop}, (∀ᶠ z in 𝓝 a, F z) → ∀ᶠ x in 𝓝 p, ∀ z ∈ Points π Z x, F z

theorem graph_shrinks (hs : Concentrated π Z p a) (hf : AnalyticAt ℂ π a) (ha : π a = p) :
    Shrinks Prod.fst (Graph π Z p a) := by
  intro F h
  have ht : Tendsto (embed π p a) (𝓝 a) (𝓝 0) := by
    have hc : ContinuousAt (embed π p a) a :=
      (hf.continuousAt.sub continuousAt_const).prodMk_nhds (continuousAt_id.sub continuousAt_const)
    rw [← show embed π p a a = 0 by simp [embed,ha]]
    exact hc.tendsto
  have hs' : Tendsto (fun x => x+p) (𝓝 0) (𝓝 p) := by
    simpa using (show Continuous (fun x : B => x+p) from continuous_id.add continuous_const).tendsto 0
  filter_upwards [hs'.eventually (hs (ht.eventually h))] with x hx
  rintro ⟨u,v⟩ ⟨hz,hπ⟩ rfl
  change π (v+a) = u+p at hπ
  simpa only [embed,hπ,add_sub_cancel_right] using hx (v+a) ⟨hz,hπ⟩

end Oka.FiniteMap
