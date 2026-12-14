module

public import ANNS.ChapterI.VerticalTransport

/-! # I.8.42. Characterization of actual parallel transport along a path. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.FlatMaps

open CousinData CousinData.Cocycle LinearOpenPresheaf
variable {ι T M G : Type*} [TopologicalSpace T] [TopologicalSpace M]
    [Group G] [TopologicalSpace G] {d : Cocycle ι (T × M) G} {U V : Opens M}


variable {X : Type*} [TopologicalSpace X] (c : Cocycle ι X G)

/-- Start at the identity and keep the image of every initial vector constant
in each parallel frame. The multiplier is in the chosen native frame at each point. -/
def IsTransport (γ : T → X) (a : T) (w : T → G) : Prop :=
  w a=1 ∧ ∀ t i,γ t ∈ c.U i → ∀ᶠ s in 𝓝 t,
    c.transition i (c.cover (γ s)).choose (γ s)*w s=
      c.transition i (c.cover (γ t)).choose (γ t)*w t

variable {c} {γ : T → X} {a : T} {u v : T → G}

theorem IsTransport.unique [PreconnectedSpace T] (hu : IsTransport c γ a u)
    (hv : IsTransport c γ a v) : u=v := by
  have hl : IsLocallyConstant (fun t ↦ (u t)⁻¹*v t) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨i,hi⟩ := c.cover (γ t)
    filter_upwards [hu.2 t i hi,hv.2 t i hi] with s hs hs'
    have h := congrArg₂ (fun g h : G ↦ g⁻¹*h) hs hs'
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using h
  funext t
  have he : (u t)⁻¹*v t=(u a)⁻¹*v a := hl.apply_eq_of_preconnectedSpace t a
  rw [hu.1,hv.1,inv_one,mul_one] at he
  exact (inv_mul_eq_one.mp he)

theorem IsTransport.reparam {S : Type*} [TopologicalSpace S] (hu : IsTransport c γ a u)
    (p : S → T) (hp : Continuous p) {b : S} (hb : p b=a) :
    IsTransport c (γ ∘ p) b (u ∘ p) :=
  ⟨by simp [hb,hu.1],fun s i h ↦ (hp.tendsto s).eventually (hu.2 _ _ h)⟩

theorem along_path (d : Cocycle ι (T × M) G) (hd : d.IsFlat)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [LocallyPathConnectedSpace T] [ContractibleSpace T] (a : T) (y : M) :
    IsTransport d (fun t ↦ (t,y)) a (fun t ↦ transport d hd E a (t,y)) := by
  refine ⟨transport_start d hd E a y,?_⟩
  intro t i hi
  let j := (d.cover (a,y)).choose
  have hj : (a,y) ∈ d.U j := (d.cover _).choose_spec
  have h (s : T) : change (d.pullback (slice M a)) d Prod.snd
      (vertical d hd E a).val j i (s,y)=
      d.transition i (d.cover (s,y)).choose (s,y)*transport d hd E a (s,y) := by
    change _*d.transition j j (a,y)=_
    rw [d.transition_self j hj,mul_one]
    rfl
  have h₀ := (vertical d hd E a).parallel j i (t,y) hj hi
  filter_upwards [((continuous_id.prodMk (continuous_const (y:=y))).tendsto t).eventually h₀]
    with s hs
  exact (h s).symm.trans (hs.trans (h t))

theorem along_homotopy (c : Cocycle ι X G) (hc : c.IsFlat)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    [LocallyPathConnectedSpace T] [ContractibleSpace T] (H : C(T × M,X)) (a : T) (y : M) :
    IsTransport c (fun t ↦ H (t,y)) a (fun t ↦
      transport (c.pullback H) (c.pullback_isFlat _ hc) E a (t,y)) :=
  along_path (c.pullback H) (c.pullback_isFlat _ hc) E a y

end ANNS.FlatMaps
