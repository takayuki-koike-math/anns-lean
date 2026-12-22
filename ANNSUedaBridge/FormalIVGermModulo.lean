module

public import ANNSUedaBridge.FormalIVGermColon

/-! # ANNS IV.2.14. Local representatives modulo a finite system and division by one germ -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

variable {D E : Ideals R} {a f g : Family R}

/-- Sections of the quotient near a point, without a choice of a global lift. -/
def Modulo (D : Ideals R) (f : Family R) (x : R.space) : Prop :=
  ∃ g : Family R, Regular g x ∧ ∀ᶠ y in 𝓝 x, f y - g y ∈ D y

theorem Regular.modulo (h : Regular f x) (D : Ideals R) : Modulo D f x :=
  ⟨f,h,Eventually.of_forall fun y => by rw [sub_self]; exact (D y).zero_mem⟩

theorem Modulo.eventually (h : Modulo D f x) : ∀ᶠ y in 𝓝 x, Modulo D f y := by
  obtain ⟨b,r,e⟩ := h
  exact (r.eventually.and (eventually_eventually_nhds.mpr e)).mono fun _ z => ⟨b,z.1,z.2⟩

theorem Modulo.mono (h : Modulo D f x) (le : ∀ y, D y ≤ E y) : Modulo E f x := by
  obtain ⟨b,r,e⟩ := h
  exact ⟨b,r,e.mono fun y hy => le y hy⟩

theorem Modulo.member (h : Modulo D f x) (d : FiniteNear D x) (e : f x ∈ D x) :
    ∀ᶠ y in 𝓝 x, f y ∈ D y := by
  obtain ⟨b,r,p⟩ := h
  have t : b x ∈ D x := by
    simpa only [sub_sub_cancel] using (D x).sub_mem e p.self_of_nhds
  filter_upwards [p,d.member r t] with y hy k
  simpa only [sub_add_cancel] using (D y).add_mem hy k

theorem decompose {z : LocalRing R x} (e : z ∈ enlarge D a x) :
    ∃ t : LocalRing R x, z - t * a x ∈ D x := by
  obtain ⟨w,hw,r,hr,wr⟩ := Submodule.mem_sup.mp e
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hr
  exact ⟨t,by rwa [← wr,mul_comm t,add_sub_cancel_right]⟩

/-- Division is made pointwise. A change of representative changes the resulting
quotient by the colon ideal, so its class still has a local representative. -/
theorem divide_local (h : Modulo D f x) (d : FiniteNear D x) (r : Regular a x)
    (t : Family R) (q : ∀ᶠ y in 𝓝 x, f y - t y * a y ∈ D y) :
    Modulo (colon D a) t x := by
  obtain ⟨b,g,w⟩ := h
  obtain ⟨v,l,s⟩ := realize (t x)
  have e : (b - v * a) x ∈ D x := by
    rw [Pi.sub_apply,Pi.mul_apply,s]
    simpa only [sub_sub_sub_cancel_left] using (D x).sub_mem q.self_of_nhds w.self_of_nhds
  refine ⟨v,l,?_⟩
  filter_upwards [q,w,d.member (g.sub (l.mul r)) e] with y u p z
  rw [colon,mem_multiplyBack,sub_mul]
  have k : f y - v y * a y ∈ D y := by
    simpa only [Pi.sub_apply,Pi.mul_apply,sub_add_sub_cancel] using (D y).add_mem p z
  simpa only [sub_sub_sub_cancel_left] using (D y).sub_mem k u

end Frisch

end ANNS.ChapterIV.SteinLimit
