module

public import ANNS.ChapterIII.ComplementConnected

/-! # ANNS III.2.43. A separation of a dense patch on a prime germ is trivial near the centre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

variable {S G H : Set V} {b : V → ℂ}

/-- Two open sets split the given patch into disjoint parts as germs. -/
def SplitAt (S G H : Set V) (a : V) : Prop :=
  ∀ᶠ z in 𝓝 a, z ∈ S → (z ∈ G ↔ z ∉ H)

omit [NormedSpace ℂ V] in
theorem SplitAt.symm (h : SplitAt S G H a) : SplitAt S H G a :=
  h.mono fun _ hz hs ↦ by rw [hz hs,not_not]

theorem SplitAt.weak (h : SplitAt S G H a) (hg : IsOpen G) (hh : IsOpen H) :
    WeakGerm S a (flag G) := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [Filter.Eventually.eventually_nhds h] with z hz hs
  refine ⟨?_,flag_bound _ _⟩
  by_cases hG : z ∈ G
  · refine ⟨fun _ ↦ 1,analyticAt_const,?_⟩
    filter_upwards [hg.mem_nhds hG] with w hw _
    exact (show flag G w = 1 from ite_eq_left hw).symm
  have hH : z ∈ H := (hz.self_of_nhds hs).not.mp hG |> not_not.mp
  refine ⟨fun _ ↦ 0,analyticAt_const,?_⟩
  filter_upwards [hh.mem_nhds hH,hz] with w hw he hsw
  exact (show flag G w = 0 from ite_eq_right fun hgw ↦ (he hsw).mp hgw hw).symm

theorem flag_zero {u : V → ℂ} (hu : AnalyticAt ℂ u a) (hc : Clears S a b)
    (he : ∀ᶠ z in 𝓝 a, z ∈ S → u z = b z * flag G z) (hs : S ⊆ Z)
    (hz : germAt u a hu ∈ ideal Z a) : ∀ᶠ z in 𝓝 a, z ∈ S → z ∉ G := by
  filter_upwards [(mem_ideal hu).mp hz,he,hc.nz] with z hz' he' hn hS hG
  have e := hz' (hs hS)
  rw [he' hS,flag,ite_eq_left hG,mul_one] at e
  exact hn hS e

theorem prime_separation (hp : (ideal Z a).IsPrime) (hs : S ⊆ Z) (hd : DenseAlong S Z a)
    (hc : Clears S a b) (hg : IsOpen G) (hh : IsOpen H) (h : SplitAt S G H a) :
    (∀ᶠ z in 𝓝 a, z ∈ S → z ∉ G) ∨ (∀ᶠ z in 𝓝 a, z ∈ S → z ∉ H) := by
  obtain ⟨u,hu,he⟩ := hc.clear _ (h.weak hg hh)
  obtain ⟨v,hv,hf⟩ := hc.clear _ (h.symm.weak hh hg)
  have hz : germAt u a hu * germAt v a hv ∈ ideal Z a := by
    rw [← germAt_mul]
    apply (mem_ideal (hu.mul hv)).mpr
    apply dense_zero hd (Eventually.of_forall fun _ ↦ @hs _) (weak_of_analytic _ (hu.mul hv))
    filter_upwards [he,hf,h] with z h1 h2 h3 hS
    rw [Pi.mul_apply,h1 hS,h2 hS]
    by_cases hz : z ∈ G
    · simp [flag,(h3 hS).mp hz]
    simp [flag,hz]
  exact (hp.mem_or_mem hz).imp (flag_zero hu hc he hs) (flag_zero hv hc hf hs)

end ANNS.ChapterIII.Parametrization
