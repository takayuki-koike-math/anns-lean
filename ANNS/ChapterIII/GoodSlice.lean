module

public import ANNS.ChapterIII.TranslatingSheets

/-! # ANNS III.2.44. A connected dense part avoiding any proper subgerm -/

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

variable {A Y : Set (Space n)} {x : Space n}

theorem connected_slice (hA : AnalyticSetAt A x) (ha : x ∈ A) (hp : (ideal A x).IsPrime)
    (hd : ringKrullDim (Oka.Third.LocalRing A x) = m) (hy : AnalyticSetAt Y x)
    (hn : ¬ ∀ᶠ z in 𝓝 x, z ∈ A → z ∈ Y) {N : Set (Space n)} (hN : N ∈ 𝓝 x) :
    ∃ (U C : Set (Space n)) (f : Space n → Space m), IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧
      IsConnected C ∧ C ⊆ A ∩ U ∧ A ∩ U ⊆ closure C ∧
      ∀ z ∈ C, z ∉ Y ∧ LocalSheet f A z := by
  rw [← centered_ideal] at hp
  rw [← centered_dimension] at hd
  rw [eventually_center x] at hn
  obtain ⟨L,d,q,he,hs⟩ := avoid_germ (centered_analytic hA)
    (by simpa [centered] using ha) hp hd (centered_analytic hy) hn
  have hN' : ∀ᶠ z in 𝓝 (0 : Space n), z+x ∈ N :=
    (eventually_center x (P := fun w ↦ w ∈ N)).mp hN
  obtain ⟨r,s,hr,_,hs',_,hsub,P⟩ := hs _ (he.and hN') 1 zero_lt_one
  let e := Homeomorph.addRight x
  let Q := box L r s
  let C := overSet (project L) (centered A x ∩ Q) (away (disc m r) d)
  refine ⟨e '' Q,e '' C,fun z ↦ project L (z-x),e.isOpenMap _ (box_open L r s),
    ⟨0,box_mem L hr hs',zero_add x⟩,?_,P.connected.image e e.continuous.continuousOn,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hsub hz).2
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨hz.1.1,z,hz.1.2,rfl⟩
  · rintro _ ⟨hz,w,hw,rfl⟩
    exact image_closure_subset_closure_image e.continuous ⟨w,P.dense ⟨hz,hw⟩,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨(hsub hz.1.2).1 hz.1.1 hz.2.2,movedSheet A x (box_open L r s) P hz⟩

end ANNS.ChapterIII.Parametrization
