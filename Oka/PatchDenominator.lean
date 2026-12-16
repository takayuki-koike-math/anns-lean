module

public import Oka.Gluing

/-! Combining common denominators on components of different dimensions. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {S T A B Z X : Set V} {a : V} {f : V → ℂ}

def Separates (S X : Set V) (a : V) :=
  ∃ d, Clears S a d ∧ ∀ᶠ z in 𝓝 a, z ∈ X → d z = 0

theorem Separates.off (h : Separates S X a) : ∀ᶠ z in 𝓝 a, z ∈ S → z ∉ X := by
  obtain ⟨d,hd,he⟩ := h
  filter_upwards [hd.nz,he] with z hz hz' hs hx using hz hs (hz' hx)

theorem Separates.empty (X : Set V) (a : V) : Separates ∅ X a := by
  refine ⟨fun _ => 0,⟨analyticAt_const,by simp,?_⟩,by simp⟩
  exact fun _ _ => ⟨fun _ => 0,analyticAt_const,by simp⟩

theorem Clears.separate {b : V → ℂ} (hb : Clears S a b)
    (hf : AnalyticAt ℂ f a) (hz : ∀ᶠ z in 𝓝 a, z ∈ X → f z = 0)
    (hn : ∀ᶠ z in 𝓝 a, z ∈ S → f z ≠ 0) : Separates S X a := by
  refine ⟨fun z => f z * b z,⟨hf.mul hb.hol,?_,?_⟩,?_⟩
  · filter_upwards [hb.nz,hn] with z hz h' hs using mul_ne_zero (h' hs) (hz hs)
  · intro g hg
    obtain ⟨u,hu,he⟩ := hb.clear _ hg
    refine ⟨fun z => f z * u z,hf.mul hu,?_⟩
    filter_upwards [he] with z h' hs
    rw [h' hs,mul_assoc]
  · filter_upwards [hz] with z h' hx
    rw [h' hx,zero_mul]

theorem Separates.union (h : Separates S (X ∪ B) a) (k : Separates T (X ∪ A) a)
    (hs : ∀ᶠ z in 𝓝 a, z ∈ S → z ∈ A) (ht : ∀ᶠ z in 𝓝 a, z ∈ T → z ∈ B) :
    Separates (S ∪ T) X a := by
  obtain ⟨u,hu,hue⟩ := h
  obtain ⟨v,hv,hve⟩ := k
  refine ⟨fun z => u z ^ 2 + v z ^ 2,⟨(hu.hol.pow _).add (hv.hol.pow _),?_,?_⟩,?_⟩
  · filter_upwards [hu.nz,hv.nz,hue,hve,hs,ht] with z hz hw hu' hv' hsz htz h'
    rcases h' with h'|h'
    · simpa [hv' (Or.inr (hsz h'))] using pow_ne_zero 2 (hz h')
    · simpa [hu' (Or.inr (htz h'))] using pow_ne_zero 2 (hw h')
  · intro g hg
    obtain ⟨p,hp,hpe⟩ := hu.clear g (hg.restrict (Eventually.of_forall fun _ => Or.inl))
    obtain ⟨q,hq,hqe⟩ := hv.clear g (hg.restrict (Eventually.of_forall fun _ => Or.inr))
    refine ⟨fun z => u z * p z + v z * q z,(hu.hol.mul hp).add (hv.hol.mul hq),?_⟩
    filter_upwards [hpe,hqe,hue,hve,hs,ht] with z hz hw hu' hv' hsz htz h'
    rcases h' with h'|h'
    · rw [hv' (Or.inr (hsz h')),hz h']
      ring
    · rw [hu' (Or.inr (htz h')),hw h']
      ring
  · filter_upwards [hue,hve] with z hz hw hx
    simp [hz (Or.inl hx),hw (Or.inl hx)]

end Oka.Third
