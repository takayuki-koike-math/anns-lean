module

public import ANNS.ChapterIII.RemovePluriharmonic

/-! # ANNS III.2.95. Connectedness of the complement by extending a locally constant two-valued function. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open MeasureTheory

variable {E L T : Set X} {φ ψ : X → WithBot ℝ}

open Plurisubharmonic.Envelope

theorem binary_constant [PreconnectedSpace X] (h : Continuous f) (hd : Dense Eᶜ)
    (hv : ∀ z ∈ Eᶜ, f z = 0 ∨ f z = 1) (x y : X) (hx : f x = 0) (hy : f y = 1) :
    False := by
  let S := {z | f z = 0}
  let T := {z | f z = 1}
  have hs : IsClosed S := isClosed_eq h continuous_const
  have ht : IsClosed T := isClosed_eq h continuous_const
  have hall : ∀ z, z ∈ S ∪ T :=
    fun z ↦ closure_minimal (t := S ∪ T) (fun u hu ↦ hv u hu) (hs.union ht) (hd z)
  have hu : univ ⊆ Sᶜ ∪ Tᶜ := by
    intro z _
    by_cases hz : f z = 0
    · exact Or.inr (show f z ≠ 1 by simp [hz])
    exact Or.inl hz
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_univ Sᶜ Tᶜ hs.isOpen_compl ht.isOpen_compl hu
    ⟨y,trivial,show f y ≠ 0 by simp [hy]⟩ ⟨x,trivial,show f x ≠ 1 by simp [hx]⟩
  exact (hall z).elim hz hz'

theorem remark_2_95 [ConnectedSpace X] (he : A.Pluripolar E) (hc : IsClosed E) :
    IsConnected Eᶜ := by
  refine ⟨he.dense_compl.nonempty,?_⟩
  rintro S T hs ht hst ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
  by_contra hn
  let v : X → ℂ := fun z ↦ if z ∈ S then 0 else 1
  have hz (z) (h : z ∈ S) : v z = 0 := ite_eq_left h
  have hw (z) (h : z ∈ Eᶜ) (k : z ∈ T) : v z = 1 :=
    ite_eq_right fun hz' ↦ hn ⟨z,h,hz',k⟩
  have hp : A.PluriharmonicOn v Eᶜ := by
    intro z hz'
    have hl : ∀ᶠ w in 𝓝 z, v w = v z := by
      rcases hst hz' with h|h
      · exact (hs.eventually_mem h).mono fun w h' ↦ (hz _ h').trans (hz _ h).symm
      filter_upwards [ht.mem_nhds h,hc.isOpen_compl.mem_nhds hz'] with w h' h''
      exact (hw w h'' h').trans (hw _ hz' h).symm
    exact (Good.pluri (A := A) (f := fun _ ↦ v z) analyticAt_const).congr (hl.mono fun _ he ↦ he.symm)
  have hb : Removal.BoundedNear E v := fun _ _ ↦ ⟨1,Eventually.of_forall fun z ↦ by
    unfold v
    split <;> simp⟩
  obtain ⟨g,⟨hg,eg⟩,_⟩ := lemma_2_94_pluriharmonic he hc hp hb
  exact binary_constant hg.global_continuous he.dense_compl
    (fun z h ↦ (hst h).imp (fun k ↦ (eg h).trans (hz z k)) (fun k ↦ (eg h).trans (hw z h k)))
    x y ((eg hx).trans (hz x hx')) ((eg hy).trans (hw y hy hy'))

end Atlas

end ANNS.ChapterIII.ComplexGeometry
