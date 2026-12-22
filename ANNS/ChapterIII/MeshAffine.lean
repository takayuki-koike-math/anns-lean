module

public import ANNS.ChapterIII.ProtectedFaces

/-! # Affine functions on a relative subdivision -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Adaptive

open Nested CWBridge Descent

variable {T U : Triangulation X X} {x y : X} {s t r : Finset X} {G : Set (Set X)}
    {σ τ : Finset (Finset X)} {w z : Finset X → ℝ}


def Interpolates (T : Triangulation X X) (f : X → ℝ) : Prop :=
  ∀ s ∈ T.complex.faces, ∀ x ∈ patch T s, f x = ∑ v ∈ s, (T.homeomorph x).val v * f v

def Osc (f : X → ℝ) (s : Finset X) (d : ℝ) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, f u - f v ≤ d

variable {f : X → ℝ} {d : ℝ}

theorem Anchored.coord (h : Anchored T) (i : X) :
    Interpolates T (fun x => (T.homeomorph x).val i) := by
  intro s hs x hx
  have he (u : X) (hu : u ∈ s) : (T.homeomorph u).val i = if i = u then 1 else 0 := by
    have hm := (T.complex.isRelLowerSet_faces hs).2
      (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty _)
    by_cases hi : i = u
    · subst i
      simpa using (h u hm).2.2
    rw [ite_eq_right hi]
    exact (h u hm).2.1 _ (by simpa)
  rw [Finset.sum_congr rfl (fun u hu => congrArg ((T.homeomorph x).val u * ·) (he u hu))]
  by_cases hi : i ∈ s
  · simp [hi]
  simp [hi,hx.2.1 _ hi]

theorem Interpolates.bounds (h : Interpolates T f) (hs : s ∈ T.complex.faces)
    (hx : x ∈ patch T s) : ∃ u ∈ s, ∃ v ∈ s, f u ≤ f x ∧ f x ≤ f v := by
  obtain ⟨u,hu,hu'⟩ := s.exists_min_image f (T.complex.isRelLowerSet_faces hs).1
  obtain ⟨v,hv,hv'⟩ := s.exists_max_image f (T.complex.isRelLowerSet_faces hs).1
  refine ⟨u,hu,v,hv,?_,?_⟩
  · rw [h _ hs _ hx]
    calc
      _ = ∑ i ∈ s, (T.homeomorph x).val i * f u := by rw [← Finset.sum_mul,hx.2.2,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hu' i hi) (hx.1 i)
  rw [h _ hs _ hx]
  calc
    _ ≤ ∑ i ∈ s, (T.homeomorph x).val i * f v :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hv' i hi) (hx.1 i)
    _ = _ := by rw [← Finset.sum_mul,hx.2.2,one_mul]

theorem Interpolates.diff (h : Interpolates T f) (hs : s ∈ T.complex.faces)
    (hd : Osc f s d) (hx : x ∈ patch T s) (hy : y ∈ patch T s) :
    f x - f y ≤ d := by
  obtain ⟨_,_,v,hv,_,hx⟩ := h.bounds hs hx
  obtain ⟨u,hu,_,_,hy,_⟩ := h.bounds hs hy
  exact (sub_le_sub hx hy).trans (hd v hv u hu)

variable [Nonempty X]

theorem Interpolates.average (h : Interpolates T f) (hs : s ∈ T.complex.faces) :
    ∑ i ∈ s, f i = (s.card : ℝ) * f (mark T s) := by
  have hc : (s.card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (T.complex.isRelLowerSet_faces hs).1)).ne'
  rw [h _ hs _ (mark_carried T hs).1,mark_value T hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [barycenter,hi,hc]

theorem Interpolates.refine (h : Interpolates T f) (a : Refines T U G) : Interpolates U f := by
  intro r hr x hx
  obtain ⟨r',hl,hx'⟩ := carrier_exists hx
  obtain ⟨σ,w,hg,hf,hw,he,hu,e⟩ := a.2.obtain_flag hx'
  obtain ⟨s,hs,hs'⟩ := (T.homeomorph x).property
  have hm := sub_old hg hw he hs'
  rw [← Finset.sum_subset hl (fun i _ hi => by rw [hx'.1.2.1 _ hi,zero_mul])]
  have hi : InjOn (mark T) σ := (mark_inj T).mono (fun _ h => hf _ h)
  rw [h _ hs _ hs',he,e,hu,Finset.sum_image hi]
  simp only [mean,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [push_value hi ht,h _ hs (mark T t) (closedFace_mono (hm _ ht) (mark_carried T (hf _ ht)).1),
    mark_value T (hf _ ht),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

end Adaptive
end ANNS.ChapterIII.Triangulations
