module

public import ANNSUedaBridge.JetFrameQuotient

/-! # ANNS IV.6.7. Stabilization of the images of frames by the action of global units. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

namespace Line
open GlobalJet
variable {m n k : ℕ} {J : Type} {U : J → Set X} {P : Line U}
namespace JetSection

/-- Membership in every restriction image. -/
def Extendible (s : P.JetSection C m) : Prop :=
  ∀ n (h : m ≤ n), ∃ t : P.JetSection C n, t.Generates ∧ t.cut h = s

def Persistent (s : P.JetSection C m) := s.Generates ∧ s.Extendible

theorem eventual (hc : C ⊆ ⋃ i,U i) (ht : ∀ n, P.JetTrivial C n)
    (m : ℕ) (hf : FiniteDimensional ℂ (Space C m)) :
    ∃ N, ∃ h : m ≤ N, ∀ s : P.JetSection C N, s.Generates → (s.cut h).Persistent := by
  obtain ⟨N,h,r⟩ := stable m hf
  refine ⟨N,h,fun s hs => ⟨s.cut_generates h hs,?_⟩⟩
  intro n hn
  rcases le_total n N with l|l
  · exact ⟨s.cut l,s.cut_generates l hs,s.cut_comp l hn⟩
  obtain ⟨t,hg⟩ := ht n
  obtain ⟨u,hu,e⟩ := (t.cut l).transitive hc (t.cut_generates l hg) s hs
  obtain ⟨v,hv,a⟩ := r n l u hu
  refine ⟨t.twist v,t.twist_generates hg hv,?_⟩
  rw [← e,cut_twist,cut_twist,cut_comp,a]

theorem persistent_next (hc : C ⊆ ⋃ i,U i) (ht : ∀ n, P.JetTrivial C n)
    (hf : ∀ m, FiniteDimensional ℂ (Space C m)) (s : P.JetSection C m)
    (hs : s.Persistent) :
    ∃ t : P.JetSection C (m+1), t.Persistent ∧ t.cut (Nat.le_succ m) = s := by
  obtain ⟨N,h,hh⟩ := eventual hc ht (m+1) (hf _)
  obtain ⟨u,hu,he⟩ := hs.2 N ((Nat.le_succ m).trans h)
  exact ⟨u.cut h,hh u hu,(u.cut_comp _ _).trans he⟩

theorem persistent_zero (hc : C ⊆ ⋃ i,U i) (ht : ∀ n, P.JetTrivial C n)
    (hf : FiniteDimensional ℂ (Space C 0)) :
    ∃ s : P.JetSection C 0, s.Persistent := by
  obtain ⟨N,h,hh⟩ := eventual hc ht 0 hf
  obtain ⟨s,hs⟩ := ht N
  exact ⟨s.cut h,hh s hs⟩

end JetSection
end Line

end
end ANNS.ChapterIV.SmoothCurve
