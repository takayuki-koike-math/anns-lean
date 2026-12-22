module

public import ANNSUedaBridge.GlobalJetStable

/-! # ANNS IV.6.7. Frame changes by a global function and restriction to lower thickenings. -/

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

variable (s : P.JetSection C n)

theorem ext {s t : P.JetSection C n} (h : ∀ i, s.part i = t.part i) : s = t :=
  Subtype.ext (funext h)

def cut (h : m ≤ n) : P.JetSection C m := by
  refine ⟨fun i => truncate C h _ (s.part i),?_⟩
  intro i j p hi hj
  have e := congrArg (pointTruncate (E := ℂ × ℂ) C h p) (s.eqn i j p hi hj)
  rw [map_mul] at e
  exact e

theorem cut_part (h : m ≤ n) (i : J) :
    (s.cut h).part i = truncate C h _ (s.part i) := rfl

theorem cut_refl : s.cut le_rfl = s := by
  apply ext
  exact fun i => truncate_refl C n _ (s.part i)

theorem cut_comp (h : m ≤ n) (k' : k ≤ m) :
    (s.cut h).cut k' = s.cut (k'.trans h) := by
  apply ext
  exact fun i => truncate_comp C k' h _ (s.part i)

theorem cut_generates (h : m ≤ n) (hs : s.Generates) : (s.cut h).Generates :=
  fun i => (hs i).map (truncate C h _)

def twist (u : Space C n) : P.JetSection C n := by
  refine ⟨fun i => restriction C n (homOfLE (show P.patches C i ≤ ⊤ from le_top)) u *
    s.part i,?_⟩
  intro i j p hi hj
  change ev p n u * (s.part i).val ⟨p,hi⟩ = _ * (ev p n u * (s.part j).val ⟨p,hj⟩)
  rw [s.eqn i j p hi hj,mul_left_comm]

theorem twist_at (u : Space C n) (i : J) (p : P.patches C i) :
    ((s.twist u).part i).val p = ev p.val n u * (s.part i).val p := rfl

theorem twist_generates (hs : s.Generates) {u : Space C n} (hu : IsUnit u) :
    (s.twist u).Generates :=
  fun i => (hu.map (restriction C n (homOfLE le_top))).mul (hs i)

theorem cut_twist (u : Space C n) (h : m ≤ n) :
    (s.twist u).cut h = (s.cut h).twist (down C h u) := by
  apply ext
  intro i
  rw [cut_part]
  exact map_mul (truncate C h _) _ _

end JetSection
end Line

end
end ANNS.ChapterIV.SmoothCurve
