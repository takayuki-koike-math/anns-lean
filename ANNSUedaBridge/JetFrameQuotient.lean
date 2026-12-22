module

public import ANNSUedaBridge.JetFrameAction

/-! # ANNS IV.6.7. Frames form a principal homogeneous space under the global units. -/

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

theorem assemble (hc : C ⊆ ⋃ i,U i)
    (a : ∀ i, Section (E := ℂ × ℂ) C n (P.patches C i))
    (h : ∀ i j (p : C) (hi : p ∈ P.patches C i) (hj : p ∈ P.patches C j),
      (a i).val ⟨p,hi⟩ = (a j).val ⟨p,hj⟩) :
    ∃ u : Space C n, ∀ i (p : P.patches C i), ev p.val n u = (a i).val p := by
  choose j hj using P.covers_patches hc
  let b (p : (⊤ : Opens C)) := (a (j p.val)).val ⟨p.val,hj p.val⟩
  have hb : (localPredicate (E := ℂ × ℂ) C n).pred (U := ⊤) b := by
    intro p
    obtain ⟨W,hp,i,A,he⟩ := (a (j p.val)).property ⟨p.val,hj p.val⟩
    refine ⟨W,hp,homOfLE le_top,A,?_⟩
    funext q
    exact (congrFun he q).trans (h _ _ q.val (i.le q.property) (hj q.val))
  exact ⟨⟨b,hb⟩,fun i p => h _ i p.val (hj p.val) p.property⟩

variable (s : P.JetSection C n)

theorem at_unit (hs : s.Generates) (i : J) (p : P.patches C i) :
    IsUnit ((s.part i).val p) :=
  (hs i).map (evaluation C n _ p)

theorem free (hc : C ⊆ ⋃ i,U i) (hs : s.Generates) :
    Injective s.twist := by
  intro a b hab
  apply GlobalJet.ext
  intro p
  obtain ⟨i,hi⟩ := P.covers_patches hc p
  have he := congrArg (fun u : P.JetSection C n => (u.part i).val ⟨p,hi⟩) hab
  exact (s.at_unit hs i ⟨p,hi⟩).mul_right_cancel he

theorem transitive (hc : C ⊆ ⋃ i,U i) (hs : s.Generates) (t : P.JetSection C n)
    (ht : t.Generates) : ∃ u : Space C n, IsUnit u ∧ s.twist u = t := by
  let a i := (ht i).unit * (hs i).unit⁻¹
  let b i := (a i).val
  have he (i : J) (p : P.patches C i) :
      (b i).val p * (s.part i).val p = (t.part i).val p := by
    have hz : b i * s.part i = t.part i :=
      congrArg Units.val (show a i * (hs i).unit = (ht i).unit from inv_mul_cancel_right _ _)
    exact congrArg (fun v => evaluation C n _ p v) hz
  have h (i j : J) (p : C) (hi : p ∈ P.patches C i) (hj : p ∈ P.patches C j) :
      (b i).val ⟨p,hi⟩ = (b j).val ⟨p,hj⟩ := by
    apply (s.at_unit hs i ⟨p,hi⟩).mul_right_cancel
    rw [he,t.eqn i j p hi hj,s.eqn i j p hi hj,mul_left_comm,he]
  obtain ⟨u,hu⟩ := assemble hc b h
  refine ⟨u,jet_unit _ ?_,?_⟩
  · intro p
    obtain ⟨i,hi⟩ := P.covers_patches hc p.val
    change pointValue C n p.val (ev p.val n u) ≠ 0
    rw [hu i ⟨p.val,hi⟩]
    exact ((a i).isUnit.map
      ((pointValue C n p.val).comp (evaluation C n _ ⟨p.val,hi⟩))).ne_zero
  apply ext
  intro i
  apply Subtype.ext
  funext p
  change ev p.val n u * (s.part i).val p = _
  rw [hu i p,he]

end JetSection
end Line

end
end ANNS.ChapterIV.SmoothCurve
