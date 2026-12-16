module

public import Oka.SteinFrames

/-! Runge approximation with interpolation at one prescribed point.
The error is small on an ambient polydisc in a fixed system of generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {M : SheafOfModules.{0} A.R} {E : Tower A}


theorem Piece.approx (P : Piece A) (H : IsStein A) {S : Set X} (hs : S.Subsingleton)
    {B : Set X} (hb : IsCompact B) (i : (U : Set X) ⊆ B) (k : P.inner ≤ U)
    {f : P.V → ℂ} (hf : AnalyticOnNhd ℂ f P.K) {ε : ℝ} (he : 0 < ε)
    {a : Coeff A.R P.inner} (ha : ∀ x : P.inner, A.ev x a = f (P.f x)) :
    ∃ b : Coeff A.R U, (∀ x : P.inner, x.val ∈ S →
        A.ev x (a - ρ A.R k b) = 0) ∧ P.Lift (a - ρ A.R k b) ε := by
  obtain ⟨g,hg,ht⟩ := runge P.brick.compact P.brick.convex
    (P.brick.compact.union (hb.image P.continuous)) hf (half_pos he)
  have h : ∃ c : ℂ, ‖c‖ < ε / 2 ∧ ∀ x : P.inner, x.val ∈ S → f (P.f x) - g (P.f x) = c := by
    by_cases hx : ∃ x : P.inner, x.val ∈ S
    · obtain ⟨x,hx⟩ := hx
      exact ⟨_,ht _ (P.small x.property.2),fun y hy => by rw [hs hy hx]⟩
    · exact ⟨0,by simpa using half_pos he,fun y hy => (hx ⟨y,hy⟩).elim⟩
  obtain ⟨c,hc,ec⟩ := h
  obtain ⟨b,eb⟩ := H.calculus P.s U (fun z => g z + c)
    (fun x hx => (hg _ (.inr ⟨x,i hx,rfl⟩)).add analyticAt_const)
  have eq (x : P.inner) : A.ev x (a - ρ A.R k b) = f (P.f x) - g (P.f x) - c := by
    rw [map_sub,ha,A.res,eb,sub_add_eq_sub_sub]
  refine ⟨b,fun x hx => by rw [eq,ec x hx,sub_self],fun z => f z - g z - c,?_,?_,eq⟩
  · exact ((hf.mono P.small).sub (hg.mono (fun z hz => .inl (P.small hz)))).sub analyticOnNhd_const
  · intro z hz
    exact (norm_sub_le _ _).trans ((add_le_add (ht z (P.small hz)).le hc.le).trans
      (le_of_eq (add_halves ε)))

namespace Frame
variable (F : Frame E M)

theorem approx [T2Space X] (H : IsStein A) (h : Coherent A.R M)
    {S : Set X} (hs : S.Subsingleton) {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n) :
    E.Approx (F.Small S ε) := by
  intro n s
  obtain ⟨a,f,hf,ha,ea⟩ := F.represent H h n s
  choose b hb hb' using fun j => (E.P n).approx H hs (E.P (n+2)).compact
    (fun _ hx => (E.P (n+2)).to_B ((E.P (n+2)).inner_le hx)) (shrink E n)
    (hf j) (he n) (ha j)
  let t : Sec M (E.L (n+2)) := ∑ j, b j • F.g n j
  let d : F.Row n := fun j => ρ A.R (shrink E n) (b j)
  refine ⟨t,a - d,?_,fun j => hb j,hb'⟩
  rw [map_sub,ea,map_sub]
  congr 1
  change (∑ j, d j • F.gen n j) = rst M (E.inc n) (rst M (E.inc (n+1)) t)
  rw [rst_rst]
  unfold t
  simp only [rst_sum,rst_smul]
  rfl

end Frame

end Oka.Stein
