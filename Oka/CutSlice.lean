module

public import Oka.CutTube
public import Oka.CutCorrection
public import Oka.CutIdealLift

/-! Simultaneous realization of a Stein open, its cut, and the graph of the cutting function in a cylinder. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U W L : Opens X} {I : Type} [Fintype I]
open scoped Charts Entire Tube
open Charts
variable {k : L ≤ U} {s : Coeff A.R U}


structure Slice (s : Coeff A.R U) (k : L ≤ U) where
  D : Place A U
  f : Entire.E D.V
  he : ∀ p : U, Entire.val f (D.j p) = A.ev p s
  ha : ∀ v, Second.AnalyticSetAt (range D.j) v
  cut : OpenCut A s k
  extend : ∀ a : Coeff A.R L, ∃ F : D.V × ℂ → ℂ, AnalyticOnNhd ℂ F (tube D.V) ∧
    ∀ p : L, F (D.j (Opens.inclusion k p),A.ev (Opens.inclusion k p) s) = A.ev p a

open Stein.Open in
theorem slice [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] {d : ℕ}
    (H : SteinOpen A U) (dim : EmbeddingDimensionLE (onOpen A U) d) (h : OpenCut A s k) :
    Nonempty (Slice s k) := by
  let _ := U.isOpen.locallyCompactSpace
  obtain ⟨t,_,c,ha,he⟩ := IsStein.closed_embedding H dim
  let D : Place A U := {
    n := _
    j := (onOpen A U).tuple t
    cont := (onOpen A U).tuple_cont t
    pull := by
      intro W i g hg
      obtain ⟨b,hb⟩ := IsStein.calculus H t (down U W) g (fun x hx => hg ⟨x.val,hx⟩)
      exact ⟨ρ A.R (down_le U i) b,fun p => (A.res (down_le U i) p b).trans
        (hb ⟨Opens.inclusion i p,p.property⟩)⟩
    ext := by
      intro a
      obtain ⟨f,hf,hv⟩ := he (ρ A.R (up_le U) a)
      exact ⟨Entire.ofFun f (fun v => hf v trivial),fun p => (hv p).trans (A.res (up_le U) _ _)⟩ }
  obtain ⟨f,hf⟩ := D.ext s
  exact ⟨⟨D,f,hf,ha,h,fun a => graph_extend h t c a ha (Entire.val f)
    (fun v _ => Entire.analytic f v) hf⟩⟩

namespace Slice
variable (R : Slice s k)
abbrev φ := Entire.val R.f
def O : Opens (Entire.domain R.D.V) :=
  ⟨{v | ‖R.φ v.val‖ < 1},isOpen_lt
    (((continuous_iff_continuousAt.mpr fun v => (Entire.analytic R.f v).continuousAt).comp
      continuous_subtypeVal).norm) continuous_const⟩

theorem openCut : OpenCut R.D.base R.f (show R.O ≤ R.D.whole from le_top) :=
  fun _ => Iff.rfl

theorem mem (p : L) : (R.D.trace.j (Opens.inclusion k p)).val ∈ R.O := by
  change ‖Entire.val R.f (R.D.j (Opens.inclusion k p))‖ < 1
  rw [R.he]
  exact (R.cut _).mp p.property

def small := R.D.subtrace R.O k R.mem

theorem compatible : Compatible (coeffAxis R.f (show R.O ≤ R.D.whole from le_top))
    (coeffAxis s k) R.D.trace.map R.small.map := by
  constructor
  · intro a
    apply A.ext
    intro p
    change A.ev p (R.D.trace.map (R.f * a)) = A.ev p (s * R.D.trace.map a)
    rw [R.D.trace.ev,map_mul,map_mul,R.D.trace.ev]
    exact congrArg (· * _) (R.he p)
  intro n a
  apply A.ext
  intro p
  rw [R.small.ev,ev_term,ev_term,R.D.trace.ev]
  change R.φ (R.D.j (Opens.inclusion k p)) ^ n * _ = _
  rw [φ,R.he]
  rfl

end Slice

end Oka.Grauert.Cut
