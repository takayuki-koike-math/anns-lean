module

public import Oka.ConvexFrame

/-! Original coordinates on a Stein model are holomorphic germs of the new global functions on the quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

namespace Model
open Stein.Open
variable [LocallyCompactSpace X] (H : Convex A) (M : Model A U)
variable [T2Space X] [SecondCountableTopology X] (a : Atlas A)
variable (P : Piece M.B)
variable (hK : IsCompact K) (hu : A.hull K ⊆ U) (i : (M.back P.outer : Set X) ⊆ K)
include hK hu i
open SteinFactor (restrict restrict_tuple lift_coordinates change_coordinates)

theorem recover (z : inner H U) (hz : M.comparison H z ∈ P.inner) :
    ∃ (t : P.I → (functions H a).Global) (r : P.V → P.V),
      ∀ᶠ w in 𝓝 z, AnalyticAt ℂ r ((functions H a).tuple t w.val) ∧
        r ((functions H a).tuple t w.val) = P.f (M.comparison H w) := by
  obtain ⟨ε,he,d⟩ := stability (G := P.G) (p := P.f (M.comparison H z)) hz.2
  obtain ⟨t,g,hg,b,e⟩ := M.approximate_tuple H a P hK hu i he
  obtain ⟨r,hr⟩ := d g hg b
  refine ⟨t,r,?_⟩
  have c := M.comp_cont H a
  filter_upwards [(c.tendsto z).eventually (P.inner.isOpen.mem_nhds hz),
    ((P.continuous.comp c).tendsto z).eventually hr] with w hw hd
  have f : (functions H a).tuple t w.val =
      P.f (M.comparison H w) + g (P.f (M.comparison H w)) := by
    have e' := e (atSection H w) hw
    rw [show point A (atSection H w).val = w.val from point_select _] at e'
    exact e'
  rw [f]
  exact hd

theorem coordinates (z : inner H U) (hz : M.comparison H z ∈ P.inner) :
    ∃ (t : P.I → (functions H a).Global) (W : Opens (Space A)), z.val ∈ W ∧
      (functions H a).Coordinates t W := by
  let C := functions H a
  let Q := inner H U
  obtain ⟨t,g,hg⟩ := M.recover H a P hK hu i z hz
  obtain ⟨D,hd,hc⟩ := P.cover _ (P.inner_le hz)
  have c := M.chart H a
  obtain ⟨s,e⟩ := c.tuple P.s
  let W : Opens Q := ⟨_,D.isOpen.preimage c.emb.continuous⟩
  have hw : z ∈ W := hd
  obtain ⟨L,k,oL,hl⟩ := mem_nhds_iff.mp (hg.and (W.isOpen.mem_nhds hw))
  let V : Opens Q := ⟨L,oL⟩
  have l : V ≤ W := fun _ h => (k h).2
  refine ⟨t,up Q V,(up_mem Q z).mpr hl,lift_coordinates (change_coordinates
    ((c.coords e hc).restrict l) g (fun x hx => ?_) (fun x hx => ?_))⟩
  · rw [restrict_tuple]
    exact (k hx).1.1
  · rw [restrict_tuple,e]
    exact (k hx).1.2

end Model
end Oka.Grauert.Convexity
