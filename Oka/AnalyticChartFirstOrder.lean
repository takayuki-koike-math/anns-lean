module

public import Oka.AnalyticChartOperations
public import Oka.AmbientJetExtension

/-! Enlarge a local analytic chart by a finite set of pairwise annihilating functions. Only the centre needs a generation hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm AnalyticChart RegularSequence AmbientJet
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable {E : Thickening R A} {d : ℂ →+* Coeff R ⊤} {x : X}
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y} {b : Atlas B}
variable {j : X → Y} {a : ∀ t : X, baseStalk B (j t) →+* stalk R t}
variable {I : Type} [Fintype I] {n : I → ∀ t, stalk R t}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {Z : Set V} {u : Y → V} {v : V → Y}

structure FirstOrder (E : Thickening R A) (d : ℂ →+* Coeff R ⊤) (b : Atlas B)
    (j : X → Y) (a : ∀ t : X, baseStalk B (j t) →+* stalk R t)
    (n : I → ∀ t, stalk R t) (x : X) : Prop where
  cont : ContinuousAt j x
  residue : ∀ᶠ t in 𝓝 x, ∀ r, StalkRing.eval E t (a t r) = StalkRing.eval (unthick B) (j t) r
  constants : ∀ᶠ t in 𝓝 x, ∀ w, a t (scalar b (j t) w) = global R t (d w)
  sections : ∀ w : Y → ℂ, Hol B (j x) w → SectionAt R x (fun t => a t (value B (j t) w))
  square : ∀ t i k, n i t * n k t = 0
  regular : ∀ i, SectionAt R x (n i)
  span : ∀ s : stalk R x, ∃ (r : baseStalk B (j x)) (c : I → baseStalk B (j x)),
    a x r + ∑ i, a x (c i) * n i x = s

namespace FirstOrder
variable (h : FirstOrder E d b j a n x)

include h in
theorem vanish (t : X) (i : I) : StalkRing.eval E t (n i t) = 0 := by
  have w := congrArg (StalkRing.eval E t) (h.square t i i)
  rw [map_mul,map_zero] at w
  exact (mul_self_eq_zero.mp w)

variable {t : X}

/-- Default outside the chart, where no regularity is required. -/
def maps (Z : Set V) (u : Y → V) (v : V → Y) (t : X) :
    base (origin I (u (j t))) →+* stalk R t := by
  let _ := StalkRing.ring E t
  exact if k : Param B Z u v (j t) then
    AmbientJet.hom k (a t) (fun i => n i t) (h.square t)
  else ((global R t).comp d).comp
    (StalkRing.eval (unthick (whole _)) (pt (origin I (u (j t)))))

theorem formula (k : Param B Z u v (j t)) (r : base (origin I (u (j t)))) :
    h.maps Z u v t r = a t (restriction k I r) + ∑ i, a t (normal k i r) * n i t := by
  rw [maps,dite_eq_left k]
  rfl

theorem onto (k : Param B Z u v (j x)) : Function.Surjective (h.maps Z u v x) := by
  rw [maps,dite_eq_left k]
  let _ := StalkRing.ring E x
  exact hom_surjective k (a x) (fun i => n i x) (h.square x) h.span

theorem value_map (k : Param B Z u v (j t))
    (e : ∀ r, StalkRing.eval E t (a t r) = StalkRing.eval (unthick B) (j t) r)
    (r : base (origin I (u (j t)))) :
    StalkRing.eval E t (h.maps Z u v t r) =
      StalkRing.eval (unthick (whole _)) (pt (origin I (u (j t)))) r := by
  rw [h.formula k,map_add,map_sum,e,AmbientJet.evaluate]
  simp [map_mul,h.vanish]

theorem scalar_map (k : Param B Z u v (j t))
    (e : ∀ w, a t (scalar b (j t) w) = global R t (d w)) (w : ℂ) :
    h.maps Z u v t (scalar (AmbientJet.atlas _) (pt (origin I (u (j t)))) w) =
      global R t (d w) := by
  rw [h.formula k,AmbientJet.constant k b,e]
  simp [normal_constant]
end FirstOrder
end Oka.Grauert.AnalyticChart
