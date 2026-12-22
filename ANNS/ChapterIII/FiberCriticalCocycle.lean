module

public import ANNS.ChapterIII.FiberSharpConvergence

/-! # ANNS III.2.207–208. Simultaneous choices valid on every smaller radial domain. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Sharp

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
variable {δ : ℕ → ℝ} {k : ℕ → ℕ} {ρ R S : ℝ} {m : ℕ}
variable {i j : I} {v : ℝ} {t : ℕ → ℝ}

structure Critical (a : Edges U Torus) (A : Opens ℂ) (ρ : ℝ) where
  weight : ℕ → ℝ
  degrees : ℕ → ℕ
  ok : Admissible A weight
  radius : Threshold degrees (forced (error a) weight) ρ

namespace Critical

variable (q : Critical a A ρ)

def restrict (d : D ≤ A) : Critical a D ρ := ⟨q.weight,q.degrees,q.ok.restrict d,q.radius⟩

def value := series a q.weight

theorem hol (B : Atlas X) (ha : Closed a) (r : Radial A) :
    Overlap.Cocycle B a A q.value := q.ok.cocycle r B ha

theorem vanishing (B : Atlas X) (r : Radial A) :
    Overlap.CoefficientsVanish B a A q.value := q.ok.vanishing r B a

variable [CompactSpace X] [ConnectedSpace X]
variable (hu : iSup U = ⊤) (ha : Closed a) (hn : ¬ IsOfFinAddOrder (classOf hu a ha))
include hn

theorem obstruction (r : Radial A) (hw : w ∈ A) (hρ : ρ < ‖w‖) :
    ¬ Overlap.Exact B a A q.value :=
  nonexact hu ha hn q.ok r q.radius hw hρ

theorem nontrivial (q : Critical a A 0) (r : Radial A) :
    ¬ Overlap.Exact B a A q.value :=
  everywhere hu ha hn q.ok r le_rfl q.radius

end Critical

open Kazama Kazama.Suspension

theorem outside_disk {b : Bool} (hρ : 0 ≤ ρ) (s : ρ < S) :
    ∃ w ∈ disc b S, ρ < ‖w‖ := by
  obtain ⟨u,hu,hs⟩ := exists_between s
  have hp := hρ.trans_lt hu
  exact ⟨u,from_star (Complex.ofReal_ne_zero.mpr hp.ne')
    (by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]),
    by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]⟩

theorem subdisk (b : Bool) (d : S ≤ R) : disc b S ≤ disc false R :=
  fun _ hw => mem_disc.mpr ⟨(mem_disc.mp hw).1.trans_le d,by simp⟩

theorem inside_disk (hρ : 0 < ρ) (d : D ≤ disc false R)
    (sm : ∀ w ∈ D, ‖w‖ ≤ ρ * R) (r : Radial D) :
    Overlap.Inside (disc false R) D ρ := by
  refine ⟨d,hρ,?_⟩
  intro w hw
  obtain ⟨T,hT,l⟩ := (Overlap.Inside.full r).2.2 w hw
  have j := sm _ hT.2
  rw [one_mul] at l
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT.1] at j
  have k := l.trans_le j
  obtain ⟨u,hu,hs⟩ := exists_between ((div_lt_iff₀' hρ).mpr k)
  have hp : 0 < u := lt_of_le_of_lt (by positivity) hu
  refine ⟨u,⟨hp,from_star (Complex.ofReal_ne_zero.mpr hp.ne') ?_⟩,(div_lt_iff₀' hρ).mp hu⟩
  rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]

end ANNS.ChapterIII.FiberExpansion.Sharp

