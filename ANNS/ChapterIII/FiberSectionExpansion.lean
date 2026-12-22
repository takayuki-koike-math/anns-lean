module

public import ANNS.ChapterIII.FiberScalarMaximum

/-! # ANNS III.2.205. Holomorphic functions in unitary frames and their F^(-n) coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}

structure Section (B : Atlas X) (a : Edges U Torus) (A : Opens ℂ)
    (s : I → X → ℂ → ℂ) : Prop where
  hol : ∀ i, ProductHol B (U i) A (s i)
  comp : ∀ i j x, x ∈ U i → x ∈ U j → ∀ w ∈ A,
    s i x (transition a i j x * w) = s j x w

def terms (A : Opens ℂ) (s : I → X → ℂ → ℂ) (n : ℤ) (i : I) (x : X) :=
  expand A (s i x) n

theorem Section.terms_hol (h : Section B a A s) (p : Radial A) (n : ℤ) :
    Hol B U (terms A s n) :=
  fun i _ hx => (h.hol i).coefficient p n hx

theorem Section.transition_law (h : Section B a A s) (p : Radial A) (n : ℤ)
    (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    terms A s n j x = transition a i j x ^ n * terms A s n i x := by
  have v := (p.series ((h.hol i).fiber hi) p.base).rotate (unitary a i j x hi hj)
  have e := v.congr (g := s j x) fun w hw => h.comp i j x hi hj w (p.circle p.base hw)
  exact e.recover p.base.1 n

theorem Section.section_law (h : Section B a A s) (p : Radial A) (n : ℤ)
    (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    transition ((-n) • a) i j x * terms A s n j x = terms A s n i x := by
  rw [transition_power,h.transition_law p n i j x hi hj,zpow_neg,
    inv_mul_cancel_left₀ (zpow_ne_zero _ (transition_ne a i j x))]

theorem Section.restrict (h : Section B a A s) (i : D ≤ A) : Section B a D s :=
  ⟨fun j => (h.hol j).mono le_rfl i,fun j k x hj hk w hw => h.comp j k x hj hk w (i hw)⟩

theorem Section.terms_restrict (h : Section B a A s) (p : Radial A)
    (q : Radial D) (i : D ≤ A) (n : ℤ) (j : I) (x : X) (hj : x ∈ U j) :
    terms D s n j x = terms A s n j x :=
  congrFun (p.restrict q i ((h.hol j).fiber hj)) n

theorem Section.series (h : Section B a A s) (p : Radial A)
    (i : I) (x : X) (hi : x ∈ U i) (w : ℂ) (hw : w ∈ A) :
    HasSum (fun n : ℤ => terms A s n i x * w^n) (s i x w) :=
  p.sum ((h.hol i).fiber hi) hw

variable [CompactSpace X] [ConnectedSpace X]

theorem Section.vanish (h : Section B a A s) (p : Radial A)
    (hu : iSup U = ⊤) (ha : Closed a) (hn : n • classOf hu a ha ≠ 0) :
    ∀ i x, x ∈ U i → terms A s n i x = 0 :=
  coefficient_vanish hu ha n hn (h.terms_hol p n) (h.transition_law p n)

theorem Section.central (h : Section B a A s) (p : Radial A) (hu : iSup U = ⊤) :
    ∃ c, ∀ i x, x ∈ U i → terms A s 0 i x = c := by
  refine scalar_constant hu (h.terms_hol p 0) ?_
  intro i j x hi hj
  rw [h.transition_law p 0 i j x hi hj,zpow_zero,one_mul]

end ANNS.ChapterIII.FiberExpansion
