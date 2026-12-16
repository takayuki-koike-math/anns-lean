module

public import Oka.CompactClasses

/-! Grauert finiteness for the structure sheaf of a compact space with smooth
charts, over a point. No series hypothesis is used. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Compact
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X]
variable {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
open Stein Cech Montel
variable {A : Functions X} {q : ℕ}
variable {T : Type} [TopologicalSpace T]
variable (sm : Smooth A)
open scoped Pointwise

variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (g : Map A B f) (J : InjectiveResolution (O A))
open Resolution
variable [CompactSpace X] [Subsingleton Y]


include sm in
theorem finite_classes (b : B.Calculus) (p : Y) (C : Nested A) (q : ℕ) :
    ∃ s : Set (Sec (H g.ringMap J q) ⊤), s.Finite ∧ ∀ w, w ∈ Submodule.span B.Global s := by
  obtain ⟨s,hs,he,h⟩ := finite_cycles sm C.a C.b C.d C.mid C.small C.large q
  have rep (u : s) : ∃ (x : Hol A C.Δ ⊤ C.l (q+1)) (z : Sec (push g.ringMap (syz J q)) ⊤),
      val A x = u.val ∧ Attached g J x z := by
    obtain ⟨y,⟨_,hy⟩,ey⟩ := he u.property
    obtain ⟨z,hz⟩ := Link.forward (J := J) (x := Cech.res (C.a.le.trans C.b.le) le_rfl y)
      C.cover (Nat.zero_add q) (by rw [δ_res,hy,res_zero])
    exact ⟨_,z,ey,hz⟩
  choose x z hx hz using rep
  let d (u : s) := action (π g.ringMap J q) ⊤ (z u)
  let P := Submodule.span B.Global (Set.range d)
  have hP : ∀ v ∈ s, Present g J P v := by
    intro v hv
    let u : s := ⟨v,hv⟩
    exact ⟨x u,z u,hx u,hz u,Submodule.subset_span ⟨u,rfl⟩⟩
  let _ := hs.fintype
  refine ⟨_,Set.finite_range d,?_⟩
  intro w
  obtain ⟨V,i,hv,t,ht⟩ := lift_class g.ringMap J q w p trivial
  obtain rfl := (point_top hv).symm
  rw [rst_id] at ht
  obtain ⟨y,hy,hy'⟩ := Link.backward (J := J) C.large (Nat.zero_add q) t
  have k := hy'.restrict (C.a.le.trans (C.b.le.trans C.d.le)) le_rfl
  rw [rst_id] at k
  rw [← ht]
  exact (Present.span b C.cover hP (h y hy)).mem C.cover k

/- Compact fibres of arbitrary dimension, with the base a point. -/
include sm in
theorem structure_coherent [T2Space X] [SecondCountableTopology X] [Nonempty Y]
    (a : Atlas A) (b : B.Calculus) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj (SheafOfModules.unit A.R)) := by
  let J := injectiveResolution (O A)
  obtain ⟨C⟩ := nested a
  let p : Y := Classical.arbitrary Y
  apply coherent_via_iso (Cech.iso g.ringMap J q)
  exact point_coherent (point_field b p) (finite_classes sm g J b p C q)

end Oka.Grauert.Compact
