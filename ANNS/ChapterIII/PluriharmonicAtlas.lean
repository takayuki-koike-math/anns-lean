module

public import ANNS.ChapterIII.AtlasFunctions
public import ANNS.ChapterIII.PluriharmonicParts

/-! # ANNS III.2.75. Pluriharmonic and antiholomorphic functions on a complex atlas of variable dimension. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

def PluriIn (a : Chart X) (f : X → ℂ) (x : X) : Prop :=
  At (f ∘ a.e.symm) (a.e x)

def PluriharmonicAt (A : Atlas X) (f : X → ℂ) (x : X) : Prop :=
  PluriIn (A.chart x) f x

def PluriharmonicOn (A : Atlas X) (f : X → ℂ) (U : Set X) : Prop :=
  ∀ x ∈ U, A.PluriharmonicAt f x

def AntiholomorphicAt (A : Atlas X) (f : X → ℂ) (x : X) : Prop :=
  A.Good (fun y ↦ conj (f y)) x

def AntiholomorphicOn (A : Atlas X) (f : X → ℂ) (U : Set X) : Prop :=
  ∀ x ∈ U, A.AntiholomorphicAt f x

theorem PluriIn.comp (hh : PluriIn b h (F x))
    (hf : Chart.RegularAt a b F x) (ha : x ∈ a.e.source) (hb : F x ∈ b.e.source) :
    PluriIn a (h ∘ F) x := by
  have hg : At (h ∘ b.e.symm) (Chart.coord a b F (a.e x)) := by
    rw [Chart.coord_at ha]
    exact hh
  apply (hg.comp hf.2).congr
  filter_upwards [(a.e.tendsto_symm ha).eventually
    (hf.1.eventually (b.e.eventually_left_inverse hb))] with z hz
  exact congrArg h hz

theorem PluriharmonicAt.comp (hh : B.PluriharmonicAt h (F x)) (hf : A.RegularAt B F x) :
    A.PluriharmonicAt (h ∘ F) x := PluriIn.comp hh hf (A.mem x) (B.mem _)

theorem pluri_iff (ha : A.Admits a) (hx : x ∈ a.e.source) :
    A.PluriharmonicAt f x ↔ PluriIn a f x :=
  ⟨fun h ↦ PluriIn.comp h (ha x hx).2 hx (A.mem _),
   fun h ↦ PluriIn.comp h (ha x hx).1 (A.mem _) hx⟩

theorem definition_2_75 (ha : A.Admits a) (hx : x ∈ a.e.source) :
    A.PluriharmonicAt f x ↔ ContDiffAt ℝ 2 (f ∘ a.e.symm) (a.e x) ∧
      Levi.hessian (f ∘ a.e.symm) (a.e x) = 0 :=
  (pluri_iff ha hx).trans at_iff

theorem pluri_ddc (ha : A.Admits a) (hx : x ∈ a.e.source) :
    A.PluriharmonicAt f x ↔ ContDiffAt ℝ 2 (f ∘ a.e.symm) (a.e x) ∧
      ∀ u v, Cartesian.ddc (f ∘ a.e.symm) (a.e x) u v = 0 :=
  (pluri_iff ha hx).trans ddc_iff

theorem anti_iff (ha : A.Admits a) (hx : x ∈ a.e.source) :
    A.AntiholomorphicAt f x ↔ AntiAt (f ∘ a.e.symm) (a.e x) :=
  good_iff ha hx

theorem PluriharmonicAt.congr (h : A.PluriharmonicAt f x) (e : f =ᶠ[𝓝 x] g) :
    A.PluriharmonicAt g x :=
  At.congr h (e.comp_tendsto ((A.chart x).e.tendsto_symm (A.mem x)))

theorem PluriharmonicAt.continuousAt (h : A.PluriharmonicAt f x) :
    ContinuousAt f x := by
  have hc : ContDiffAt ℝ 2 (f ∘ (A.chart x).e.symm) ((A.chart x).e x) := h.1
  apply (hc.continuousAt.comp ((A.chart x).e.continuousAt (A.mem x))).congr_of_eventuallyEq
  filter_upwards [(A.chart x).e.eventually_left_inverse (A.mem x)] with y hy
  exact congrArg f hy.symm

end Atlas

end ANNS.ChapterIII.ComplexGeometry
