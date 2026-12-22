module

public import ANNS.ChapterIII.RungeDivideValue
public import ANNS.ChapterIII.RungeDivisorPower

/-! # ANNS III.2.179. The affine coordinate functions have poles of bounded order -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.CurveRunge


open ComplexGeometry ComplexTangent TopologicalSpace Atlas
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart Y}
    {U : Opens X} {K : Set X} {f : X → ℂ} {ε : ℝ}

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry Cartier Cartier.Twist LocalEquation Fractions
variable {R : LocRingSpC} {J D : Cartier.Divisor R} {W : Opens R.space}

open KodairaEmbedding Ohsawa DivisorMetric
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
variable (P : Cartier.Divisor A.object) (hP : Effective P)

theorem read_represented (m : ℕ)
    (hs : ∀ x,x ∈ U ↔ ev _ x (sectionD (P^m) (power_effective hP m)) ≠ 0)
    (v : Global (bundle A (P^m))) :
    Represented P U m (readSection (sectionD (P^m) (power_effective hP m)) hs v) := by
  let J := P^m
  let hJ := power_effective hP m
  have ho : Defines J (1 : (M A.object U)ˣ) :=
    defines_one J (fun x hx => (off_iff J hJ x).mp ((hs x).mp hx))
  let E : Equation J := ⟨U,1,ho⟩
  obtain ⟨t,rfl⟩ := ((bundle A J).data.fromSheaf ⊤).surjective v
  let s := Twist.divide J ⊤ t
  refine ⟨s,coord ho (cutO J le_top s),coord_one J ho s,?_⟩
  intro x
  exact (local_read J E t x).symm.trans (read_eq hs ((bundle A J).data.localFrame E)
    ((bundle A J).data.fromSheaf ⊤ t) x (frame_one J hJ ho x))

variable [T2Space X] [CompactSpace X] [SecondCountableTopology X] [Nonempty X]

theorem approximate_multiple {m : ℕ} (hm : 0 < m)
    (hi : Interpolates (bundle A (P^m)))
    (ho : U = outside A (toWeil A.manifold P))
    (hf : ∀ x ∈ U,A.Good f x) {K : Set U} (hk : IsCompact K) (he : 0 < ε) :
    ∃ g ∈ algebra hP U,∀ x ∈ K,‖f x.val - g x‖ < ε := by
  have hs : ∀ x,x ∈ U ↔ ev _ x (sectionD (P^m) (power_effective hP m)) ≠ 0 :=
    fun x => (show x ∈ U ↔ x ∈ outside A (toWeil A.manifold P) by rw [ho]).trans
      (power_locus P hP hm x)
  apply approximation (sectionD (P^m) (power_effective hP m)) hs hi _ _ hf hk he
  exact fun v => ⟨m,read_represented P hP m hs v⟩

end ANNS.ChapterIII.CurveRunge
