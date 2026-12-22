module

public import ANNS.ChapterIII.OhsawaOpenMetric

/-! # ANNS III.2.192. Transfer of the quantitative estimate to the intrinsic open atlas. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}
open Nemirovski
variable {Ω : Opens X} {ρ σ : X → ℝ} {y : X} {a : OpenPartialHomeomorph X (H n)}
local notation "∂₀" Ω:arg => frontier (Ω : Set X)
open Atlas Atlas.Pure
variable {j : OpenPartialHomeomorph X (H n)}
open Serre
local notation "𝒪ₚ" b:arg Ω:arg => Atlas.open_pure b Ω

def inside (Ω : Opens X) (φ : X → ℝ) := (Ω : Set X).domRestrict φ

theorem inside_smooth (b : A.Pure n) (h : A.RealCOn ∞ φ Ω) :
    (A.openAtlas Ω).RealCOn ∞ (inside Ω φ) univ :=
  fun x _ => (real_open b x).mpr (h x.val x.property)

theorem del_inside (b : A.Pure n) (φ : X → ℝ) (x : Ω) :
    del (inside Ω φ ∘ ((𝒪ₚ b Ω).coord x).symm) ((𝒪ₚ b Ω).coord x x) =
      del (φ ∘ (b.coord x.val).symm) (b.coord x.val x.val) := by
  rw [OnOpen.value b Ω]
  have e := (restrict_near b Ω x φ).fun_comp Complex.ofReal
  exact LinearMap.ext (fun v => Wirtinger.D_congr e v)

theorem levi_inside (b : A.Pure n) (φ : X → ℝ) (x : Ω) :
    levi (𝒪ₚ b Ω) (inside Ω φ) x = levi b φ x.val := by
  rw [levi,OnOpen.value b Ω]
  have e := (restrict_near b Ω x φ).fun_comp Complex.ofReal
  exact Matrix.ext (fun i j => Levi.levi_congr e (OneOne.e i) (OneOne.e j))

theorem barrier_inside (x : Ω) (h : BarrierAt g φ ψ c x.val) :
    BarrierAt (openMetric g Ω) (inside Ω φ) (inside Ω ψ) c x := by
  rw [BarrierAt,levi_inside,del_inside]
  exact h

theorem Equation.open_bound (d : Equation A Ω ρ) (h : LeviBoundary b Ω)
    (k : IsCompact (closure (Ω : Set X))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, BarrierAt (openMetric g Ω)
      (profile ∘ inside Ω ρ) (height ∘ inside Ω ρ) C x := by
  obtain ⟨C,p,e⟩ := d.global_bound g h k
  rw [show profile ∘ inside Ω ρ = inside Ω (profile ∘ ρ) from rfl,
    show height ∘ inside Ω ρ = inside Ω (height ∘ ρ) from rfl]
  exact ⟨C,p,fun x => barrier_inside g (Ω:=Ω) (φ:=profile ∘ ρ)
    (ψ:=height ∘ ρ) (c:=C) x (e x.val x.property)⟩

theorem Equation.profile_smooth (b : A.Pure n) (d : Equation A Ω ρ) :
    (A.openAtlas Ω).RealCOn ∞ (profile ∘ inside Ω ρ) univ :=
  inside_smooth b (φ:=profile ∘ ρ) fun _ m =>
    d.real_comp m Hartogs.profile_smooth

theorem Equation.height_smooth (b : A.Pure n) (d : Equation A Ω ρ) :
    (A.openAtlas Ω).RealCOn ∞ (height ∘ inside Ω ρ) univ :=
  inside_smooth b (φ:=height ∘ ρ) fun _ m =>
    d.real_comp m Hartogs.height_smooth

end ANNS.ChapterIII.Ohsawa.Hartogs
