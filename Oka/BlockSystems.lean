module

public import Oka.ScalarBlocks

/-! Compact disks cut out by homogeneous equations with auxiliary variables.
The projection discards witnesses only after taking the compact disk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Blocks
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cech Montel
open Compact (Inside scalar ev_scalar)
open scoped Pointwise
variable {X I : Type} [TopologicalSpace X] {A : Functions X} {l : List I}
variable {M : SheafOfModules.{0} A.R}
variable {Ω Λ Γ Δ : I → Opens X} {n q : ℕ}
variable (sm : Smooth A)
variable {P Q : Layout l}


def Family {T : Type} [TopologicalSpace T] (x : T → Vec A P Ω) :=
  ∀ u p, Continuous fun t => read (x t) u p

theorem Family.trimmed {T : Type} [TopologicalSpace T] {x : T → Vec A P Ω}
    (h : Family x) (k : Λ ≤ Ω) : Family (fun t => trim k (x t)) := by
  intro u p
  simp only [read_trim]
  exact h _ _

theorem Family.cont {T : Type} [TopologicalSpace T] {x : T → Vec A P Ω}
    (h : Family x) : Continuous (fun t => read (x t)) :=
  continuous_pi fun u => continuous_pi (h u)

structure System (A : Functions X) (Γ : I → Opens X) (P : Layout l) where
  Q : Layout l
  project : ∀ {Ω : I → Opens X}, Vec A Q Ω → Vec A P Ω
  linear : ∀ {Ω : I → Opens X} (x y : Vec A Q Ω), project (x+y) = project x + project y
  real : ∀ (sm : Smooth A) {Ω : I → Opens X} (r : ℝ) (x : Vec A Q Ω),
    project (times sm r x) = times sm r (project x)
  natural : ∀ {Ω Λ : I → Opens X} (k : Λ ≤ Ω) (x : Vec A Q Ω),
    project (trim k x) = trim k (project x)
  cont : ∀ {Ω : I → Opens X} {T : Type} [TopologicalSpace T] (x : T → Vec A Q Ω),
    Family x → Family (fun t => project (x t))
  ok : ∀ {Ω : I → Opens X}, Ω ≤ Γ → Vec A Q Ω → Prop
  zero : ∀ {Ω : I → Opens X} (i : Ω ≤ Γ), ok i 0
  sub : ∀ {Ω : I → Opens X} {i : Ω ≤ Γ} {x y}, ok i x → ok i y → ok i (x-y)
  smul : ∀ (sm : Smooth A) {Ω : I → Opens X} {i : Ω ≤ Γ} (r : ℝ) {x},
    ok i x → ok i (times sm r x)
  cut : ∀ {Ω Λ : I → Opens X} {i : Ω ≤ Γ} (k : Λ ≤ Ω) {x}, ok i x → ok (k.trans i) (trim k x)
  closed : ∀ {Ω : I → Opens X} (i : Ω ≤ Γ) {T : Type} [TopologicalSpace T]
    (x : T → Vec A Q Ω), Family x → IsClosed {t | ok i (x t)}

namespace System
variable (B : System A Γ P) {i : Ω ≤ Γ}

theorem plus {x y} (hx : B.ok i x) (hy : B.ok i y) : B.ok i (x+y) := by
  simpa only [zero_sub,sub_neg_eq_add] using B.sub hx (B.sub (B.zero i) hy)

@[simp] theorem proj_zero : B.project (0 : Vec A B.Q Ω) = 0 := by
  simpa using B.linear (0 : Vec A B.Q Ω) 0

theorem proj_sub (x y : Vec A B.Q Ω) : B.project (x-y) = B.project x - B.project y :=
  eq_sub_iff_add_eq.mpr (by rw [← B.linear,sub_add_cancel])

def disk (i : Ω ≤ Γ) (k : Δ ≤ Ω) : Set (Raw P Δ) :=
  (fun x => read (trim k (B.project x))) '' {x | small x ∧ B.ok i x}

include sm in
theorem compact_image {Z : Type} [TopologicalSpace Z] (i : Ω ≤ Γ) (g : Vec A B.Q Ω → Z)
    (ct : ∀ {T : Type} [TopologicalSpace T] (x : T → Vec A B.Q Ω),
      Family x → Continuous (fun t => g (x t))) :
    IsCompact (g '' {x | small x ∧ B.ok i x}) := by
  let C := box A B.Q Ω
  have hc : IsCompact C := isCompact_pi_infinite fun u => Montel.compact (sm _).some
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hc
  choose x hx using fun v : C => of_mem v.property
  have h : Family x := by
    intro u p
    simp only [hx]
    exact (continuous_apply p).comp ((continuous_apply u).comp continuous_subtypeVal)
  have eq : g '' {x | small x ∧ B.ok i x} = (fun t => g (x t)) '' {t | B.ok i (x t)} := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,he⟩,rfl⟩
      let t : C := ⟨read z,hz.mem⟩
      have e : x t = z := read_inj (hx t)
      exact ⟨t,show B.ok i (x t) by rwa [e],congrArg g e⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨x t,⟨fun u p => by rw [hx]; exact (t.property u).2 p,ht⟩,rfl⟩
  rw [eq]
  exact (B.closed i _ h).isCompact.image (ct _ h)

include sm in
theorem body (i : Ω ≤ Γ) (k : Δ ≤ Ω) : Disk.Body (B.disk i k) := by
  constructor
  · exact B.compact_image sm i _ fun x h => ((B.cont x h).trimmed k).cont
  · rintro _ ⟨x,⟨hx,ex⟩,rfl⟩ _ ⟨y,⟨hy,ey⟩,rfl⟩ a b ha hb he
    exact ⟨_,⟨hx.combo sm hy ha hb he,B.plus (B.smul sm a ex) (B.smul sm b ey)⟩,
      by simp [B.linear,B.real]⟩
  · rintro _ ⟨x,⟨hx,ex⟩,rfl⟩
    exact ⟨_,⟨hx.neg sm,B.smul sm _ ex⟩,by simp [B.real]⟩
  · exact ⟨0,⟨small_zero,B.zero _⟩,by simp⟩

end System

end Oka.Grauert.Blocks
