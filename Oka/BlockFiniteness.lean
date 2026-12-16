module

public import Oka.BlockSystems

/-! Finite reduction for linear equations on bounded arrays of functions,
including existential witnesses. Compactness is only used before projection. -/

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
namespace System
variable (B D : System A Γ P)


include sm in
theorem nets (i : Ω ≤ Γ) (h : Step Λ Ω) (k : Δ ≤ Λ) :
    Disk.Nets (B.disk i (k.trans h.le)) (B.disk (h.le.trans i) k) := by
  intro ε he
  let Z := {x : Vec A B.Q Ω // small x ∧ B.ok i x}
  let R (x : Z) := read (trim (k.trans h.le) (B.project x.val))
  choose W hw ho hx using fun x : Z => mem_nhds_iff.mp (near sm h x.property.1 he)
  have hk := B.compact_image sm i read (fun _ h => h.cont)
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover W ho (by
    rintro _ ⟨x,hx',rfl⟩
    exact mem_iUnion.mpr ⟨⟨x,hx'⟩,hx _⟩)
  refine ⟨R '' (s : Set Z),s.finite_toSet.image _,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x.val,x.property,rfl⟩
  rintro _ ⟨x,⟨h₁,h₂⟩,rfl⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs ⟨x,⟨h₁,h₂⟩,rfl⟩)
  let z := trim h.le (x-y.val)
  have hz : ∀ u p, ‖read z u p‖ ≤ ε := by
    intro u p
    unfold z
    rw [read_trim,read_sub,Pi.sub_apply,Pi.sub_apply,← dist_eq_norm_sub,dist_comm]
    exact (hw y hxy u (h₁.mem u) _ (subset_closure p.property)).le
  refine ⟨R y,⟨y,hy,rfl⟩,_,⟨times sm ε⁻¹ z,
    ⟨small_of sm z he hz,B.smul sm _ (B.cut h.le (B.sub h₂ y.property.2))⟩,rfl⟩,?_⟩
  dsimp only [R,z]
  rw [B.real,trim_times,read_times,smul_inv_smul₀ he.ne',B.natural,B.proj_sub,
    trim_trim,trim_sub,read_sub,add_sub_cancel]

include sm in
theorem finite (a : Step Δ Λ) (b : Step Λ Ω) (d : Step Ω Γ)
    (extend : ∀ x, B.ok (b.le.trans d.le) x →
      ∃ y z, B.ok (le_refl Γ) y ∧ D.ok (b.le.trans d.le) z ∧
        B.project x = trim (b.le.trans d.le) (B.project y) + D.project z) :
    ∃ s : Set (Raw P Δ), s.Finite ∧ s ⊆ B.disk d.le (a.le.trans b.le) ∧
      ∀ x, B.ok (le_refl Γ) x →
        read (trim (a.le.trans (b.le.trans d.le)) (B.project x)) ∈
          Submodule.span ℝ (s ∪ D.disk (a.le.trans (b.le.trans d.le)) le_rfl) := by
  have cover (v) (hv : v ∈ B.disk (b.le.trans d.le) a.le) :
      ∃ n : ℕ, v ∈ ((n:ℝ)+1) • (B.disk d.le (a.le.trans b.le) +
        D.disk (a.le.trans (b.le.trans d.le)) le_rfl) := by
    obtain ⟨x,⟨_,hx⟩,rfl⟩ := hv
    obtain ⟨y,z,hy,hz,e⟩ := extend x hx
    obtain ⟨m,hm⟩ := bounded d y
    obtain ⟨n,hn⟩ := bounded a z
    let r : ℝ := ↑(max m n) + (1:ℝ)
    have hr : 0 < r := by unfold r; positivity
    have sy := small_of sm (trim d.le y) hr fun u p =>
      (hm u p).trans (add_le_add_left (Nat.cast_le.mpr (le_max_left _ _)) _)
    have sz := small_of sm (trim a.le z) hr fun u p =>
      (hn u p).trans (add_le_add_left (Nat.cast_le.mpr (le_max_right _ _)) _)
    refine ⟨max m n,_,⟨_,⟨_,⟨sy,B.smul sm _ (B.cut d.le hy)⟩,rfl⟩,
      _,⟨_,⟨sz,D.smul sm _ (D.cut a.le hz)⟩,rfl⟩,rfl⟩,?_⟩
    dsimp only
    rw [B.real,D.real,trim_id,trim_times,read_times,read_times,← smul_add,
      smul_inv_smul₀ hr.ne',B.natural,D.natural,e,trim_add,trim_trim,trim_trim,read_add]
  obtain ⟨s,hs,he,h⟩ := Disk.finite_mod (B.body sm _ _) (B.body sm _ _) (D.body sm _ _)
    (B.nets sm d.le b a.le) cover
  refine ⟨s,hs,he,?_⟩
  intro x hx
  have e : Step Λ Γ := ⟨fun i => (b.inside i).trans (d.le i),b.rc⟩
  obtain ⟨n,hn⟩ := bounded e x
  let r := (n:ℝ)+1
  have hr : 0 < r := by unfold r; positivity
  have ht := h ⟨_,⟨small_of sm _ hr hn,B.smul sm _ (B.cut e.le hx)⟩,rfl⟩
  have hv := (Submodule.span ℝ (s ∪ D.disk (a.le.trans (b.le.trans d.le)) le_rfl)).smul_mem r ht
  dsimp only at hv
  rwa [B.real,trim_times,read_times,smul_inv_smul₀ hr.ne',B.natural,trim_trim] at hv
end System

end Oka.Grauert.Blocks
