module

public import Oka.CechEquations
public import Oka.SupportLeray

/-! Finite systems for the two conditions on a representative, closedness
and representing the zero class. No separatedness of cohomology is assumed. -/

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
variable {Ξ Ψ : I → Opens X}
open Form


theorem boundary_iff (J : InjectiveResolution M) (x : Co M Ω ⊤ l (q+1)) :
    Coboundary J 0 x ↔ ∃ y, x = incoming (q := q) y := by
  cases q with
  | zero =>
    constructor
    · rintro ⟨y,hy,hb⟩
      rw [show y = 0 from at_zero _ _ hb,δ_zero] at hy
      exact ⟨0,hy.symm⟩
    · rintro ⟨y,rfl⟩
      exact zero_coboundary _ _ _
  | succ q =>
    constructor
    · rintro ⟨y,hy,_⟩
      exact ⟨y,hy.symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y,rfl,by trivial⟩

structure Model (J : InjectiveResolution M) (L : Basis Ξ M l (q+1)) (e : Γ ≤ Ξ) where
  B : System A Γ L.slots
  D : System A Γ L.slots
  cycles : ∀ {Ω : I → Opens X} (i : Ω ≤ Γ), SteinFamily A Ω →
    ∀ a, B.admits i a ↔ δ (L.out (i.trans e) a) = 0
  boundaries : ∀ {Ω : I → Opens X} (i : Ω ≤ Γ), SteinFamily A Ω →
    ∀ a, D.admits i a ↔ Coboundary J 0 (L.out (i.trans e) a)

theorem model [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (hm : Coherent A.R M) (s : SteinFamily A Ξ) (e : Step Γ Ξ)
    (J : InjectiveResolution M) (L : Basis Ξ M l (q+1)) (T : Basis Ξ M l q) :
    Nonempty (Model J L e.le) := by
  obtain ⟨B,hB⟩ := L.cycleForm.scalar hm s e
  obtain ⟨D,hD⟩ := (T.boundaryForm L).scalar hm s e
  refine ⟨⟨B,D,?_,?_⟩⟩
  · intro Ω i h a
    rw [hB i h]
    simp only [Basis.cycle_eval,exists_const]
  · intro Ω i h a
    rw [hD i h,boundary_iff]
    simp only [Basis.boundary_eval,sub_eq_zero]
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨_,hb⟩
    · rintro ⟨y,hy⟩
      by_cases hq : q = 0
      · exact ⟨0,by simpa [incoming,hq] using hy⟩
      obtain ⟨b,rfl⟩ := T.lift (i.trans e.le) h (Nat.pos_of_ne_zero hq) y
      exact ⟨b,hy⟩

variable {J : InjectiveResolution M} {L : Basis Ξ M l (q+1)} {e : Γ ≤ Ξ}

theorem Model.extend (H : Model J L e) (i : Λ ≤ Γ) (s : SteinFamily A Λ) (t : SteinFamily A Γ)
    (c : Supports M (l.toFinset.sup Λ)) (h₁ : Leray M Λ ⊤ l) (h₂ : Leray M Γ ⊤ l)
    (x : Vec A H.B.Q Λ) (hx : H.B.ok i x) :
    ∃ y z, H.B.ok (le_refl Γ) y ∧ H.D.ok i z ∧
        H.B.project x = trim i (H.B.project y) + H.D.project z := by
  have dx := (H.cycles i s _).mp ⟨x,hx,rfl⟩
  obtain ⟨w,hw⟩ := Link.forward_support (J := J) c (Nat.zero_add q) dx
  obtain ⟨u,hu,he⟩ := Link.backward (J := J) h₂ (Nat.zero_add q) w
  change Co M Γ ⊤ l (q+1) at u
  obtain ⟨a,ha⟩ := L.lift e t (Nat.succ_pos _) u
  obtain ⟨y,hy,ey⟩ := (H.cycles le_rfl t a).mpr (by simpa only [ha] using hu)
  have k := he.restrict i le_rfl
  rw [rst_id] at k
  have hz := (hw.sub k).coboundary h₁ (by rw [sub_self]; exact zero_boundary _ _)
  let b := H.B.project x - trim i a
  have eq : L.out (i.trans e) b =
      L.out (i.trans e) (H.B.project x) - Cech.res i le_rfl u := by
    apply eq_sub_iff_add_eq.mpr
    unfold b
    rw [← ha,← L.out_trim,← L.out_add,sub_add_cancel]
  obtain ⟨z,hh,ez⟩ := (H.boundaries i s b).mpr (by rw [eq]; exact hz)
  exact ⟨y,z,hy,hh,by rw [ey,ez]; exact (add_sub_cancel _ _).symm⟩

end Oka.Grauert.Blocks
