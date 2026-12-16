module

public import Oka.BlockEquations

/-! Solving the equations on every finite intersection by Cartan A and B. -/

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


theorem stein [T2Space X] (s : SteinFamily A Ω) (t : Pick l (n+1)) :
    SteinOpen A (region Ω t) := by
  unfold region
  rw [area_eq,top_inf_eq]
  exact finite_stein _ s _ (indices_nonempty t)

def System.admits (B : System A Γ P) (i : Ω ≤ Γ) (a : Vec A P Ω) :=
  ∃ x, B.ok i x ∧ B.project x = a

theorem Form.scalar [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (F : Form Ξ M P Q (n+1)) (hm : Coherent A.R M)
    (s : SteinFamily A Ξ) (e : Step Γ Ξ) :
    ∃ B : System A Γ P, ∀ {Ω : I → Opens X} (i : Ω ≤ Γ), SteinFamily A Ω →
      ∀ a, B.admits i a ↔ ∃ b, F.compute (i.trans e.le) (pair a b) = 0 := by
  choose J fJ r hr using fun t => Presentation.relations_near (stein s t) hm
    (e.area_subset t) (e.rc_area t) (F.col t)
  let H : F.Matrix Γ := ⟨J,fJ,r⟩
  refine ⟨H.system,?_⟩
  intro Ω i h a
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨right (left x),?_⟩
    have he : pair (H.system.project x) (right (left x)) = left x := by
      funext u
      cases u <;> rfl
    rw [he]
    funext t
    exact (hr t (mono i le_rfl t) (stein h t) _).mpr ⟨H.aux x t,hx t⟩
  · rintro ⟨b,hb⟩
    choose y hy using fun t => (hr t (mono i le_rfl t) (stein h t)
      (F.row (pair a b) t)).mp (congrFun hb t)
    let w : Vec A H.slots Ω := fun u => y u.1 u.2
    exact ⟨pair (pair a b) w,fun t => hy t,rfl⟩

structure Basis (Ξ : I → Opens X) (M : SheafOfModules.{0} A.R) (l : List I) (n : ℕ) where
  J : Pick l n → Type
  finite : ∀ t, Fintype (J t)
  pos : ∀ t, J t → 0 < n
  g : ∀ t, J t → Sec M (region Ξ t)
  onto : ∀ {Ω : I → Opens X} (k : Ω ≤ Ξ), SteinFamily A Ω → 0 < n →
    ∀ t (x : Sec M (region Ω t)), ∃ a, @lin _ _ _ _ _ _ _ (finite t) (g t) (mono k le_rfl t) a = x

namespace Basis
variable (B : Basis Ξ M l n)
instance idx (t : Pick l n) : Fintype (B.J t) := B.finite t

def slots : Layout l :=
  let _ := Fintype.ofFinite (Pick l n)
  ⟨Σ t, B.J t,inferInstance,fun u => ⟨n,u.1⟩,fun u => B.pos u.1 u.2⟩

def out (i : Ω ≤ Ξ) (a : Vec A B.slots Ω) : Co M Ω ⊤ l n :=
  fun t => lin (B.g t) (mono i le_rfl t) (fun j => a ⟨t,j⟩)

theorem lift (i : Ω ≤ Ξ) (s : SteinFamily A Ω) (h : 0 < n) (x : Co M Ω ⊤ l n) :
    ∃ a, B.out i a = x := by
  choose a ha using fun t => B.onto i s h t (x t)
  exact ⟨fun u => a u.1 u.2,funext ha⟩

theorem out_add (i : Ω ≤ Ξ) (a b : Vec A B.slots Ω) :
    B.out i (a+b) = B.out i a + B.out i b :=
  funext fun t => lin_add (B.g t) (mono i le_rfl t) (fun j => a ⟨t,j⟩) (fun j => b ⟨t,j⟩)

theorem out_zero (i : Ω ≤ Ξ) : B.out i 0 = 0 := by
  simpa using B.out_add i 0 0

theorem out_trim (i : Ω ≤ Ξ) (k : Λ ≤ Ω) (a : Vec A B.slots Ω) :
    B.out (k.trans i) (trim k a) = Cech.res k le_rfl (B.out i a) :=
  funext fun t => (lin_cut (B.g t) (mono i le_rfl t) (fun j => a ⟨t,j⟩)
    (mono k le_rfl t)).symm

theorem out_times (i : Ω ≤ Ξ) (r : ℝ) (a : Vec A B.slots Ω) :
    B.out i (times sm r a) = Cech.mul (Compact.scalar sm ⊤ r) (B.out i a) := by
  funext t
  rw [Cech.mul,Compact.res_scalar]
  exact lin_smul (B.g t) (mono i le_rfl t) (fun j => a ⟨t,j⟩) (Compact.scalar sm (area Ω ⊤ t) r)

theorem exists_basis [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (hm : Coherent A.R M) (s : SteinFamily A Ψ) (e : Step Ξ Ψ) (l : List I) (n : ℕ) :
    Nonempty (Basis Ξ M l n) := by
  cases n with
  | zero => exact ⟨⟨fun _ => Empty,fun _ => inferInstance,fun _ => Empty.elim,fun _ => Empty.elim,
      fun _ _ h => (lt_irrefl _ h).elim⟩⟩
  | succ n =>
    choose J fJ g hg using fun t : Pick l (n+1) =>
      Presentation.near (stein s t) hm (e.area_subset t) (e.rc_area t)
    exact ⟨⟨J,fJ,fun _ _ => Nat.succ_pos _,g,fun k h _ t => hg t (mono k le_rfl t) (stein h t)⟩⟩

end Basis

end Oka.Grauert.Blocks
