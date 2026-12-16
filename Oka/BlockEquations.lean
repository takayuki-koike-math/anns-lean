module

public import Oka.BlockFiniteness

/-! Replace a homogeneous equation with values in a coherent module by
scalar equations with a finite number of relation witnesses. -/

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
variable {Ξ : I → Opens X}

abbrev region (Ω : I → Opens X) (t : Pick l n) := area Ω ⊤ t
def both (P Q : Layout l) : Layout l :=
  ⟨P.ι ⊕ Q.ι,inferInstance,Sum.elim P.at' Q.at',by
    rintro (u|u)
    · exact P.pos u
    · exact Q.pos u⟩

def left (x : Vec A (both P Q) Ω) : Vec A P Ω := fun u => x (.inl u)
def right (x : Vec A (both P Q) Ω) : Vec A Q Ω := fun u => x (.inr u)
def pair (a : Vec A P Ω) (b : Vec A Q Ω) : Vec A (both P Q) Ω
  | .inl u => a u
  | .inr u => b u

structure Form (Ξ : I → Opens X) (M : SheafOfModules.{0} A.R)
    (P Q : Layout l) (n : ℕ) where
  K : Pick l n → Type
  f : ∀ t, Fintype (K t)
  loc : ∀ t, K t → (both P Q).ι
  le : ∀ (Ω : I → Opens X) t j, region Ω t ≤ dom (both P Q) Ω (loc t j)
  col : ∀ t, K t → Sec M (region Ξ t)

namespace Form
variable (F : Form Ξ M P Q n)
instance idx (t : Pick l n) : Fintype (F.K t) := F.f t

def row (x : Vec A (both P Q) Ω) (t : Pick l n) (j : F.K t) :=
  ρ A.R (F.le Ω t j) (x (F.loc t j))

def compute (i : Ω ≤ Ξ) (x : Vec A (both P Q) Ω) : Co M Ω ⊤ l n :=
  fun t => lin (F.col t) (mono i le_rfl t) (F.row x t)

abbrev SteinFamily (A : Functions X) (Ω : I → Opens X) := ∀ i, SteinOpen A (Ω i)

structure Matrix (Γ : I → Opens X) where
  J : Pick l n → Type
  f : ∀ t, Fintype (J t)
  r : ∀ t, J t → Row A.R (F.K t) (region Γ t)

namespace Matrix
variable {F : Form Ξ M P Q (n+1)} (H : F.Matrix Γ)
instance cols (t : Pick l (n+1)) : Fintype (H.J t) := H.f t
def slots : Layout l :=
  let _ := Fintype.ofFinite (Pick l (n+1))
  ⟨Σ t, H.J t,inferInstance,fun u => ⟨n+1,u.1⟩,fun _ => Nat.succ_pos _⟩
abbrev all := both (both P Q) H.slots
def aux (x : Vec A H.all Ω) (t : Pick l (n+1)) : Row A.R (H.J t) (region Ω t) :=
  fun j => x (.inr ⟨t,j⟩)

def ok (i : Ω ≤ Γ) (x : Vec A H.all Ω) : Prop :=
  ∀ t, mix (H.r t) (mono i le_rfl t) (H.aux x t) = F.row (left x) t



theorem closed (i : Ω ≤ Γ) {T : Type} [TopologicalSpace T] (x : T → Vec A H.all Ω)
    (hx : Family x) : IsClosed {t | H.ok i (x t)} := by
  have eq (a : T) : H.ok i (x a) ↔ ∀ (t : Pick l (n+1)) (j : F.K t) (p : region Ω t),
      (∑ u : H.J t, read (x a) (.inr ⟨t,u⟩) p *
        A.ev p (ρ A.R (mono i le_rfl t) (H.r t u j))) =
      read (x a) (.inl (F.loc t j)) ⟨p.val,F.le Ω t j p.property⟩ := by
    have e (t : Pick l (n+1)) (j : F.K t) (p : region Ω t) :
        A.ev p (mix (H.r t) (mono i le_rfl t) (H.aux (x a) t) j) =
        (∑ u : H.J t, read (x a) (.inr ⟨t,u⟩) p *
          A.ev p (ρ A.R (mono i le_rfl t) (H.r t u j))) := by
      rw [mix,map_sum]
      exact Finset.sum_congr rfl (fun _ _ => map_mul _ _ _)
    constructor
    · intro h t j p
      rw [← e,h]
      exact A.res _ _ _
    · intro h t
      funext j
      apply A.ext
      intro p
      rw [e,h]
      exact (A.res _ _ _).symm
  simp only [eq,Set.ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun j => isClosed_iInter fun p =>
    isClosed_eq (continuous_finsetSum _ (fun u _ => (hx _ _).mul continuous_const)) (hx _ _)

def system : System A Γ P where
  Q := H.all
  project x := left (left x)
  linear _ _ := rfl
  real := by intros; rfl
  natural _ _ := rfl
  cont _ h u p := h (.inl (.inl u)) p
  ok := H.ok
  closed := H.closed
  zero := by
    intro Ω i t
    funext j
    simp [mix,aux,row,left]
  sub := by
    intro Ω i x y hx hy t
    funext j
    have h := congrArg₂ (· - ·) (congrFun (hx t) j) (congrFun (hy t) j)
    simpa only [mix,aux,row,left,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib] using h
  smul := by
    intro sm Ω i r x hx t
    funext j
    have h := congrArg (scalar sm (region Ω t) r * ·) (congrFun (hx t) j)
    change (∑ u, (scalar sm (region Ω t) r * H.aux x t u) *
      ρ A.R (mono i le_rfl t) (H.r t u j)) =
      ρ A.R (F.le Ω t j) (scalar sm (dom (both P Q) Ω (F.loc t j)) r * left x (F.loc t j))
    simpa only [mix,row,map_mul,Compact.res_scalar,Finset.mul_sum,mul_assoc] using h
  cut := by
    intro Ω Λ i k x hx t
    funext j
    have h := congrArg (ρ A.R (mono k le_rfl t)) (congrFun (hx t) j)
    change (∑ u, ρ A.R (mono k le_rfl t) (H.aux x t u) *
      ρ A.R (mono (k.trans i) le_rfl t) (H.r t u j)) =
      ρ A.R (F.le Λ t j) (trim k (left x) (F.loc t j))
    simpa only [mix,row,trim,map_sum,map_mul,Transfer.rr] using h

end Matrix
end Form

end Oka.Grauert.Blocks
