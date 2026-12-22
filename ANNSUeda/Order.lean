module

public import ANNSUeda.RegularCurve

/-! # ANNS IV.8.13. Order of a system of scalar defining functions. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


variable {J K : Type} {Ω Ψ : Set X}

abbrev Stalk (p : X) := ↥(HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X))
abbrev ideal (C : Set X) (p : X) : Ideal (Stalk p) :=
  centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p
abbrev scalar (p : X) (a : ℂ) : Stalk p :=
  holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({p} : Set X) a

abbrev Cover (C : Set X) (J : Type) (Ω : Set X) :=
  Main.ScalarDefiningCover (ℂ × ℂ) X J C Ω

def germ (A : Cover C J Ω) (j : J) (x : X) (h : x ∈ A.domain j) : Stalk x :=
  Main.scalarPointGerm (A.domain j) (A.isOpen j) (A.coord j) (A.holomorphic j) x h

theorem germ_mem (A : Cover C J Ω) (j : J) (x : X) (h : x ∈ C ∩ A.domain j) :
    germ A j x h.2 ∈ ideal C x := by
  rw [show ideal C x = Ideal.span {germ A j x h.2} from (A.generates j x h).symm]
  exact Ideal.subset_span (mem_singleton _)

/-- Defining functions with a unitary flat comparison on an ambient cover.
Disconnected overlaps are allowed. The order condition is imposed separately. -/
structure System (C : Set X) (J : Type) (Ω : Set X) extends toCover : Cover C J Ω where
  transition : J → J → X → ℂ
  locally_constant : ∀ j k,
    IsLocallyConstant (fun x : ↥(domain j ∩ domain k) => transition j k x)
  unit_norm : ∀ j k x, x ∈ domain j ∩ domain k → ‖transition j k x‖ = 1
  cocycle : ∀ j k l x, x ∈ domain j ∩ domain k ∩ domain l →
    transition j k x * transition k l x = transition j l x

namespace System

variable (A : System C J Ω)

/-- ANNS (311). The discrepancy vanishes in the actual point ring modulo
the (m+1)-st power of the ideal of the center. -/
def Order (m : ℕ) : Prop :=
  ∀ j k x (h : x ∈ C ∩ (A.domain j ∩ A.domain k)),
    scalar x (A.transition j k x) * germ A.toCover k x h.2.2 - germ A.toCover j x h.2.1 ∈
      ideal C x ^ (m+1)

theorem Order.mono {A : System C J Ω} {m n : ℕ} (h : A.Order m) (hn : n ≤ m) : A.Order n :=
  fun i j x hx => Ideal.pow_le_pow_right (Nat.succ_le_succ hn) (h i j x hx)

def flat : Flat.Cocycle A.domain :=
  Flat.Cocycle.ofComplex A.domain A.transition
    (fun i j x hi hj => A.unit_norm i j x ⟨hi,hj⟩) A.locally_constant
    (fun i j k x hi hj hk => A.cocycle i j k x ⟨⟨hi,hj⟩,hk⟩)

theorem diagonal (j : J) (x : X) (hx : x ∈ A.domain j) : A.transition j j x = 1 := by
  have e := A.cocycle j j j x ⟨⟨hx,hx⟩,hx⟩
  have h : A.transition j j x ≠ 0 := by
    intro hh
    simpa [hh] using A.unit_norm j j x ⟨hx,hx⟩
  exact mul_left_cancel₀ h (e.trans (mul_one _).symm)

/-- Comparison on a refinement, including the prescribed first jet. -/
structure Matches (B : System C K Ψ) (ι : K → J) : Prop where
  sub : ∀ i, B.domain i ⊆ A.domain (ι i)
  first : ∀ i x (h : x ∈ C ∩ B.domain i),
    germ B.toCover i x h.2 - germ A.toCover (ι i) x (sub i h.2) ∈ ideal C x ^ 2
  transition : ∀ i j x, x ∈ B.domain i ∩ B.domain j →
    B.transition i j x = A.transition (ι i) (ι j) x

def Attains (m : ℕ) : Prop := ∃ (K : Type) (Ψ : Set X) (B : System C K Ψ) (ι : K → J),
  A.Matches B ι ∧ B.Order m

def Infinite : Prop := ∀ m : ℕ, A.Attains (m+1)

end System

/-- The defining-system formulation in IV.8.3 and IV.8.4. -/
def HasOrder (C : Set X) (m : ℕ) : Prop :=
  ∃ (J : Type) (Ω : Set X) (A : System C J Ω), A.Order m

def FiniteType (C : Set X) (m : ℕ) : Prop := 0 < m ∧ HasOrder C m ∧ ¬ HasOrder C (m+1)

def InfiniteType (C : Set X) : Prop := ∀ m : ℕ, HasOrder C (m+1)

end
end ANNS.ChapterIV.SmoothCurve
