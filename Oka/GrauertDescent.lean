module

public import Oka.GrauertSchwartz

/-! Descending construction of the two finite matrices in any degree. Index 0
is reserved for the term preceding degree zero. No lower truncation is imposed
on the finite resolution which is being constructed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}


structure Tower (R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) where
  X : ℕ → SheafOfModules.{0} R
  d : ∀ n, X n ⟶ X (n+1)
  start : d 0 = 0
  sq : ∀ n, d n ≫ d (n+1) = 0

def Tower.before (C : Tower R) : ∀ n, C.X (n-1) ⟶ C.X n
  | 0 => 𝟙 _
  | n+1 => C.d n

theorem Tower.sq' (C : Tower R) (n : ℕ) : C.before n ≫ C.d n = 0 := by
  cases n with
  | zero => rw [C.start,comp_zero]
  | succ n => exact C.sq n

structure Restriction (C D : Tower R) where
  r : ∀ n, C.X n ⟶ D.X n
  comm : ∀ n, r n ≫ D.d n = C.d n ≫ r (n+1)

variable {C D : Tower R} {r : Restriction C D} {U₀ : Opens Y} {basis : Tests U₀}
variable {q n m : ℕ} {P : Columns (C.X (n+1)) U J}

/-- Covers compute the same cohomology on all test open sets. -/
def Comparison (r : Restriction C D) (basis : Tests U₀) : Prop :=
  ∀ (n : ℕ) {W : Opens Y}, W ≤ U₀ → basis.good W →
    Hit (D.before n) (C.d n) (D.d n) (r.r n) W ∧
    Detect (C.before n) (C.d n) (D.before n) (r.r n) W

def initial (M : SheafOfModules.{0} R) (U : Opens Y) : Columns M U Empty where
  I := Empty
  finite := inferInstance
  s := Empty.elim
  m := Empty.elim

/-- Only matrices produced by *surjective* steps are used for the analytic
estimate. Thus the augmented complexes are exact in higher degrees. -/
inductive Tail (r : Restriction C D) (basis : Tests U₀) (m : ℕ) :
    ∀ (n : ℕ) {U : Opens Y} {J : Type}, Columns (C.X (n+1)) U J → Prop
  | start : Tail r basis m m (initial _ U₀)
  | step {n : ℕ} {U V : Opens Y} {J : Type} {P : Columns (C.X (n+2)) U J}
      (prev : Tail r basis m (n+1) P) (i : V ≤ U) (Q : Columns (C.X (n+1)) V P.I)
      (big : Frames basis.good (C.d n) (C.d (n+1)) P i Q)
      (small : Frames basis.good (D.d n) (D.d (n+1))
        (P.image (r.r (n+2))) i (Q.image (r.r (n+1)))) : Tail r basis m n Q

theorem Tail.le (h : Tail r basis m n P) : U ≤ U₀ := by
  induction h with
  | start => exact le_rfl
  | step _ i _ _ _ ih => exact i.trans ih

theorem Tail.compatible (h : Tail r basis m n P) : Compatible (C.d (n+1)) P := by
  cases h with
  | start =>
    intro V i a ha
    simp [lin,initial]
  | step _ i Q H _ =>
    intro V k a ha
    exact cycle_lin H.1 k a ha

/-- Local analytic input at a point. For a bounded pair one starts at
the upper cutoff or at any higher index. -/
def Estimates (r : Restriction C D) (basis : Tests U₀) (p : Y) (m : ℕ) : Prop :=
  ∀ {n : ℕ} {U : Opens Y} {J : Type} {P : Columns (C.X (n+1)) U J},
    Tail r basis m n P → p ∈ U →
    ∃ (V : Opens Y) (i : V ≤ U), p ∈ V ∧ basis.good V ∧
      Approx basis.good (r.comm n) (D.sq' n) P i

theorem Estimates.frame (a : Estimates r basis p m) (c : Comparison r basis)
    (h : Tail r basis m n P) (hp : p ∈ U) :
    ∃ (V : Opens Y) (i : V ≤ U) (Q : Columns (C.X n) V P.I), p ∈ V ∧
      Frames basis.good (C.before n) (C.d n) P i Q ∧
      Frames basis.good (D.before n) (D.d n) (P.image (r.r (n+1))) i (Q.image (r.r n)) := by
  obtain ⟨V,i,hv,good,ha⟩ := a h hp
  have h₁ := schwartz (r.comm n) (C.sq' n) (D.sq' n) h.compatible good
    (fun k hk => ⟨(c n (k.trans (i.trans h.le)) hk).1,(c n (k.trans (i.trans h.le)) hk).2,
      (c (n+1) (k.trans (i.trans h.le)) hk).2⟩) ha
  obtain ⟨Q,hQ⟩ := h₁
  exact ⟨V,i,Q,hv,hQ⟩

theorem descend (a : Estimates r basis p m) (c : Comparison r basis)
    (hp : p ∈ U₀) (hn : n ≤ m) :
    ∃ (U : Opens Y) (J : Type) (P : Columns (C.X (n+1)) U J),
      p ∈ U ∧ Tail r basis m n P := by
  induction hn using Nat.decreasingInduction with
  | self => exact ⟨U₀,Empty,_,hp,.start⟩
  | of_succ n _ ih =>
    obtain ⟨U,J,P,hp,h⟩ := ih
    obtain ⟨V,i,Q,hv,F,G⟩ := a.frame c h hp
    exact ⟨V,P.I,Q,hv,.step h i Q F G⟩

theorem window (a : Estimates r basis p m) (c : Comparison r basis)
    (hp : p ∈ U₀) (hq : q+1 ≤ m) (H : Model (C.d q) (C.d (q+1)) M U₀) :
    ∃ W : Opens Y, p ∈ W ∧ Nonempty (Window M W) := by
  obtain ⟨U,J,P,hu,h⟩ := descend a c hp hq
  obtain ⟨V,i,Q,hv,F,G⟩ := a.frame c h hu
  obtain ⟨W,j,Z,hw,K,_⟩ := a.frame c (.step h i Q F G) hv
  exact ⟨W,hw,⟨windowOfSteps basis H h.le F K⟩⟩

/-- The comparison, the analytic estimates, and the length of the complexes
may all depend on the point of the base and on the degree under study. -/
def LocalCalculation (M : SheafOfModules.{0} R) (q : ℕ) (p : Y) : Prop :=
  ∃ (U : Opens Y) (basis : Tests U) (C D : Tower R) (r : Restriction C D) (m : ℕ),
    p ∈ U ∧ q+1 ≤ m ∧ Nonempty (Model (C.d q) (C.d (q+1)) M U) ∧
      Comparison r basis ∧ Estimates r basis p m

theorem coherent (hr : Coherent R (SheafOfModules.unit R)) (q : ℕ)
    (localData : ∀ p : Y, LocalCalculation M q p) : Coherent R M := by
  apply coherent_of_windows hr
  intro p
  obtain ⟨_,_,_,_,_,_,hp,hq,⟨H⟩,c,a⟩ := localData p
  exact window a c hp hq H

end Oka.Grauert
