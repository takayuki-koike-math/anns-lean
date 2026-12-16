module

public import Oka.PointCoherence
public import Oka.CompactCover

/-! Pass from a real span of evaluated cocycles to generators in the derived functor. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Compact
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X]
variable {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
open Stein Cech Montel
variable {A : Functions X} {q : ℕ}
variable {T : Type} [TopologicalSpace T]
variable (sm : Smooth A)
open scoped Pointwise

variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (g : Map A B f) (J : InjectiveResolution (O A))
open Resolution


abbrev Attached (x : Hol A Δ ⊤ l (q+1)) (s : Sec (push g.ringMap (syz J q)) ⊤) :=
  Represents g.ringMap J (Ω := Δ) (D := ⊤) (l := l) (q := q) x s

def Present (P : Submodule B.Global (Sec (H g.ringMap J q) ⊤)) (v : Values Δ ⊤ l (q+1)) :=
  ∃ (x : Hol A Δ ⊤ l (q+1)) (s : Sec (push g.ringMap (syz J q)) ⊤),
    val A x = v ∧ Attached g J x s ∧ action (π g.ringMap J q) ⊤ s ∈ P

variable {g J}
variable {v w : Values Δ ⊤ l (q+1)} {P : Submodule B.Global (Sec (H g.ringMap J q) ⊤)}

theorem Present.add (h : Present g J P v) (k : Present g J P w) : Present g J P (v+w) := by
  obtain ⟨x,s,rfl,hx,hs⟩ := h
  obtain ⟨y,t,rfl,hy,ht⟩ := k
  exact ⟨x+y,s+t,val_add A _ _,Represents.add hx hy,by rw [map_add]; exact P.add_mem hs ht⟩

theorem Present.scale (b : B.Calculus) (h : Present g J P v) (r : ℝ) :
    Present g J P (r • v) := by
  obtain ⟨x,s,rfl,hx,hs⟩ := h
  obtain ⟨z,hz⟩ := b (I := Empty) Empty.elim ⊤ (fun _ => (r:ℂ)) (fun _ _ => analyticAt_const)
  refine ⟨Cech.mul (pull g.ringMap ⊤ z) x,z • s,?_,Represents.smul hx z,?_⟩
  · funext t p
    have e : A.ev (U := ⊤) ⟨p.val,trivial⟩ (pull g.ringMap ⊤ z) = (r:ℂ) :=
      (g.ev z ⟨p.val,trivial⟩).trans (hz _)
    rw [val_mul,e]
    exact Complex.real_smul.symm
  · rw [map_smul]; exact P.smul_mem z hs

theorem Present.boundary (c : ⊤ ≤ l.toFinset.sup Δ) (y : Hol A Δ ⊤ l q) :
    Present g J P (val A (bd y)) := by
  obtain ⟨z,hz⟩ := Link.forward (J := J) (x := bd y) c (Nat.zero_add q) (by
    unfold bd; split <;> simp [δδ])
  refine ⟨_,z,rfl,hz,?_⟩
  rw [global_boundary g.ringMap _ (hz.boundary c (bd_coboundary J y))]
  exact P.zero_mem

theorem Present.span (b : B.Calculus) (c : ⊤ ≤ l.toFinset.sup Δ)
    {S : Set (Values Δ ⊤ l (q+1))} (h : ∀ v ∈ S, Present g J P v)
    (hv : v ∈ Submodule.span ℝ (S ∪ boundaries A ⊤ l q Δ)) :
    Present g J P v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with hx|⟨y,_,rfl⟩
    · exact h _ hx
    · exact Present.boundary c _
  | zero =>
    simpa only [bd_zero,val_zero] using
      Present.boundary (P := P) (g := g) (J := J) c (0 : Hol A Δ ⊤ l q)
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul r _ _ hx => exact hx.scale b r

theorem Present.mem (c : ⊤ ≤ l.toFinset.sup Δ) {x : Hol A Δ ⊤ l (q+1)}
    {s : Sec (push g.ringMap (syz J q)) ⊤}
    (h : Present g J P (val A x)) (k : Attached g J x s) :
    action (π g.ringMap J q) ⊤ s ∈ P := by
  obtain ⟨y,t,he,hy,ht⟩ := h
  obtain rfl := val_inj A he
  rwa [Represents.unique c k hy]

end Oka.Grauert.Compact
