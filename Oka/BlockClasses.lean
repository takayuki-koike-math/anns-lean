module

public import Oka.SixCovers
public import Oka.ConstantSections

/-! Descent from scalar arrays to actual cohomology classes for general coefficients. -/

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
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (g : Map A B f) (J : InjectiveResolution M)
open Resolution
variable {L : Basis Ξ M l (q+1)} {k : Δ ≤ Ξ}


abbrev Linked (x : Co M Δ ⊤ l (q+1)) (s : Sec (push g.ringMap (syz J q)) ⊤) :=
  Represents g.ringMap J (Ω := Δ) (D := ⊤) (l := l) (q := q) x s

def InSpan (L : Basis Ξ M l (q+1)) (k : Δ ≤ Ξ)
    (P : Submodule (constants B ⊤) (Sec (H g.ringMap J q) ⊤)) (v : Raw L.slots Δ) :=
  ∃ (a : Vec A L.slots Δ) (s : Sec (push g.ringMap (syz J q)) ⊤),
    read a = v ∧ Linked g J (L.out k a) s ∧ action (π g.ringMap J q) ⊤ s ∈ P

variable {g J}
variable {v w : Raw L.slots Δ} {E : Submodule (constants B ⊤) (Sec (H g.ringMap J q) ⊤)}

theorem InSpan.add (h : InSpan g J L k E v) (u : InSpan g J L k E w) :
    InSpan g J L k E (v+w) := by
  obtain ⟨x,s,rfl,hx,hs⟩ := h
  obtain ⟨y,t,rfl,hy,ht⟩ := u
  refine ⟨x+y,s+t,read_add _ _,?_,by rw [map_add]; exact E.add_mem hs ht⟩
  rw [L.out_add]
  exact Represents.add hx hy

include sm in
theorem InSpan.scale (b : B.Calculus) (h : InSpan g J L k E v) (r : ℝ) :
    InSpan g J L k E (r • v) := by
  obtain ⟨x,s,rfl,hx,hs⟩ := h
  obtain ⟨z,hz⟩ := b (I := Empty) Empty.elim ⊤ (fun _ => (r:ℂ)) (fun _ _ => analyticAt_const)
  have he : (show Coeff A.R ⊤ from pull g.ringMap ⊤ z) = Compact.scalar sm ⊤ r := by
    apply A.ext
    exact fun p => (g.ev z p).trans ((hz _).trans (Compact.ev_scalar sm r p).symm)
  refine ⟨times sm r x,z • s,read_times sm _ _,?_,by rw [map_smul]; exact E.smul_mem (⟨z,r,hz⟩ : constants B ⊤) hs⟩
  rw [L.out_times sm,← he]
  exact Represents.smul hx z

theorem InSpan.boundary (c : Supports M (l.toFinset.sup Δ)) (a : Vec A L.slots Δ)
    (ha : Coboundary J 0 (L.out k a)) : InSpan g J L k E (read a) := by
  have hd : δ (L.out k a) = 0 := by
    obtain ⟨y,hy,_⟩ := ha
    change δ y = L.out k a at hy
    erw [← hy,δδ]
  obtain ⟨z,hz⟩ := Link.forward_support (J := J) c (Nat.zero_add q) hd
  refine ⟨a,z,rfl,hz,?_⟩
  rw [global_boundary g.ringMap _ (hz.boundary_support c ha)]
  exact E.zero_mem

include sm in
theorem InSpan.span (b : B.Calculus) (c : Supports M (l.toFinset.sup Δ))
    {S : Set (Raw L.slots Δ)} (h : ∀ v ∈ S, InSpan g J L k E v)
    (hv : v ∈ Submodule.span ℝ S) : InSpan g J L k E v := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact h _ hx
  | zero =>
    rw [← read_zero (A := A)]
    exact InSpan.boundary c _ (by rw [L.out_zero]; exact zero_coboundary _ _ _)
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul r _ _ hx => exact hx.scale sm b r

theorem InSpan.mem (c : Supports M (l.toFinset.sup Δ)) {x : Vec A L.slots Δ}
    {s : Sec (push g.ringMap (syz J q)) ⊤}
    (h : InSpan g J L k E (read x)) (k' : Linked g J (L.out k x) s) :
    action (π g.ringMap J q) ⊤ s ∈ E := by
  obtain ⟨y,t,he,hy,ht⟩ := h
  obtain rfl := read_inj he
  have e : action (π g.ringMap J q) ⊤ s = action (π g.ringMap J q) ⊤ t := by
    rw [← sub_eq_zero,← map_sub]
    apply global_boundary
    apply Link.boundary_support (Represents.sub k' hy) c
    rw [sub_self]
    exact zero_coboundary _ _ _
  rwa [e]

end Oka.Grauert.Blocks
