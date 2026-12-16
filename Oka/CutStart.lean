module

public import Oka.GrauertRelative

/-! Replace the auxiliary term with a copy of the first cochain term. This avoids imposing any graph-division assumption on the sections over the entire inverse image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y] {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {C D : Tower R} {r : Restriction C D} {U : Opens Y} {basis : Tests U}
variable {M : SheafOfModules.{0} R}


def index : ℕ → ℕ
  | 0 => 1
  | n+1 => n+1

def start (C : Tower R) : Tower R where
  X n := C.X (index n)
  d
    | 0 => 0
    | n+1 => C.d (n+1)
  start := rfl
  sq := by
    intro n
    cases n with
    | zero => exact zero_comp
    | succ n => exact C.sq _

def first (r : Restriction C D) : Restriction (start C) (start D) where
  r n := r.r (index n)
  comm := by
    intro n
    cases n with
    | zero =>
      change r.r 1 ≫ 0 = 0 ≫ r.r 1
      rw [comp_zero,zero_comp]
    | succ n => exact r.comm _

theorem comparison (h : Comparison r basis) : Comparison (first r) basis := by
  intro n W k hw
  cases n with
  | zero =>
    constructor
    · intro x _
      exact ⟨x,0,map_zero _,by rw [map_zero,add_zero]; rfl⟩
    · intro x _ _ _
      exact ⟨x,rfl⟩
  | succ n =>
    cases n with
    | succ n => exact h _ k hw
    | zero =>
      obtain ⟨a,b⟩ := h 1 k hw
      change Hit (D.d 0) _ _ _ _ at a
      change Detect (C.d 0) _ (D.d 0) _ _ at b
      rw [D.start] at a
      rw [C.start,D.start] at b
      constructor
      · intro x hx
        obtain ⟨_,z,hz,e⟩ := a x hx
        exact ⟨0,z,hz,e⟩
      · intro x hx _ he
        obtain ⟨_,e⟩ := b x hx 0 he
        exact ⟨0,e⟩

def model {q : ℕ} (h : Model (C.d q) (C.d (q+1)) M U) :
    Model ((start C).d q) ((start C).d (q+1)) M U := by
  cases q with
  | succ q => exact h
  | zero =>
    rw [C.start] at h
    refine ⟨h.cl,h.onto,h.res,h.sum,?_,?_⟩
    · intro V i x y hx hy e
      obtain ⟨w,hw⟩ := e
      exact h.boundary i x y hx hy ⟨0,hw⟩
    · intro V i x hx
      rw [h.exact]
      constructor
      · intro he p hp
        obtain ⟨W,j,hw,_,e⟩ := he p hp
        exact ⟨W,j,hw,0,e⟩
      · intro he p hp
        obtain ⟨W,j,hw,_,e⟩ := he p hp
        exact ⟨W,j,hw,0,e⟩

theorem top {X : Type} [TopologicalSpace X]
    {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {f : TopCat.of X ⟶ TopCat.of Y}
    (σ : R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj S)
    (M : SheafOfModules.{0} S) {I : Type} (Ω : I → Opens X) (l : List I)
    (V : Opens Y) (x : Sec ((start (Cech.tower σ M Ω l)).X (l.length+1)) V) : x = 0 := by
  funext t
  exact (Nat.not_succ_le_self _ t.bound).elim

end Oka.Grauert.Cut
