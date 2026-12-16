module

public import Oka.CechQuotient

/-! Representatives in the pushed resolution obtained from a Čech cocycle.
The choice disappears in homology before sheafification on the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cech
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D P Q : Opens Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
open Resolution
variable {q : ℕ} {J : InjectiveResolution M}

variable {x y : Sec (sheaf σ M Ω l (q+1)) D} {s t : Sec (push σ (syz J q)) D}



def Represents (J : InjectiveResolution M) (x : Sec (sheaf σ M Ω l (q+1)) D)
    (s : Sec (push σ (syz J q)) D) : Prop :=
  Link J Ω (pre f D) l (n := 0) (q := q) (cell σ x) (upstairs σ _ D s)

variable {σ}

namespace Represents

theorem sub (h : Represents σ J x s) (k : Represents σ J y t) :
    Represents σ J (x-y) (s-t) := Link.sub h k

theorem add (h : Represents σ J x s) (k : Represents σ J y t) :
    Represents σ J (x+y) (s+t) := by
  have hz := h.sub h
  rw [sub_self,sub_self] at hz
  have he := h.sub (hz.sub k)
  rwa [zero_sub,zero_sub,sub_neg_eq_add,sub_neg_eq_add] at he

theorem smul (h : Represents σ J x s) (a : Coeff S D) :
    Represents σ J (a • x) (a • s) := Link.smul h (pull σ D a)

theorem restrict (h : Represents σ J x s) (i : P ≤ D) :
    Represents σ J (rst _ i x) (rst _ i s) :=
  Link.restrict h le_rfl (pre_le f i)

theorem class_eq (hc : pre f D ≤ l.toFinset.sup Ω)
    (h : Represents σ J x s) (k : Represents σ J y t)
    (e : x - y ∈ Set.range (action ((tower σ M Ω l).d q) D)) :
    action (π σ J q) D s = action (π σ J q) D t := by
  rw [← sub_eq_zero,← map_sub]
  exact global_boundary σ _ (Link.boundary (h.sub k) hc ((is_bdry σ J _).mpr e))

theorem unique (hc : pre f D ≤ l.toFinset.sup Ω)
    (h : Represents σ J x s) (k : Represents σ J x t) :
    action (π σ J q) D s = action (π σ J q) D t :=
  h.class_eq hc k ⟨0,by rw [map_zero,sub_self]⟩

theorem zero (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R) (J : InjectiveResolution M) (q : ℕ) (hc : pre f D ≤ l.toFinset.sup Ω) :
    Represents σ J (D := D) (Ω := Ω) (l := l) (q := q) 0 0 := by
  obtain ⟨z,hz⟩ := link_forward σ J (q := q) hc 0 (map_zero _)
  have h : Represents σ J (D := D) (Ω := Ω) (l := l) (q := q) 0 z := hz
  simpa only [sub_self] using h.sub h

theorem sum {T : Type} (hc : pre f D ≤ l.toFinset.sup Ω)
    {g : T → Sec (sheaf σ M Ω l (q+1)) D} {z : T → Sec (push σ (syz J q)) D}
    (h : ∀ j, Represents σ J (g j) (z j)) (u : Finset T) :
    Represents σ J (∑ j ∈ u, g j) (∑ j ∈ u, z j) := by
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero σ J q hc
  | insert j u hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h j).add ih

end Represents

variable (J : InjectiveResolution M)

def representative (hc : pre f D ≤ l.toFinset.sup Ω) (x : Sec (sheaf σ M Ω l (q+1)) D)
    (hx : action ((tower σ M Ω l).d (q+1)) D x = 0) : Sec (push σ (syz J q)) D :=
  (link_forward σ J hc x hx).choose

theorem represents (hc : pre f D ≤ l.toFinset.sup Ω) (x : Sec (sheaf σ M Ω l (q+1)) D)
    (hx : action ((tower σ M Ω l).d (q+1)) D x = 0) :
    Represents σ J x (representative J hc x hx) :=
  (link_forward σ J hc x hx).choose_spec

end Oka.Grauert.Cech
