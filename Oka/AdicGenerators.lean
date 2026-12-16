module

public import Oka.AdicQuotient

/-! Pure powers and all degree-n monomials in finitely many commuting parameters. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [Monoid R] {l m r : List R} {n k j : ℕ}


/-- Each generator on the left is a multiple of one on the right. -/
def Refines (l m : List R) : Prop := ∀ z ∈ l, ∃ w ∈ m, ∃ s, z = s*w

theorem Refines.refl (l : List R) : Refines l l :=
  fun z h => ⟨z,h,1,(one_mul z).symm⟩

theorem Refines.trans (h : Refines l m) (e : Refines m r) : Refines l r := by
  intro z hz
  obtain ⟨w,hw,a,rfl⟩ := h z hz
  obtain ⟨x,hx,b,rfl⟩ := e w hw
  exact ⟨x,hx,a*b,(mul_assoc a b x).symm⟩

theorem Refines.map {S : Type} [Monoid S] (h : Refines l m) (f : R →* S) :
    Refines (l.map f) (m.map f) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  obtain ⟨y,hy,a,rfl⟩ := h x hx
  exact ⟨f y,List.mem_map_of_mem hy,f a,map_mul _ _ _⟩

def purePowers (l : List R) (n : ℕ) : List R := l.map (· ^ n)

def mixed (l : List R) : ℕ → List R
  | 0 => [1]
  | n+1 => l.flatMap (fun x => (mixed l n).map (x * ·))

theorem pure_cons (s : R) : purePowers (s::l) n = s^n :: purePowers l n := rfl

theorem pure_le (l : List R) (h : n ≤ k) :
    Refines (purePowers l k) (purePowers l n) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨x^n,List.mem_map_of_mem hx,x^d,by rw [add_comm,pow_add]⟩

theorem mem_mixed {x : R} : x ∈ mixed l (n+1) ↔ ∃ a ∈ l, ∃ b ∈ mixed l n, a*b = x := by
  simp only [mixed,List.mem_flatMap,List.mem_map]

theorem mixed_le (l : List R) (h : n ≤ k) : Refines (mixed l k) (mixed l n) := by
  induction k, h using Nat.le_induction with
  | base => exact Refines.refl _
  | succ k _ ih =>
    refine Refines.trans ?_ ih
    intro x hx
    obtain ⟨a,_,b,hb,rfl⟩ := mem_mixed.mp hx
    exact ⟨b,hb,a,rfl⟩

theorem pow_mem {z : R} (hz : z ∈ l) (n : ℕ) : z^n ∈ mixed l n := by
  induction n with
  | zero => simp [mixed]
  | succ n ih => exact mem_mixed.mpr ⟨z,hz,z^n,ih,(pow_succ' z n).symm⟩

theorem pure_mixed (l : List R) (n : ℕ) : Refines (purePowers l n) (mixed l n) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact ⟨_,pow_mem hx n,1,(one_mul _).symm⟩

end Oka.Grauert.Adic
