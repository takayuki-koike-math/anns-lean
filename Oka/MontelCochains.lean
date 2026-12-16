module

public import Oka.Montel
public import Oka.CechLeray

/-! The compact disks of cochains and cocycles. Their topology is read off
by evaluating each component at each point, before dividing by boundaries. -/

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


abbrev O (A : Functions X) := SheafOfModules.unit A.R
abbrev Hol (A : Functions X) (Ω : I → Opens X) (U : Opens X) (l : List I) (n : ℕ) :=
  Co (O A) Ω U l n
abbrev Values (Ω : I → Opens X) (U : Opens X) (l : List I) (n : ℕ) :=
  ∀ t : Pick l n, area Ω U t → ℂ

def val (A : Functions X) (x : Hol A Ω U l n) : Values Ω U l n :=
  fun t p => A.ev p (x t)

theorem val_inj (A : Functions X) :
    Function.Injective (val A (Ω := Ω) (U := U) (l := l) (n := n)) :=
  fun _ _ e => funext fun t => A.ext (congrFun (congrFun e t))

@[simp] theorem val_zero (A : Functions X) : val A (0 : Hol A Ω U l n) = 0 :=
  funext fun _ => funext fun _ => map_zero _

@[simp] theorem val_add (A : Functions X) (x y : Hol A Ω U l n) :
    val A (x+y) = val A x + val A y :=
  funext fun _ => funext fun _ => map_add _ _ _

@[simp] theorem val_sub (A : Functions X) (x y : Hol A Ω U l n) :
    val A (x-y) = val A x - val A y :=
  funext fun _ => funext fun _ => map_sub _ _ _

@[simp] theorem val_mul (A : Functions X) (a : Coeff A.R U) (x : Hol A Ω U l n)
    (t : Pick l n) (p : area Ω U t) :
    val A (Cech.mul a x) t p = A.ev (U := U) ⟨p.val,area_le t p.property⟩ a * val A x t p := by
  change A.ev p (ρ A.R (area_le (Ω := Ω) t) a * (show Coeff A.R _ from x t)) = _
  rw [map_mul,A.res]
  rfl

theorem val_res (A : Functions X) (h : Λ ≤ Ω) (i : V ≤ U) (x : Hol A Ω U l n)
    (t : Pick l n) (p : area Λ V t) :
    val A (Cech.res h i x) t p = val A x t ⟨p.val,mono h i t p.property⟩ :=
  A.res _ _ _

def Family (A : Functions X) (x : T → Hol A Ω U l n) : Prop :=
  ∀ t p, Continuous fun u => val A (x u) t p

namespace Family
variable {x y : T → Hol A Ω U l n}

theorem continuous (h : Family A x) : Continuous (fun u => val A (x u)) :=
  continuous_pi fun t => continuous_pi (h t)

theorem restrict (h : Family A x) (k : Λ ≤ Ω) (i : V ≤ U) :
    Family A (fun u => Cech.res k i (x u)) := by
  intro t p
  simp only [val_res]
  exact h _ _

theorem sub (h : Family A x) (k : Family A y) : Family A (fun u => x u - y u) := by
  intro t p
  simp only [val_sub,Pi.sub_apply]
  exact (h t p).sub (k t p)

theorem pair {x : T → Hol A Ω U (a::l) (n+1)} (h : Family A (fun u => fst (x u)))
    (k : Family A (fun u => snd (x u))) : Family A x := by
  intro t p
  cases t with
  | skip t => exact h t p
  | take t => exact k t p

theorem diff (h : Family A x) : Family A (fun u => δ (x u)) := by
  induction l generalizing n U with
  | nil => intro t; cases t
  | cons a l ih =>
    cases n with
    | zero =>
      apply pair
      · simp only [fst_δ₀]
        apply ih
        intro t p
        cases t
        exact h .nil p
      · intro t p
        cases t
        change Continuous fun u => A.ev p (ρ A.R (inf_le_left (b := Ω a)) (x u .nil))
        refine (h .nil ⟨p.val,p.property.1⟩).congr ?_
        intro u
        exact (A.res (inf_le_left (a := U) (b := Ω a)) p (x u .nil)).symm
    | succ n =>
      have h₁ : Family A (fun u => fst (x u)) := fun t p => h (.skip t) p
      have h₂ : Family A (fun u => snd (x u)) := fun t p => h (.take t) p
      apply pair
      · simp only [fst_δ]
        exact ih h₁
      · simp only [snd_δ]
        exact (h₁.restrict le_rfl inf_le_left).sub (ih h₂)

end Family

def limited (A : Functions X) (x : Hol A Ω U l n) : Prop :=
  ∀ t p, ‖val A x t p‖ ≤ 1

def bounded (A : Functions X) (Ω : I → Opens X) (U : Opens X) (l : List I) (n : ℕ) :=
  {v : Values Ω U l n | ∀ t, v t ∈ ballSet A (area Ω U t)}

theorem limited.val_mem {x : Hol A Ω U l n} (h : limited A x) : val A x ∈ bounded A Ω U l n :=
  fun t => ⟨⟨x t,rfl⟩,h t⟩

theorem realises (v : bounded A Ω U l n) : ∃ x : Hol A Ω U l n, val A x = v.val := by
  choose x hx using fun t => (v.property t).1
  exact ⟨x,funext hx⟩

/-- Compactness for images of bounded cochains satisfying a closed equation. -/
theorem compact_image (sm : Smooth A) (P : Hol A Ω U l n → Prop)
    (cl : ∀ {T : Type} [TopologicalSpace T] (x : T → Hol A Ω U l n),
      Family A x → IsClosed {t | P (x t)})
    {E : Type} [TopologicalSpace E] (g : Hol A Ω U l n → E)
    (ct : ∀ {T : Type} [TopologicalSpace T] (x : T → Hol A Ω U l n),
      Family A x → Continuous (g ∘ x)) :
    IsCompact (g '' {x | limited A x ∧ P x}) := by
  let B := bounded A Ω U l n
  have hB : IsCompact B := isCompact_pi_infinite fun t => Montel.compact (sm _).some
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB
  choose x hx using (realises (A := A) (Ω := Ω) (U := U) (l := l) (n := n))
  have hf : Family A x := by
    intro t p
    simp only [hx]
    exact (continuous_apply p).comp ((continuous_apply t).comp continuous_subtypeVal)
  have e : g '' {z | limited A z ∧ P z} = (g ∘ x) '' {t | P (x t)} := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,h⟩,rfl⟩
      let a : B := ⟨val A z,hz.val_mem⟩
      have ha : x a = z := val_inj A (hx a)
      exact ⟨a,show P (x a) by rwa [ha],by simp [ha]⟩
    · rintro ⟨a,h,rfl⟩
      exact ⟨x a,⟨fun t p => by rw [hx]; exact (a.property t).2 p,h⟩,rfl⟩
  rw [e]
  exact (cl _ hf).isCompact.image (ct _ hf)

theorem closed_cycle (x : T → Hol A Ω U l n) (h : Family A x) :
    IsClosed {t | δ (x t) = 0} := by
  have e : {t | δ (x t) = 0} = {t | val A (δ (x t)) = 0} := by
    ext t
    exact (val_inj A).eq_iff.symm.trans (by rw [val_zero]; rfl)
  rw [e]
  exact isClosed_eq h.diff.continuous continuous_const

end Oka.Grauert.Compact
