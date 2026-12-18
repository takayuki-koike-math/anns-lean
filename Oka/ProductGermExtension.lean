module

public import Oka.ProductGermClosed
public import Oka.ProductGermVanishing
public import Oka.JetTensorExtension

/-! The local algebra of an analytic product has the tensor universal property modulo every power of the second maximal ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProductGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm Cartesian
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable (a : Atlas A) (b : Atlas B) {x : X} {y : Y}
variable {I J : Type} {f : X → ℂ} {g : Y → ℂ} {H : X × Y → ℂ}

theorem dense (x : X) (y : Y) :
    JetTensor.DenseFibre (fst a b x y) (snd a b x y) (maximalAt B y) :=
  fun s => ⟨atRight a b x y s,slice_difference a b s⟩

abbrev verticalPower (x : X) (y : Y) (n : ℕ) : Ideal (P a b x y) :=
  (maximalAt B y ^ n).map (snd a b x y)

theorem approximate (n : ℕ) (s : P a b x y) :
    ∃ t : Finset (baseStalk A x × baseStalk B y),
      s - ∑ z ∈ t, fst a b x y z.1 * snd a b x y z.2 ∈ verticalPower a b x y n :=
  JetTensor.finite_sums _ _ _ (dense a b x y) n s

variable {C : Type} [CommRing C]
variable (α : baseStalk A x →+* C) (β : baseStalk B y →+* C)

theorem ext {n : ℕ} (θ φ : P a b x y →+* C)
    (l : ∀ r, θ (fst a b x y r) = φ (fst a b x y r))
    (r : ∀ s, θ (snd a b x y s) = φ (snd a b x y s))
    (h : maximalAt B y ^ n ≤ RingHom.ker (θ.comp (snd a b x y))) :
    θ = φ :=
  JetTensor.ext _ _ _ (dense a b x y) θ φ l r h

theorem extension {n : ℕ} (e : ∀ z : ℂ, α (scalar a x z) = β (scalar b y z))
    (h : maximalAt B y ^ n ≤ RingHom.ker β) :
    ∃! θ : P a b x y →+* C, (∀ r, θ (fst a b x y r) = α r) ∧
      ∀ s, θ (snd a b x y s) = β s := by
  have r : JetTensor.Relations (fst a b x y) (snd a b x y) (maximalAt B y) α β n :=
    fun l => vanish_finset a b α β e _ h l Prod.fst Prod.snd
  obtain ⟨θ,l,t,k⟩ := JetTensor.extension _ _ _ α β (dense a b x y) r
  refine ⟨θ,⟨l,t⟩,fun φ e => Eq.symm ?_⟩
  exact ext a b (n := n) θ φ (fun s => (l s).trans (e.1 s).symm)
    (fun s => (t s).trans (e.2 s).symm) (fun _ hs => k (Ideal.mem_map_of_mem _ hs))
end Oka.Grauert.ProductGerm
