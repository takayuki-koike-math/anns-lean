module

public import Oka.PrincipalCancellation
public import Oka.ProperSupport

/-! A single exponent works around the compact part of a fibre, uniformly in the next power. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Principal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Parameter
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (T : Thickening R A) (M : SheafOfModules.{0} R) (s : Coeff R ⊤)
variable {a b d : Coeff R ⊤} {U V W : Opens X} {x : X}


theorem uniform (hM : Coherent R M) (a : Atlas A) {K : Set X} (hK : IsCompact K) :
    ∃ n : ℕ, ∀ (k : ℕ) (w : Coeff R ⊤) (e : w = s^n * s^k) (x : X),
      x ∈ K → x ∉ moduleSupport (kernel (up T M e)) := by
  let O (n : ℕ) := offSupport (obstruct T M s n)
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover (fun n => (O n : Set X)) (fun n => (O n).isOpen)
    (fun x _ => mem_iUnion.mpr (regular_power_near T M s hM a x))
  refine ⟨F.sup id,fun k w e x hx => ?_⟩
  obtain ⟨n,hn,hx⟩ := mem_iUnion₂.mp (hF hx)
  exact off_up T M s (Finset.le_sup (f := id) hn) e hx

variable {Y : Type} [TopologicalSpace Y] {f : TopCat.of X ⟶ TopCat.of Y}

theorem uniform_fibre (hM : Coherent R M) (a : Atlas A) (hf : ProperSupport f M) (p : Y) :
    ∃ n : ℕ, ∀ (k : ℕ) (w : Coeff R ⊤) (e : w = s^n * s^k),
      p ∉ f '' moduleSupport (kernel (up T M e)) := by
  obtain ⟨n,hn⟩ := uniform T M s hM a (hf.compact (isCompact_singleton (x := p)))
  refine ⟨n,fun k w e => ?_⟩
  rintro ⟨x,hx,he⟩
  exact hn k w e x ⟨support T M _ (support_kernel (up T M e) hx),he⟩ hx

end Oka.Grauert.Principal
