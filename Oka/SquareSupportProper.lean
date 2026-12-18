module

public import Oka.SquareArtinCartesian
public import Oka.RingedBackSupport

/-! A topological fibre product preserves properness on the closed support, with no finiteness assumption on the original sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {σ : Ringed.Arrow R S f} {τ : Ringed.Arrow R' S' g}
variable {η : Ringed.Arrow R' R h} {κ : Ringed.Arrow S' S k}
variable (sq : Commutes σ τ η κ)
variable {M M₁ M₂ : SheafOfModules.{0} R}
variable {N N₁ N₂ : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)
variable {n : ℕ}
variable (c : ℂ →+* Coeff S ⊤) (c' : ℂ →+* Coeff S' ⊤) (p : Y')
variable {A : Functions X} {A' : Functions X'} (T : Thickening R A) (T' : Thickening R' A')

variable [T2Space Y] [T2Space Y'] [LocallyCompactSpace Y']
variable (t : Cartesian sq) (hf : ProperSupport f M)

include t hf in
theorem cartesian_support (e : moduleSupport N ⊆ h ⁻¹' moduleSupport M) :
    ProperSupport g N := by
  apply properSupport_iff.mpr
  intro K hK
  have a := (cartesian_closed sq t).isProperMap
  have H := a.isCompact_preimage ((hf.compact (hK.image k.hom.continuous)).prod hK)
  refine H.of_isClosed_subset ((support_closed N).inter (hK.isClosed.preimage g.hom.continuous)) ?_
  intro z hz
  exact ⟨⟨e hz.1,⟨g z,hz.2,(sq.square z).symm⟩⟩,hz.2⟩

include t hf d d' T T' in
theorem cartesian_back : ProperSupport g ((Ringed.back η).obj M) :=
  cartesian_support sq t hf (Ringed.back_support η d d' T' T M)

include t hf v T T' d d' in
theorem cartesian_tensor
    (l : ∀ p, ∀ z : Fiber g p, Function.Surjective (IdealOver.tensor η d d' z.val v T' T)) :
    ProperSupport g N :=
  cartesian_support sq t hf
    (Ringed.tensor_support η d d' v T' T (fun x => l (g x) ⟨x,rfl⟩))
end Oka.Grauert.BaseSquare
