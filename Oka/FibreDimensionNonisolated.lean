module

public import Oka.FibreDimensionSection
public import Oka.AnalyticSpaceDiagonalNeighbourhood
public import Oka.AnalyticSpaceFibreExistence

/-! Analyticity of the nonisolated locus of any holomorphic map between complex spaces, via the relative diagonal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

theorem diagonal_iff {p q : W ⟶ X} (sq : IsPullback p q f f)
    (a : p.base w = x) (b : q.base w = x) :
    Isolated p w ↔ Isolated f x := by
  constructor
  · intro r
    obtain ⟨V,h,o,t⟩ := mem_nhds_iff.mp r
    obtain ⟨U,hx,l⟩ := Diagonal.small sq a b ⟨V,o⟩ t
    filter_upwards [U.isOpen.eventually_mem hx] with y hy e
    obtain ⟨v,c,d⟩ := BaseChange.pair sq x y e.symm
    have z : v = w := h (l v (c.symm ▸ hx) (d.symm ▸ hy)) (c.trans a.symm)
    exact d.symm.trans ((congrArg q.base z).trans b)
  intro r
  have k : ∀ᶠ t in 𝓝 w, f.base (q.base t) = f.base x → q.base t = x :=
    (show Tendsto q.base (𝓝 w) (𝓝 x) from b ▸
      q.base.hom.continuous.continuousAt (x := w)).eventually r
  filter_upwards [k] with t ht e
  apply (BaseChange.embedding sq).injective
  exact Prod.ext e ((ht ((base_apply sq.w t).symm.trans
    (congrArg f.base (e.trans a)))).trans b.symm)

theorem nonisolated (f : X ⟶ Y) : AnalyticSubset X.A {x | ¬ Isolated f x} := by
  let sq := FibreProduct.square f f
  let s := sq.lift (𝟙 X) (𝟙 X) rfl
  have a : s ≫ FibreProduct.left f f = 𝟙 X := sq.lift_fst _ _ _
  have b : s ≫ FibreProduct.right f f = 𝟙 X := sq.lift_snd _ _ _
  have h := nonisolated_section s a
  have e (x : X) : Isolated (FibreProduct.left f f) (s.base x) ↔ Isolated f x :=
    diagonal_iff sq (base_apply a x) (base_apply b x)
  simpa only [e] using h
end Oka.Grauert.AnalyticSpace.FibreDimension
