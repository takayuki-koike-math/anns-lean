module

public import ANNSUedaBridge.RossiUnit

/-! # ANNS IV.6.15. An effective scalar criterion for Čech exactness -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite
open ANNS.ChapterII Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ComplexGeometry AnalyticGeometry
namespace RossiTest
attribute [local instance] has_ext
variable {R : LocRingSpC} {I : Type} {B : I → Opens R.space} {U V : Opens R.space}

variable {Z : Set R.space} {μ : ℕ}

/-- A sufficient condition for mapping to zero, expressed without modules. -/
def Multiple (Z : Set R.space) (μ : ℕ) (s : Ringed.Sections R.space U) : Prop :=
  ∃ a t : Ringed.Sections R.space U, (∀ y : U,y.val ∈ Z → R.value y a = 0) ∧ s = a^μ * t

theorem away (μ : ℕ) (s : Ringed.Sections R.space U) (h : ∀ x : U,x.val ∉ Z) :
    Multiple (R:=R) Z μ s :=
  ⟨1,s,fun y hy => (h y hy).elim,by rw [one_pow,one_mul]⟩

theorem scalar_exact (h : IsComplexSpace R)
    (inj : Injective (Rossi.restriction h Z (scalars R) μ 1))
    (cov : iSup B = ⊤) (a : A (O R) B 1) (ha : d (O R) B 1 a = 0)
    (b : A (O R) B 0)
    (hb : ∀ t : Fin 2 → I, Multiple (R:=R) (U:=meet (X:=TopCat.of R.space) B t)
      Z μ ((a - d (O R) B 0 b) t)) :
    ∃ v : A (O R) B 0, d (O R) B 0 v = a := by
  refine detect (F:=O R) _ (additive h 1 inj) cov a ha b ?_
  funext t
  let W := meet (X:=TopCat.of R.space) B t
  change Oka.Transfer.action (Rossi.toQuotient h Z (scalars R) μ) W ((a - d (O R) B 0 b) t) = 0
  obtain ⟨u,s,hu,he⟩ := hb t
  exact (congrArg (Oka.Transfer.action (Rossi.toQuotient h Z (scalars R) μ) W) he).trans
    (power_zero (M:=scalars R) (U:=W) h u hu s μ)

/-- The exponent is chosen before the covering and the cochains. -/
theorem exponent (h : IsComplexSpace R) (r : Exhaustion.RossiOn h Z V) :
    ∃ n : ℕ, Injective (Rossi.restriction (Contraction.open_complex h V) (Subtype.val ⁻¹' Z)
      (scalars (R.restrict V)) (n+1) 1) := by
  obtain ⟨m,_,j⟩ := r (M:=scalars (R.restrict V)) (Contraction.open_complex h V).coherent (q:=1) (by decide)
  exact ⟨m,j _ (Nat.le_succ m)⟩

end RossiTest
end
end ANNS.ChapterIV.JetTopology
