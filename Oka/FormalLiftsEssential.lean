module

public import Oka.FormalLiftsCodimension

/-! Each point of the obstruction locus is indispensable. For isolated support one can make all restrictions lift away from a chosen point, but obtain a global failure of lifting. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)
variable (hc : (D.map ⊤).comp c = b.scalars)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem detect_germ (v : (under N).H q) :
    ComplexStalk.germ c (obstruction u w q) (p := p) trivial (detect u w q c v) = 0 ↔
      ∃ x, pushMap u q c p w x = Exceptional.sectionGerm u q c N p v := by
  apply Iff.trans _ (ComplexStalk.exact c p (ShortComplex.exact_cokernel (derivedMap u w q))
    (Exceptional.sectionGerm u q c N p v))
  change ComplexStalk.germ c (obstruction u w q) _
    (action (cokernel.π (derivedMap u w q)) ⊤ (Leray.edge u.σ N q v)) = 0 ↔ _
  rw [← morph_germ]
  rfl

include a b H hf hM hk hN

theorem indispensable (d : Remmert.Isolated (locus u w q)) (hp : p ∈ locus u w q) :
    ∃ v : (under N).H q, (¬ ∃ x, Sheaf.H.map (Canonical.mapAb w) q x = v) ∧
      ∀ y, y ≠ p → ∀ n, LiftsAt u w q c y a b v n := by
  have h : ¬ Function.Surjective (pushMap u q c p w) := fun t =>
    (off_iff u w q c p a b hf hM hk hN).mpr t hp
  unfold Function.Surjective at h
  obtain ⟨z,hz⟩ := not_forall.mp h
  let t : ∀ y, G c (obstruction u w q) y :=
    Function.update (fun _ => 0) p (projection u w q c p z)
  obtain ⟨s,hs⟩ := Exceptional.realize c (M := obstruction u w q) Subset.rfl d t
  obtain ⟨v,rfl⟩ := detect_onto u w q c a b H hf hM hk hN s
  refine ⟨v,fun e => ?_,fun y hy n => ?_⟩
  · have k := hs p
    rw [(detect_zero u w q c a b H hf hM hk hN v).mpr e,at_zero] at k
    unfold t at k
    rw [Function.update_self] at k
    exact hz ((ComplexStalk.exact c p (ShortComplex.exact_cokernel (derivedMap u w q)) z).mp k.symm)
  · apply (point_iff u w q c y a b hf hM hk hN _).mp _ n
    apply (detect_germ u w q c y v).mp
    rw [hs]
    exact Function.update_of_ne hy _ _

include hc
theorem necessary (F : Finset Y) (n : ℕ)
    (e : ∀ v : (under N).H q, (∃ x, Sheaf.H.map (Canonical.mapAb w) q x = v) ↔
      ∀ y : F, LiftsAt u w q c y.val a b v n) : locus u w q ⊆ (F : Set Y) := by
  have hf' := (single_iff u w q c a b H hf hM hk hN hc).mp ⟨F,n,e⟩
  intro y hy
  by_contra h
  obtain ⟨v,hv,k⟩ := indispensable u w q c y a b H hf hM hk hN
    (Leray.isolated_of hf'.isClosed hf'.isDiscrete) hy
  exact hv ((e v).mpr fun z => k z.val (fun eq => h (eq ▸ z.property)) n)
end Oka.Grauert.FormalLifts
