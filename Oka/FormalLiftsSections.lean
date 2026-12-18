module

public import Oka.FormalLiftsCut
public import Oka.GenerationGlobal

/-! Convergence of inhomogeneous linear equations between coherent sheaves over a Stein base. Use arbitrary local powers, possibly with a different open solution at each order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)
variable (hp : P.closedAt D)

include a b hf hM hk hN c

theorem around_of_congruences (hi : I ≤ maximal D p) (s : Sec N ⊤)
    (h : ∀ n : ℕ, ∃ j ≥ n, LocalCongruence u w p P s j) : Around (f := f) w p s := by
  let _ := P.U.isOpen.locallyCompactSpace
  let _ := (pre f P.U).isOpen.locallyCompactSpace
  apply around_open w P.U s P.x
  exact (converge (openLift u P.U) (cut (f := f) w P.U) (subScalars P.U c) P.x P.list
    (sub_atlas a (pre f P.U)) (sub_atlas b P.U)
    (hf.restrict P.U) (Open.coherent _ hM) (hk.restrict P.U) (Open.coherent _ hN)
    ((P.vanishes_iff D).mpr hi) _).mpr h

include u H
omit c in
theorem by_neighbourhoods (s : Sec N ⊤) :
    (∃ t, action w ⊤ t = s) ↔ ∀ y, Around (f := f) w y s := by
  refine ⟨fun h _ => around_global w _ s h,?_⟩
  intro h
  apply (Generation.by_local ((direct u.σ).map w) D H
    (Generation.direct_coherent u a b hf hM) (Generation.direct_coherent u a b hk hN)
    ((upstairs u.σ N ⊤).symm s)).mpr
  intro y _
  obtain ⟨V,hv,t,ht⟩ := h y
  exact ⟨V,le_top,hv,(upstairs u.σ M V).symm t,ht⟩

theorem by_congruences (J : ∀ y : Y, Ideal (stalk S y)) (L : ∀ y, Equations S y (J y))
    (hi : ∀ y, J y ≤ maximal D y) (s : Sec N ⊤) :
    (∃ t, action w ⊤ t = s) ↔ ∀ y n, ∃ j ≥ n, LocalCongruence u w y (L y) s j := by
  refine ⟨?_,fun h => (by_neighbourhoods u w a b H hf hM hk hN s).mpr
    fun y => around_of_congruences u w c y (L y) a b hf hM hk hN (hi y) s (h y)⟩
  rintro ⟨t,rfl⟩ y n
  exact ⟨n,le_rfl,reduce_section u w y (L y) t n⟩

theorem infinitesimal (s : Sec N ⊤) :
    (∃ t, action w ⊤ t = s) ↔
      ∀ p n, ∃ t : Sec (truncation u M p (coordinates D b p) n) ⊤,
        action (term u w p (coordinates D b p) n) ⊤ t =
        action (out (openLift u (coordinates D b p).U) _ (mixed (coordinates D b p).list n)) ⊤
          (piece (f := f) (coordinates D b p).U N s) := by
  constructor
  · rintro ⟨t,rfl⟩ p n
    let L := coordinates D b p
    refine ⟨action (out (openLift u L.U) _ (mixed L.list n)) ⊤
      (piece (f := f) L.U M t),?_⟩
    unfold L
    rw [action_comp,term,termMap,out_arrow,← action_comp,piece_map]
  · intro h
    apply (by_congruences u w c a b H hf hM hk hN (maximal D) (coordinates D b)
      (fun _ => le_rfl) s).mpr
    exact fun y n => ⟨n,le_rfl,around_global _ _ _ (h y n)⟩
end Oka.Grauert.FormalLifts
