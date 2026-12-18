module

public import Oka.EulerVariation

/-! The local formula at the first matrix gives constancy of the full Euler characteristic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable {C : Tower S} {h : ℕ → Y → ℕ} {m : ℕ}

variable {D c}

theorem LocalTail.constant_iff {P : Columns (C.X n) U J}
    (t : LocalTail C O n P) (w : AllDegrees D c C O h) (hp : p ∈ U) :
    (∀ᶠ y in 𝓝 p, alternating h n y = alternating h n p) ↔
      (∀ᶠ y in 𝓝 p, rowRank D P.m y = rowRank D P.m p) := by
  obtain ⟨z,hz⟩ := t.sum w
  apply eventually_congr
  filter_upwards [U.isOpen.mem_nhds hp] with y hy
  have := hz y hy
  have := hz p hp
  omega

theorem euler_near (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
    (hr : Coherent S (SheafOfModules.unit S)) (w : AllDegrees D c C O h)
    (k : PairAt C O 0 p) (e : let _ := StalkRing.ring D p
                              InitialLaw (cochains D c C p) (maximal D p)) :
    ∀ᶠ y in 𝓝 p, euler h y = euler h p := by
  obtain ⟨U,V,i,J,P,Q,hv,s,t⟩ := k
  let _ := StalkRing.ring D p
  obtain ⟨fJ⟩ := t.finite
  have l : LiftsAt D Q.m p := by
    dsimp only [LiftsAt]
    intro h'
    exact e (A := matrix D Q.m h') (B := matrix D P.m (i h'))
      ⟨_,_,rfl,rfl,s.step D c h',t.ready D c (i h')⟩
  exact ((LocalTail.cons s t).constant_iff w hv).mpr
    ((ranks_near D c b hc hr Q.m hv l).mono fun _ a => a.1)
end Oka.Grauert.Perfect
