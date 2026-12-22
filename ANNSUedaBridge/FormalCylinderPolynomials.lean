module

public import ANNSUedaBridge.FormalCylinderPersistence

/-! # ANNS IV.2.10. Realizing truncated series by analytic families -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalCylinder

open Oka Oka.HolGerm Oka.Grauert.Coordinate
open FormalDisc FormalPrinciple.Change Tower
variable {d r n m l : ℕ}

variable {X : Type} [TopologicalSpace X] {B : X → E d} {x : X}

abbrev PS (r : ℕ) (A : Type) := MvPowerSeries (Fin r) A

theorem truncate_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (s : PS r R) (n : ℕ) :
    (MvPowerSeries.map f s).truncTotal n = MvPolynomial.map f (s.truncTotal n) := by
  ext j
  rw [MvPolynomial.coeff_map,MvPowerSeries.coeff_truncTotal_eq_ite,
    MvPowerSeries.coeff_truncTotal_eq_ite,MvPowerSeries.coeff_map]
  split <;> simp

theorem map_onto {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (h : Surjective f) : Surjective (MvPowerSeries.map (σ:=Fin r) f) := by
  intro s
  choose a ha using fun i => h (s.coeff i)
  refine ⟨a,?_⟩
  ext i
  exact ha i

def polynomial (B : X → E d) (x : X) (r : ℕ) :
    MvPolynomial (Fin r) (regular B x) →+* regular (along B r) x :=
  MvPolynomial.eval₂Hom (lifted B x r) (variableFamily B x)

theorem read_polynomial (B : X → E d) (x z : X) (r : ℕ) :
    (read (along B r) x z).comp (polynomial B x r) =
      (block d r).polynomials.comp (MvPolynomial.map (read B x z)) := by
  ext
  · simp only [RingHom.comp_apply,polynomial,FormalDisc.Block.polynomials,
      MvPolynomial.map_C,MvPolynomial.eval₂Hom_C]
    rfl
  · simp only [RingHom.comp_apply,polynomial,FormalDisc.Block.polynomials,
      MvPolynomial.map_X,MvPolynomial.eval₂Hom_X']
    rfl

def realize (n : ℕ) (s : PS r (regular B x)) : regular (along B r) x :=
  polynomial B x r (s.truncTotal (n+1))

theorem realize_jet (n : ℕ) (s : PS r (regular B x)) (z : X) :
    cut r n (realize n s) z =
      (block d r).truncation n (MvPowerSeries.map (read B x z) s) := by
  rw [Block.truncation_apply,truncate_map]
  exact congrArg (Tower.take _ n)
    (DFunLike.congr_fun (read_polynomial B x z r) (s.truncTotal (n+1)))

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
