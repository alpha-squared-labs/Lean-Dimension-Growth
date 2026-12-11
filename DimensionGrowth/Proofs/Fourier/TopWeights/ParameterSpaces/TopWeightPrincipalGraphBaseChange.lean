/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticMarkedTower
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueChart
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierJointEquationDegrees

/-! The arithmetic tree on a principal parameter ring pulls back on the
entire geometric chart to the selector used to certify its compact rows. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier EllipticHalving
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {K L : Type} [Field K] [Field L] [Algebra K L] {p : ℕ}
    (I : Ideal (Poly K p)) (J : Ideal (Poly L p)) (g : Poly K p)
    (model : I.map (MvPolynomial.map (algebraMap K L)) = J)
local notation "h" => MvPolynomial.map (algebraMap K L) g
local notation "R₀" => Localization.Away (Ideal.Quotient.mk I g)
local notation "R₁" => Localization.Away (Ideal.Quotient.mk J (h))
local notation "η" => algebraMap (Poly L p ⧸ J) (R₁)
local notation "β" => baseChartRingMap (polynomialPrincipalChartEquiv I J model g)
local notation "φ" m:arg => MvPolynomial.map (σ:=Fin m) (algebraMap K L)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

/-- Read the same parameter coordinates before or after scalar extension
of the localized reduced component. -/
theorem principalGraphCoordinateMap_scalarExtension (m : ℕ) :
    (MvPolynomial.map (β)).comp (principalGraphCoordinateMap I g m) =
      (principalGraphCoordinateMap J (h) m).comp (φ (p+m)) := by
  let v := (algebraMap (Poly K p ⧸ I) (R₀)).comp (Ideal.Quotient.mk I)
  let v' := (η).comp (Ideal.Quotient.mk J)
  have base : (β).comp v = v'.comp (φ p) := RingHom.ext (polynomialPrincipalChartEquiv_class I J model g)
  apply RingHom.ext
  intro P
  change MvPolynomial.map (β) (MvPolynomial.map v (jointAsFibre K p m P)) =
    MvPolynomial.map v' (jointAsFibre L p m ((φ (p+m)) P))
  rw [MvPolynomial.map_map,base,←jointAsFibre_map,MvPolynomial.map_map]

/-- Equality of both selector trees over the entire base-changed
parameter ring, including all nonclosed points and all branches. -/
theorem principalGraphTree_scalarExtension (m : ℕ) (T : OpenClosedCut (Spec (.of (Poly K (p+m)))))
    (U : OpenClosedCut (Spec (.of (Poly (Poly L p ⧸ J) m))))
    (matchTree : T.pull (sp (((MvPolynomial.map (σ:=Fin m) (Ideal.Quotient.mk J)).comp
      (jointAsFibre L p m)).comp (φ (p+m)))) = U) :
    (T.pull (sp (principalGraphCoordinateMap I g m))).pull (sp (MvPolynomial.map (σ:=Fin m) (β))) =
      U.pull (componentSelectorFibreMap m (η)) := by
  rw [←matchTree,OpenClosedCut.pull_comp,OpenClosedCut.pull_comp]
  apply congrArg T.pull
  rw [componentSelectorFibreMap,←Spec.map_comp,←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply (principalGraphCoordinateMap_scalarExtension I J g model m).trans
  apply RingHom.ext
  intro P
  change MvPolynomial.map _ _ = MvPolynomial.map (η) (MvPolynomial.map (Ideal.Quotient.mk J) _)
  rw [MvPolynomial.map_map]

end DimensionGrowth.Deligne
