/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldHilbert90
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierPicard

/-! Divisors on an integral geometric component and the normalized
mod-two cohomological trace associated to a divisor degree. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (C : Scheme.{0}) [IsIntegral C]
local notation "D" => etaleCartierSequence C
local notation "short" => etaleCartierSequence_shortExact C
local notation "hilbert" => EtaleField.etaleUnits_H1_subsingleton C.functionField

/-- The étale Cartier divisor class group of an integral scheme gives
its full small étale first cohomology with coefficients in the units. -/
def etaleCartierPicardEquiv :
    (Sheaf.H.{0} (D).X₃ 0 ⧸ (principalEtaleCartierDivisor C).range) ≃+
      Sheaf.H.{0} (etaleUnits C) 1 := etalePicardOfGenericHilbert90 C hilbert

@[simp] theorem etaleCartierPicardEquiv_mk (d : Sheaf.H.{0} (D).X₃ 0) :
    etaleCartierPicardEquiv C (QuotientAddGroup.mk d) = Sheaf.H.δ short 0 1 rfl d :=
  etalePicardOfGenericHilbert90_mk C hilbert d

variable (deg : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0 →+ ℤ)
  (principal : ∀ a, deg (principalEtaleCartierDivisor C a) = 0)
  {p : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0} (one : deg p = 1)
  (parity : ∀ d, deg d = 0 → ∃ (e : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0)
    (a : Additive C.functionFieldˣ), d = 2 • e + principalEtaleCartierDivisor C a)
  (two : IsUnit (2 : Γ(C,⊤)))
  (brauer : ∀ b : Sheaf.H.{0} (etaleUnits C) 2, 2 • b = 0 → b = 0)

/-- For any invertible positive integer n, the n-th Kummer class detects
the divisors that are multiples of n up to a nonzero rational function. -/
theorem etaleCartierKummerCriterion (n : ℕ) (pos : 0 < n) (unit : IsUnit (n : Γ(C,⊤)))
    (d : Sheaf.H.{0} (D).X₃ 0) :
    Sheaf.H.δ (smallKummer_shortExact C n pos unit) 1 2 rfl (Sheaf.H.δ short 0 1 rfl d) = 0 ↔
      ∃ (e : Sheaf.H.{0} (D).X₃ 0) (a : Additive C.functionFieldˣ),
        d = n • e + principalEtaleCartierDivisor C a :=
  etaleCartierKummer_zero_iff C hilbert n pos unit d

/-- The divisor degree and its parity criterion give the normalized
degree-two trace on the complete curve under the Brauer input. -/
def modTwoTopDegreeOfCartier : Sheaf.H.{0}
    ((constantSheaf C.smallEtaleTopology AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ZMod 2))) 2 ≃+ ZMod 2 :=
  modTwoTopDegree C two (etaleCartierPicardDegree C hilbert deg principal)
    ((etaleCartierPicardDegree_class C hilbert deg principal p).trans one)
    (etaleCartierPicardDegree_divide C hilbert deg principal parity) brauer

theorem modTwoTopDegreeOfCartier_divisor (d : Sheaf.H.{0} (D).X₃ 0) :
    modTwoTopDegreeOfCartier C deg principal one parity two brauer
        (modTwoChernClass C two (Sheaf.H.δ short 0 1 rfl d)) = (deg d : ZMod 2) := by
  let degree := etaleCartierPicardDegree C hilbert deg principal
  have pointDegree : degree (Sheaf.H.δ short 0 1 rfl p) = 1 :=
    (etaleCartierPicardDegree_class C hilbert deg principal p).trans one
  exact (modTwoTopDegree_chern C two degree pointDegree
    (etaleCartierPicardDegree_divide C hilbert deg principal parity) brauer
    (Sheaf.H.δ short 0 1 rfl d)).trans
      (congrArg (fun z : ℤ ↦ (z : ZMod 2)) (etaleCartierPicardDegree_class C hilbert deg principal d))

end DimensionGrowth.EtaleCompactSections
