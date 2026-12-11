/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalQuotientStep

/-! The canonical support tree, read over its ground field, is a list of
polynomial closed tests. Each row either keeps or discards its open part
and continues only on the actual closed complement. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {n : ℕ}
local notation "R" => Poly F n
local notation "row" => Ideal (R) × Bool

def polynomialSupportTree : List (row) → OpenClosedCut (Spec (.of (R)))
  | [] => .discard
  | (J,b)::t => .branch (equationExterior (RingHom.id _) J) (if b then .retain else .discard) (polynomialSupportTree t)

def canonicalSupportRows (F : Type) [Field F] [Algebra F Ω] (S : Set (Vec Ω n)) : ℕ → List (Ideal (Poly F n) × Bool)
  | 0 => []
  | d+1 => (supportEquationIdeal F S,false) ::
      (supportEquationIdeal F (zeroLocus Ω (vanishingIdeal Ω S) \ S),true) :: canonicalSupportRows F (supportRemainder S) d

theorem exterior_id_eq (S : Set (Vec Ω n)) :
    equationExterior (RingHom.id (R)) (supportEquationIdeal F S) = supportExterior F S := by
  ext p
  change (¬ (supportEquationIdeal F S).map (RingHom.id _) ≤ p.asIdeal) ↔ ¬ supportEquationIdeal F S ≤ p.asIdeal
  rw [Ideal.map_id]

theorem canonicalSupportRows_tree (S : Set (Vec Ω n)) (d : ℕ) : polynomialSupportTree (canonicalSupportRows F S d) = canonicalSupportCut F S d := by
  induction d generalizing S with
  | zero => rfl
  | succ d ih => simp only [canonicalSupportRows,polynomialSupportTree,canonicalSupportCut,exterior_id_eq,ih,Bool.false_eq_true,ite_false,ite_true]

local notation "g" I:arg Q:arg => localizedPolynomialMap I Q
local notation "j" I:arg Q:arg => Spec.map (CommRingCat.ofHom (g I Q))
local notation "h" I:arg J:arg Q:arg => boundaryQuotientMap I (I ⊔ J) le_sup_left Q
local notation "ι" I:arg J:arg Q:arg => Spec.map (CommRingCat.ofHom (h I J Q))

theorem polynomialSupportRow_complement (I J : Ideal (R)) (Q : R) :
    Set.range (((j I Q) ⁻¹ᵁ (equationExterior (RingHom.id _) J)).ι.base) = (Set.range (ι I J Q).base)ᶜ := by
  rw [equationExterior_preimage,RingHom.comp_id,localizedEquation_absorb I Q J]
  exact boundaryQuotientMap_complement I (I ⊔ J) le_sup_left Q

theorem polynomialSupportRow_fac (I J : Ideal (R)) (Q : R) : (ι I J Q) ≫ (j I Q) = (j (I ⊔ J) Q) := by
  rw [←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x ↦ boundaryQuotientMap_class I (I ⊔ J) le_sup_left Q x

end DimensionGrowth.Deligne
