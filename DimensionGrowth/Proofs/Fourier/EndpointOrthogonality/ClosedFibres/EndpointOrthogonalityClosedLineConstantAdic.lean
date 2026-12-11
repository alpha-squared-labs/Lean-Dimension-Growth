/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineCoefficientReduction
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineCyclicLimit

/-! Untwisted integral top compact cohomology of the closed free line. The
transition at each precision is the cohomology map of the constant quotient
of coefficients. Its geometric Frobenius has Tate factor q on the limit. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] (unit : (p : K) ≠ 0)
local notation "V" n:arg => affineLineConstantGroup K (p^n) 2
local notation "r" n:arg => closedLineConstantReduction K (pow_dvd_pow p (Nat.le_succ n)) 2

/-- The ordinary inverse limit of the untwisted finite-level compact groups
with actual constant coefficient quotient maps. -/
abbrev closedLineConstantLimit := closedLineCyclicLimit (fun n ↦ V n) (fun n ↦ r n)

/-- Compatible cyclic traces for the actual untwisted prime-power coefficients. -/
def closedLineConstantLevelTrace (n : ℕ) : V n ≃+ ZMod (p^n) :=
  closedLineCyclicCoordinates p (fun n ↦ V n) (fun n ↦ r n)
    (fun n ↦ closedLineConstantReduction_surjective K _ (tateLevelUnit K p unit (n+1)))
    (fun n ↦ affineLineConstantTrace K _ (pow_pos (Fact.out : p.Prime).pos n) (tateLevelUnit K p unit n)) n

theorem closedLineConstantLevelTrace_reduce (n : ℕ) (x : V (n+1)) :
    ZMod.castHom (pow_dvd_pow p n.le_succ) _ (closedLineConstantLevelTrace K p unit (n+1) x) = closedLineConstantLevelTrace K p unit n ((r n) x) :=
  closedLineCyclicCoordinates_step p (fun n ↦ V n) (fun n ↦ r n)
    (fun n ↦ closedLineConstantReduction_surjective K _ (tateLevelUnit K p unit (n+1)))
    (fun n ↦ affineLineConstantTrace K _ (pow_pos (Fact.out : p.Prime).pos n) (tateLevelUnit K p unit n)) n x

/-- The ordinary constant coefficient limit is a single integral Tate line.
The additive coordinates use a compatible choice of geometric generators. -/
def closedLineConstantAdicTrace : closedLineConstantLimit K p ≃+ ℤ_[p] :=
  closedLineCyclicAdicTrace p (fun n ↦ V n) (fun n ↦ r n) (closedLineConstantLevelTrace K p unit)
    (closedLineConstantLevelTrace_reduce K p unit)

/-- The integral coordinate reduces to the specified geometric trace at each level. -/
theorem closedLineConstantAdicTrace_level (x : closedLineConstantLimit K p) (n : ℕ) :
    PadicInt.toZModPow n (closedLineConstantAdicTrace K p unit x) = closedLineConstantLevelTrace K p unit n (x.val n) :=
  closedLineCyclicAdicTrace_level p (fun n ↦ V n) (fun n ↦ r n) (closedLineConstantLevelTrace K p unit)
    (closedLineConstantLevelTrace_reduce K p unit) x n

include unit in
/-- Projection onto any actual finite compact group is surjective. -/
theorem closedLineConstantLimit_project_surjective (n : ℕ) :
    Function.Surjective (fun x : closedLineConstantLimit K p ↦ x.val n) :=
  closedLineCyclicLimit_project_surjective p (fun n ↦ V n) (fun n ↦ r n) (closedLineConstantLevelTrace K p unit)
    (closedLineConstantLevelTrace_reduce K p unit) n

variable (k : Type) [Field k] [Fintype k] (primeToChar : (p : Alg k) ≠ 0)
local notation "q" => Fintype.card k
local notation "L" => closedLineConstantLimit (Alg k) p

/-- Frobenius on the inverse limit induced level by level by the geometric
pullback on the actual compact extension by zero. -/
def closedLineConstantAdicFrobenius : (L) →+ (L) :=
  closedLineCyclicLimitEnd (fun n ↦ affineLineConstantGroup (Alg k) (p^n) 2)
    (fun n ↦ closedLineConstantReduction (Alg k) (pow_dvd_pow p (Nat.le_succ n)) 2) (q)
    (fun n ↦ affineLineConstantFrobenius (p^n) k 2)
    (fun n ↦ affineLineConstantFrobenius_eq _ k (pow_pos (Fact.out : p.Prime).pos n) (tateLevelUnit _ p primeToChar n))

/-- The actual geometric Frobenius equals multiplication by q on the
integral limit before any extension of scalars. -/
theorem closedLineConstantAdicFrobenius_eq (x : L) :
    closedLineConstantAdicFrobenius p k primeToChar x = (q) • x :=
  closedLineCyclicLimitEnd_eq (fun n ↦ affineLineConstantGroup (Alg k) (p^n) 2)
    (fun n ↦ closedLineConstantReduction (Alg k) (pow_dvd_pow p (Nat.le_succ n)) 2) (q)
    (fun n ↦ affineLineConstantFrobenius (p^n) k 2)
    (fun n ↦ affineLineConstantFrobenius_eq _ k (pow_pos (Fact.out : p.Prime).pos n) (tateLevelUnit _ p primeToChar n)) x

end DimensionGrowth.EndpointOrthogonality
