/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalCurveEndomorphism

/-! Closed-point multiplicities on an arithmetic parameter chart recover the
highest-weight rank at every geometric parameter in the original locus. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Matrix MvPolynomial
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

/-- The coordinates of any geometric parameter lie in a finite field
containing the prescribed field of definition, with the given embedding. -/
theorem parameterOverDefinitionField {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K]
    [Algebra k K] [Algebra K (Alg k)] [IsScalarTower k K (Alg k)] {p : ℕ} (z : Vec (Alg k) p) :
    ∃ (F : TopWeightExtension k) (_ : Algebra K F.carrier), IsScalarTower k K F.carrier ∧
      (∀ c : K, F.embedding (algebraMap K F.carrier c) = algebraMap K (Alg k) c) ∧
      ∃ w : Vec F.carrier p, extendVec F.embedding.toRingHom w = z := by
  have : IsAlgClosure K (Alg k) := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K:=k) K⟩
  let e := IsAlgClosure.equiv K (Alg K) (Alg k)
  let t := extendVec e.symm.toRingHom z
  let T := parameterResidueField t
  let := ((algebraMap K T).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K T := IsScalarTower.of_algebraMap_eq' rfl
  let j := e.toAlgHom.comp (parameterResidueField t).val
  let F : TopWeightExtension k := {carrier := T, embedding := j.restrictScalars k}
  exact ⟨F,inferInstance,inferInstance,fun c ↦ j.commutes c,residueParameter t,funext fun v ↦ e.apply_symm_apply (z v)⟩

variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H" => ((σ).withBettiGraphRanks ι).withGeometricRanks ι
variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K]
    [Algebra K (Alg k)] [IsScalarTower k K (Alg k)] {p n b : ℕ} (I : Ideal (Poly K p)) (g : Poly K p)
    (A : Phase k p n) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (desc : A.definedOver)
    (size : A.bounded b) (nt : ψ ≠ 1) (i : ℕ)
local notation "R" => Localization.Away (Ideal.Quotient.mk I g)
local notation "X" => Spec (.of (R))
local notation "f" => Spec.algebraMap K (R)
local notation "S" => principalParameterLocus (k:=k) I g
local notation "coords" a:arg => (principalPolynomialPointsEquiv I g (a)).val
local notation "closedAt" fieldArg:arg a:arg => affineEvaluationClosedPoint (K:=K) (T:=(R)) (L:=(fieldArg)) (a)

variable [LocallyOfFiniteType (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))]

include odd desc size nt in
/-- If the residue-field roots have constant multiplicity on a chart,
the common geometric rank has that multiplicity throughout the chart. -/
theorem arithmeticSeed_principalWeightRank (rootsAt : closedPoints (X) → Multiset ℂ)
    (residue : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
      (j : L →ₐ[k] Alg k), (∀ c : K, j (algebraMap K L c) = algebraMap K (Alg k) c) →
      ∀ a : (R) →ₐ[K] L, Function.Surjective a →
        ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize L)^((i:ℝ)/2)) =
          rootsAt (closedAt L a))
    (r : ℕ) (same : ∀ y, (rootsAt y).card = r) (z : Vec (Alg k) p) (on : z ∈ (S)) :
    (H).weightRank A ψ z i i = r := by
  obtain ⟨F,inst,tower,compat,w,rfl⟩ := parameterOverDefinitionField (K:=K) z
  let v : F.points (S) := ⟨w,F.mem_points.mpr on⟩
  have roots := arithmeticSeed_principalClosedPoint_topPowers raw ι I g A ψ odd desc size nt i rootsAt residue F compat v
  let trace := traceAndWeights_of_nonprincipalSpectra raw ι
    (nonprincipalSpectra_of_polynomialFibres raw ι (polynomialFibreSpectra raw ι))
  have mult := ((trace k p n A ψ odd desc ⟨b,size⟩ nt F.carrier F.embedding w).1 i).2.2.1 (i:ℤ)
  apply mult.trans
  change (((σ).eigenvalues A ψ F.embedding v.val i).filter
    (fun t ↦ ‖t‖ = (residueSize F.carrier)^(((i:ℤ):ℝ)/2))).card = r
  simpa only [Int.cast_natCast,Multiset.card_map,same] using congrArg Multiset.card roots

end DimensionGrowth.Deligne
