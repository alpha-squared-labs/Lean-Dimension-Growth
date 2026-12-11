/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactFrobeniusPowerTrace
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightEndomorphismCoinvariants

/-! From a weight-zero lisse realization of the endomorphism traces on a
stratum to the precise normalized spectral data used by `Claim.detectTopWeight`. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k : Type} [Field k] [Fintype k] {p n : ℕ}
  (H : EtaleData) (A : Phase k p n) (ψ : AddChar k ℂ) (i a : ℕ) (S : Set (Vec (Alg k) p))
  (F : ℕ → TopWeightExtension k) {K : Type} [Field K] [Fintype K]
  [∀ m, Algebra K (F m).carrier] [∀ m, Module.Finite K (F m).carrier]
  (degree : ∀ m, 0 < m → Module.finrank K (F m).carrier = m)
  (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
  (f : X.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (J : CompactificationOf (Over.mk f)) (b q : ℕ) [Fact b.Prime] [CharP K b] (hcard : Fintype.card K = b^q)
  (hℓ : 2 ≠ b) (ι : ℚ_[2] →+* ℂ) (G : LAdicSheaf.{0,1} B X 2)
local notation "E" m:arg => (F (m)).carrier
local notation "XE" m:arg => fieldExtensionScheme B X f (E m)
local notation "fE" m:arg => pullback.snd f (specAlgebraMap K (E m))
local notation "GE" m:arg => LAdicSheaf.inverseImage (fieldExtensionProj B X f (E m)) G
local notation "Fr" r:arg => (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X 2 f J (Alg K) b q hcard G r).hom
local notation "roots" r:arg => (Deligne.arithmeticCompactPolynomial B X f J b q hcard hℓ ι G r).roots

include degree hℓ in
/-- On an arithmetic model of a stratum it suffices to identify its point
traces with a mixed weight-zero lisse sheaf and to exhibit the top Tate
eigenvalue. Weil II supplies each lower weight, and the trace formula over
all extensions supplies the common compact spectrum. -/
theorem topWeightEndomorphismData_of_arithmeticStratum (dim : topologicalKrullDim X.obj ≤ a)
    (lisse : G.IsLisse) (mixed : LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 f G (b^q) ι 0)
    (realizable : LAdicSheaf.IsIotaRealizable B X 2 f G ι)
    (tate : Module.End.HasEigenvalue (Fr ((2*a:ℕ):ℤ)) ((Fintype.card K:ℚ_[2])^a))
    (stalks : ∀ m, 0 < m →
      letI : AlgebraicGeometry.IsNoetherian (XE m).obj := isNoetherian_fieldExtensionScheme B X f (E m)
      ∑ x ∈ (F m).points S, (F m).endTrace H A ψ i x =
        ι (∑ᶠ (y : closedPoints (XE m).obj) (_ : residueDegree (fE m) y.val = 1),
          LinearMap.trace ℚ_[2] _ (LAdicSheaf.rationalStalkFrobenius B (XE m) 2 (GE m)
            y.val (finite_residueField (fE m) y.val y.property)))) :
    Nonempty (TopWeightEndomorphismData H A ψ i a S) := by
  have sizes (m : ℕ) (hm : 0 < m) : residueSize (E m) = (residueSize K)^m := by
    change (Fintype.card (E m) : ℝ) = (Fintype.card K:ℝ)^m
    rw [Module.card_eq_pow_finrank (K := K),degree m hm,Nat.cast_pow]
  have base : residueSize (E 1) = (Fintype.card K : ℝ) := by simpa [residueSize] using sizes 1 Nat.one_pos
  apply topWeightEndomorphismData_of_compactPowers H A ψ i a S F
    (fun m hm ↦ by rw [base]; exact sizes m hm) (fun r ↦ roots r)
  · intro r _ z hz
    obtain ⟨w,le,abs⟩ := Deligne.arithmeticCompact_rootWeight B X f J b q hcard hℓ ι G 0 lisse mixed realizable r z
      (Polynomial.isRoot_of_mem_roots hz)
    exact ⟨w,by simpa using le,by rwa [base]⟩
  · rw [base]
    have := Deligne.arithmeticCompact_finite B X f J b q hcard hℓ G ((2*a:ℕ):ℤ)
    have root := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp tate
    have mapped := Polynomial.IsRoot.map ι root
    have nz := ((Fr ((2*a:ℕ):ℤ)).charpoly_monic.map ι).ne_zero
    have mem := (Polynomial.mem_roots nz).mpr mapped
    simpa only [map_pow,map_natCast,Complex.ofReal_natCast,Deligne.arithmeticCompactPolynomial] using mem
  · intro m pos
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    exact (stalks _ pos).trans (compactFrobenius_extensionTracePowers B X f J b q hcard hℓ ι G
      (E (d+1)) a dim d (degree _ pos))

end DimensionGrowth
