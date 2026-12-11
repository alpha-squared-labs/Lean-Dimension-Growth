/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightComponentStrata
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalRankLocus
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalMixedCurve

/-! The residue stalks on a mixed principal parameter curve decide between
an empty weight support and a whole positive End stratum. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Matrix MvPolynomial
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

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

variable [SmoothOfRelativeDimension 1 (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))] [ConnectedSpace (Spec (.of (Localization.Away (Ideal.Quotient.mk I g))))]
    [ConnectedSpace ↥(Limits.pullback (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g))) (Spec.map (CommRingCat.ofHom (algebraMap K (Alg K)))))]
    (x : GeometricPoint (Spec (.of (Localization.Away (Ideal.Quotient.mk I g))))) {s : ℕ}
    (ρ : EtaleFundamentalGroup (Spec (.of (Localization.Away (Ideal.Quotient.mk I g)))) x →* GL (Fin s) ℚ_[2]) (ct : Continuous ρ) (e : ℚ_[2] →+* ℂ)
local notation "roots" y:arg => closedRepresentationRoots (K:=K) (Y:=(X)) (f) x ρ e (y)

local notation "chosen" y:arg => (roots (y)).filter (fun u ↦ ‖u‖ = ((Fintype.card K : ℝ)^((i:ℝ)/2))^residueDegree (f) (y).val)

include odd desc size nt ct in
/-- The marked rational point may have weight rank zero. Its weight
multiplicity agrees with that of every geometric parameter in the chart. -/
theorem arithmeticSeed_mixedPrincipalCurvePiece
    (a₀ : (R) →ₐ[K] K) (w : ℤ) (mixed : IsPointwiseMixedOfWeightLE (f) x (Fintype.card K) e w ρ)
    (realizable : IsIotaRealizable (f) x e ρ)
    (residue : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
      (j : L →ₐ[k] Alg k), (∀ c : K, j (algebraMap K L c) = algebraMap K (Alg k) c) →
      ∀ a : (R) →ₐ[K] L, Function.Surjective a →
        ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize L)^((i:ℝ)/2)) =
          chosen (closedAt L a))
    : TopWeightPiece (H) A ψ i 1 (S) := by
  classical
  let B := BigEtaleSite.containing (X)
  let U := B.obj (X) (BigEtaleSite.contains_containing _)
  have : IsLocallyNoetherian (X) := LocallyOfFiniteType.isLocallyNoetherian (f)
  let J : CompactificationOf (Over.mk (f)) := Classical.choice IsCofiltered.nonempty
  let prime := ringChar K
  have : CharP K prime := ringChar.charP K
  have : Fact prime.Prime := ⟨CharP.char_is_prime K prime⟩
  obtain ⟨q,_,card⟩ := FiniteField.card K prime
  have hp : 2 ≠ prime := fun eq ↦ odd ((Algebra.ringChar_eq k K).trans eq.symm)
  obtain ⟨r,multiplicity⟩ := curveFrobenius_weightMultiplicity B U 2 (f) J (Alg K) prime q card hp
    x ρ ct e w (card ▸ mixed) realizable (i:ℤ)
  have same (y : closedPoints (X)) : (chosen y).card = r := by
    have normEq : ((Fintype.card K : ℝ)^((i:ℝ)/2))^residueDegree (f) y.val =
        ((prime^(q:ℕ) : ℕ):ℝ)^(((residueDegree (f) y.val : ℤ)*(i:ℤ):ℝ)/2) := by
      rw [card,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      simp only [Int.cast_natCast]
      ring
    simpa only [normEq,closedRepresentationRoots] using multiplicity y
  have ranks := arithmeticSeed_principalWeightRank raw ι I g A ψ odd desc size nt i
    (fun y ↦ chosen y) residue r same
  by_cases zero : r = 0
  · exact Or.inl (fun z hz ↦ (ranks z hz).trans zero)
  have positive (z) (hz : z ∈ (S)) : (H).weightRank A ψ z i i ≠ 0 := (ranks z hz).trans_ne zero
  let F : TopWeightExtension k := {carrier := K, embedding := IsScalarTower.toAlgHom k K (Alg k)}
  have on : coords a₀ ∈ F.points (S) := (principalParameterEquations I g F
    (fun c ↦ congrArg F.embedding (Algebra.algebraMap_self_apply c)) _).mpr (principalPolynomialPointsEquiv I g a₀).property
  exact Or.inr ⟨positive,arithmeticSeed_pointedMixedCurveEndomorphism raw ι I g A ψ odd desc size nt i
    x ρ ct e a₀ (positive _ (F.mem_points.mp on)) w mixed realizable residue⟩

section LisseSpectrum
variable {Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Y] [ConnectedSpace Y]
  (π : Y ⟶ Spec (.of K)) [LocallyOfFiniteType π]

/-- The complete Frobenius root multiset at the closed points of a mixed
realizable lisse sheaf. The site and the integral lattice may be chosen. -/
@[expose] def IsMixedLisseStalkSpectrum (e : ℚ_[2] →+* ℂ) (w : ℤ) (Z : closedPoints Y → Multiset ℂ) : Prop :=
  ∃ (B : BigEtaleSite.{0}) (mem : B.Contains Y) (G : LAdicSheaf.{0,1} B (B.obj Y mem) 2),
    G.IsLisse ∧ LAdicSheaf.IsPointwiseMixedOfWeightLE B (B.obj Y mem) 2 π G (Fintype.card K) e w ∧
    LAdicSheaf.IsIotaRealizable B (B.obj Y mem) 2 π G e ∧ ∀ y : closedPoints Y, Z y =
      (((LAdicSheaf.rationalStalkFrobenius B (B.obj Y mem) 2 G y.val
        (finite_residueField π y.val y.property)).charpoly.map e).roots)

private theorem mixedRepresentation_of_lisseSpectrum (y : GeometricPoint Y) (e : ℚ_[2] →+* ℂ)
    (w : ℤ) (Z : closedPoints Y → Multiset ℂ) (spec : IsMixedLisseStalkSpectrum π e w Z) :
    ∃ (s : ℕ) (τ : EtaleFundamentalGroup Y y →* GL (Fin s) ℚ_[2]), Continuous τ ∧
      IsPointwiseMixedOfWeightLE π y (Fintype.card K) e w τ ∧ IsIotaRealizable π y e τ ∧
      ∀ v, Z v = closedRepresentationRoots π y τ e v := by
  obtain ⟨B,mem,G,hl,hm,hr,eq⟩ := spec
  obtain ⟨s,τ,ctτ,mix,realize,pol⟩ := lisseSheaf_mixedRepresentation B (B.obj Y mem) 2 π y G hl
    (Fintype.card K) e w hm hr
  exact ⟨s,τ,ctτ,mix,realize,fun v ↦ (eq v).trans (by rw [pol,closedRepresentationRoots])⟩

end LisseSpectrum

variable [AlgebraicGeometry.IsNoetherian (Spec (.of (Localization.Away (Ideal.Quotient.mk I g))))]

include odd desc size nt x in
/-- A mixed realizable lisse sheaf on the chart supplies the same piece
by comparing its rational Frobenius stalks only over the residue fields. -/
theorem arithmeticSeed_lissePrincipalCurvePiece (a₀ : (R) →ₐ[K] K) (w : ℤ)
    (Z : closedPoints (X) → Multiset ℂ) (spec : IsMixedLisseStalkSpectrum (f) e w Z)
    (residue : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
      (j : L →ₐ[k] Alg k), (∀ c : K, j (algebraMap K L c) = algebraMap K (Alg k) c) →
      ∀ a : (R) →ₐ[K] L, Function.Surjective a →
        let y := closedAt L a
        ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize L)^((i:ℝ)/2)) =
          (Z y).filter (fun u ↦ ‖u‖ = ((Fintype.card K : ℝ)^((i:ℝ)/2))^residueDegree (f) y.val)) :
    TopWeightPiece (H) A ψ i 1 (S) := by
  obtain ⟨s,τ,ctτ,mix,realize,pol⟩ := mixedRepresentation_of_lisseSpectrum (f) x e w Z spec
  apply arithmeticSeed_mixedPrincipalCurvePiece raw ι I g A ψ odd desc size nt i x τ ctτ e a₀ w mix realize
  intro L _ _ _ _ _ j compatible a onto
  simpa only [pol] using residue L j compatible a onto

end DimensionGrowth.Deligne
