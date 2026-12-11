/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPointedPrincipalChart
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveMixedEndData
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalCurveEndomorphism

/-! On a marked smooth principal parameter curve, an actual mixed lisse
representation gives the End moment for the selected weight. Matching is
required only over residue fields, and positivity only at the marked point. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Matrix MvPolynomial
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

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
/-- A single marked top-weight parameter and the mixed arithmetic system
on the whole parameter curve provide the compact End trace in `Claim.detectTopWeight`. -/
theorem arithmeticSeed_pointedMixedCurveEndomorphism
    (a₀ : (R) →ₐ[K] K) (hit : (H).weightRank A ψ (extendVec (algebraMap K (Alg k)) (coords a₀)) i i ≠ 0)
    (w : ℤ) (mixed : IsPointwiseMixedOfWeightLE (f) x (Fintype.card K) e w ρ)
    (realizable : IsIotaRealizable (f) x e ρ)
    (residue : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
      (j : L →ₐ[k] Alg k), (∀ c : K, j (algebraMap K L c) = algebraMap K (Alg k) c) →
      ∀ a : (R) →ₐ[K] L, Function.Surjective a →
        ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize L)^((i:ℝ)/2)) =
          chosen (closedAt L a))
    : Nonempty (TopWeightEndomorphismData (H) A ψ i 1 (S)) := by
  classical
  obtain ⟨F,alg,tower,compat,degree⟩ := topWeightExtensions_overDefinitionField k K
  let B := BigEtaleSite.containing (X)
  let U := B.obj (X) (BigEtaleSite.contains_containing _)
  have : IsLocallyNoetherian (X) := LocallyOfFiniteType.isLocallyNoetherian (f)
  let J : CompactificationOf (Over.mk (f)) := Classical.choice IsCofiltered.nonempty
  let prime := ringChar K
  have : CharP K prime := ringChar.charP K
  have : Fact prime.Prime := ⟨CharP.char_is_prime K prime⟩
  obtain ⟨q,_,card⟩ := FiniteField.card K prime
  have hp : 2 ≠ prime := fun eq ↦ odd ((Algebra.ringChar_eq k K).trans eq.symm)
  let s₀ := closedAt K a₀
  let j₀ := IsScalarTower.toAlgHom k K (Alg k)
  have onto : Function.Surjective a₀ := fun c ↦ ⟨algebraMap K (R) c,a₀.commutes c⟩
  have same := residue K j₀ (fun c ↦ congrArg j₀ (Algebra.algebraMap_self_apply c)) a₀ onto
  have trace := traceAndWeights_of_nonprincipalSpectra raw ι
    (nonprincipalSpectra_of_polynomialFibres raw ι (polynomialFibreSpectra raw ι))
  have mult := ((trace k p n A ψ odd desc ⟨b,size⟩ nt K j₀ (coords a₀)).1 i).2.2.1 (i:ℤ)
  have count : (H).weightRank A ψ (extendVec (algebraMap K (Alg k)) (coords a₀)) i i = (chosen s₀).card := by
    have jEq : j₀.toRingHom = algebraMap K (Alg k) := rfl
    simpa only [jEq,s₀,Int.cast_natCast] using mult.trans (congrArg Multiset.card same)
  apply topWeightEndomorphismData_of_mixedCurveStratum (H) A ψ i (S) F degree B U (f) J prime q card hp e x ρ ct
    s₀ (principalParameter_rationalPoint_degree I g a₀) w (card ▸ mixed) realizable
    ⟨s₀,Nat.pos_of_ne_zero (fun zero ↦ hit (count.trans zero))⟩
    (fun m _ ↦ principalParameterFieldPoints I g (F m) (compat m))
  intro m hm v
  let y := topWeightClosedPointOfFieldPoint (f) (F m).carrier (principalParameterFieldPoints I g (F m) (compat m) v)
  change ((σ).eigenvalues A ψ (F m).embedding v.val i).filter (fun u ↦ ‖u‖ = (residueSize (F m).carrier)^((i:ℝ)/2)) =
    (chosen y).map (· ^ (m / residueDegree (f) y.val))
  simpa only [degree m hm] using arithmeticSeed_principalClosedPoint_topPowers raw ι I g A ψ odd desc size nt i
    (fun y ↦ chosen y) residue (F m) (compat m) v

end DimensionGrowth.Deligne
