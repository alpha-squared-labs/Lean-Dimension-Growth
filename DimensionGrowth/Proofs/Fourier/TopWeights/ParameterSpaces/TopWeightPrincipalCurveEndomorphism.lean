/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalResidueSpectra
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightParameterFieldExtensions
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPureEndCurveStratum

/-! On a smooth principal parameter curve, matching the retained roots only
at its residue fields supplies the compact End trace in the original
coordinates. The fields, point parametrizations and powers are constructed. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Matrix MvPolynomial
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

/-- The closed point underlying a finite-field evaluation of an affine chart. -/
@[expose]
def affineEvaluationClosedPoint {K T L : Type} [Field K] [CommRing T] [Algebra K T]
    [Field L] [Finite L] [Algebra K L] [LocallyOfFiniteType (Spec.algebraMap K T)] (a : T →ₐ[K] L) :
    closedPoints (Spec (.of T)) :=
  topWeightClosedPointOfFieldPoint (Spec.algebraMap K T) L (Spec.homEquivAlgHom.symm a)

/-- The characteristic roots of the chosen representation at a closed point. -/
@[expose]
def closedRepresentationRoots {K : Type} [Field K] [Finite K] {Y : Scheme.{0}} [ConnectedSpace Y]
    (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] (x : GeometricPoint Y) {s : ℕ}
    (ρ : EtaleFundamentalGroup Y x →* GL (Fin s) ℚ_[2]) (e : ℚ_[2] →+* ℂ)
    (y : closedPoints Y) : Multiset ℂ :=
  ((ρ (geometricFrobeniusFamily f x y)).val.charpoly.map e).roots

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

omit [Fintype K] [IsScalarTower k K (Alg k)] in
include odd desc size nt in
/-- At every point over a compatible finite extension the selected roots are
the powers of the prescribed roots at its closed image. -/
theorem arithmeticSeed_principalClosedPoint_topPowers (rootsAt : closedPoints (X) → Multiset ℂ)
    (residue : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
      (j : L →ₐ[k] Alg k), (∀ c : K, j (algebraMap K L c) = algebraMap K (Alg k) c) →
      ∀ a : (R) →ₐ[K] L, Function.Surjective a →
        ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize L)^((i:ℝ)/2)) =
          rootsAt (closedAt L a))
    (F : TopWeightExtension k) [Algebra K F.carrier] [IsScalarTower k K F.carrier]
    (compat : ∀ c : K, F.embedding (algebraMap K F.carrier c) = algebraMap K (Alg k) c)
    (v : F.points (S)) :
    let y := topWeightClosedPointOfFieldPoint (f) F.carrier (principalParameterFieldPoints I g F compat v)
    ((σ).eigenvalues A ψ F.embedding v.val i).filter (fun u ↦ ‖u‖ = (residueSize F.carrier)^((i:ℝ)/2)) =
      (rootsAt y).map (· ^ (Module.finrank K F.carrier / residueDegree (f) y.val)) := by
  classical
  let Z (v : (X)) := if h : v ∈ closedPoints (X) then rootsAt (⟨v,h⟩ : closedPoints (X)) else 0
  have atClosed (y : closedPoints (X)) : Z y.val = rootsAt y := by
    simp only [Z,dite_eq_left y.property]
  let L := F.carrier
  let point := principalParameterFieldPoints I g F compat v
  let a := Spec.homEquivAlgHom point
  have co : (coords a) = v.val := by
    funext t
    exact (by simpa only [aeval_X] using principalPolynomialPointsEquiv_eval I g a (MvPolynomial.X t) : a _ = _).symm.trans
      (by simpa only [aeval_X] using principalParameterFieldPoints_eval I g F compat v (MvPolynomial.X t))
  have allRoots := arithmeticSeed_principalChart_weightRoots raw ι I g A ψ odd desc size nt i (i:ℤ) Z
    (fun T _ _ _ _ _ j hj a onto ↦ by
      have same := congrArg Z (topWeightClosedPointOfFieldPoint_val (f) T (Spec.homEquivAlgHom.symm a))
      simpa only [Int.cast_natCast] using ((residue T j hj a onto).trans ((atClosed (closedAt T a)).symm.trans same)))
    F.embedding compat a
  have recover : Spec.homEquivAlgHom.symm a = point := Equiv.symm_apply_apply _ _
  rw [co,recover] at allRoots
  let y := topWeightClosedPointOfFieldPoint (f) L point
  have valEq := topWeightClosedPointOfFieldPoint_val (f) L point
  have result := allRoots.trans (congrArg (fun s : Multiset ℂ ↦ s.map (· ^ (Module.finrank K L / residueDegree (f) y.val)))
    ((congrArg Z valEq).symm.trans (atClosed y)))
  change ((σ).eigenvalues A ψ F.embedding v.val i).filter (fun u ↦ ‖u‖ = (residueSize L)^((i:ℝ)/2)) =
    (rootsAt y).map (· ^ (Module.finrank K L / residueDegree (f) y.val))
  simpa only [Int.cast_natCast] using result

variable [SmoothOfRelativeDimension 1 (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))] [ConnectedSpace (Spec (.of (Localization.Away (Ideal.Quotient.mk I g))))]
    [ConnectedSpace ↥(Limits.pullback (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g))) (Spec.map (CommRingCat.ofHom (algebraMap K (Alg K)))))]
    (x : GeometricPoint (Spec (.of (Localization.Away (Ideal.Quotient.mk I g))))) {s : ℕ} (rank : 0 < s)
    (ρ : EtaleFundamentalGroup (Spec (.of (Localization.Away (Ideal.Quotient.mk I g)))) x →* GL (Fin s) ℚ_[2]) (ct : Continuous ρ) (e : ℚ_[2] →+* ℂ)
local notation "roots" y:arg => closedRepresentationRoots (K:=K) (Y:=(X)) (f) x ρ e (y)

include odd desc size nt rank ct in
/-- A positive-rank representation whose roots agree at surjective
evaluations on the chart gives the entire End datum for its parameter
locus. The comparison is needed only in the residue fields. -/
theorem arithmeticSeed_principalCurveEndomorphism
    (residue : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
      (j : L →ₐ[k] Alg k), (∀ c : K, j (algebraMap K L c) = algebraMap K (Alg k) c) →
      ∀ a : (R) →ₐ[K] L, Function.Surjective a →
        ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize L)^((i:ℝ)/2)) =
          roots (closedAt L a)) :
    Nonempty (TopWeightEndomorphismData (H) A ψ i 1 (S)) := by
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
  have hp : 2 ≠ prime := by
    have eq := Algebra.ringChar_eq k K
    exact fun h ↦ odd (eq.trans h.symm)
  apply topWeightEndomorphismData_of_pureCurveStratum (H) A ψ i (S) F degree B U (f) J prime q card hp e x rank ρ ct
    (fun m _ ↦ principalParameterFieldPoints I g (F m) (compat m))
  intro m hm v
  let y := topWeightClosedPointOfFieldPoint (f) (F m).carrier (principalParameterFieldPoints I g (F m) (compat m) v)
  change ((σ).eigenvalues A ψ (F m).embedding v.val i).filter (fun u ↦ ‖u‖ = (residueSize (F m).carrier)^((i:ℝ)/2)) =
    (roots y).map (· ^ (m / residueDegree (f) y.val))
  simpa only [degree m hm] using arithmeticSeed_principalClosedPoint_topPowers raw ι I g A ψ odd desc size nt i
    (fun y ↦ roots y) residue (F m) (compat m) v

end DimensionGrowth.Deligne
