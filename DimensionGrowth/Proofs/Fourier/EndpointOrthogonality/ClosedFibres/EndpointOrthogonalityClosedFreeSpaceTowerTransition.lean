/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceIntegralLevels
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricFirstReduction
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.FiniteCoefficientExactSequence
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSheafBaseChange
public import StacksFrontier.Algebra.Homology.RightDerivedDelta

/-! Consecutive quotient maps on the closed chart's top compact sheaf. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
local notation "T" => fourierIntegralLevelDiagram (k := k) r
local notation "X" => Spec (.of A)
local notation "e" => (finiteEtale_fibre k A r).1
local notation "P" => geometricStalks (X) (Integral k)

private def affineLevelReduction {m n : ℕ} (h : m ≤ n) : (T).obj ⟨n⟩ ⟶ (T).obj ⟨m⟩ :=
  restrictTriangleMap (reduce k h) (changeCharacterSheaf (reduce k h) r (e) _ _ (change_universal k _))
    (modPow k n) (modPow k m) (reduce_comp_modPow k h)

private theorem affineLevelReduction_epi {m n : ℕ} (h : m ≤ n) : Epi (affineLevelReduction (k := k) r h) := by
  let v := changeCharacterSheaf (reduce k h) r (e) _ _ (change_universal k _)
  have : Epi v := quotientSheafMap_epi _ (reduce_surjective k h) v
  exact restrictTriangleMap_epi _ v _ _ _

private def affineLevelCoordinates (x : X) (a : ℕ) :
    (P x).obj ((T).obj ⟨a⟩) ≃+ (Multiplicative k → ZMod (2^a)) := by
  apply Nonempty.some
  let s := geometricPoint x
  let Φ := Scheme.pointSmallEtale s
  obtain ⟨φ,hφ⟩ := Spec.map_surjective s
  let Ω := SeparableClosure ((X).residueField x)
  let f : A →+* Ω := φ.hom
  let : Algebra k Ω := (f.comp (algebraMap k A)).toAlgebra
  have base (v : k) : f (algebraMap k A v) = algebraMap k Ω v := rfl
  obtain ⟨z,hz⟩ := exists_root k Ω (f r)
  let F := levelSheaf r (e) a
  let b := (Φ.sheafFiberCompIso (ModuleCat.restrictScalars.{0} (modPow k a))).app F
  let c := (pointStalkOfEq hφ F).symm
  let d := characterStalkEvaluation r (e) (universal k (ZMod (2^a))) f base ⟨z,hz⟩
  exact ⟨b.toLinearEquiv.toAddEquiv.trans (c.toLinearEquiv.toAddEquiv.trans (d.toAddEquiv.trans
    (MonoidAlgebra.coeffAddEquiv.trans (Finsupp.linearEquivFunOnFinite (ZMod (2^a)) (ZMod (2^a)) (Multiplicative k)).toAddEquiv)))⟩

/-- The kernel of the specified successor morphism in the original integral
diagram is isomorphic to its precision-one sheaf. -/
theorem affineLevelDiagram_successor_shortExact (a : ℕ) :
    ∃ (i : (T).obj ⟨1⟩ ⟶ (T).obj ⟨a+1⟩) (w : i ≫ (T).map (homOfLE a.le_succ).op = 0),
      (ShortComplex.mk i ((T).map (homOfLE a.le_succ).op) w).ShortExact := by
  rw [fourierIntegralLevelDiagram_map_succ]
  let q := affineLevelReduction (k := k) r (show 1 ≤ a+1 by omega)
  let v := affineLevelReduction (k := k) r a.le_succ
  have : Epi q := affineLevelReduction_epi r _
  have : Epi v := affineLevelReduction_epi r _
  have : ∀ x, (P x).Additive := fun x ↦ (P x).additive_of_preserves_binary_products
  obtain ⟨i,w,_,ex⟩ := FiniteCoefficientQuotients.exists_shortExact_of_reductions (P)
    geometricStalks_conservative q v (2^a) 2
    (fun x ↦ (ModuleCat.epi_iff_surjective _).mp (inferInstanceAs (Epi ((P x).map q))))
    (fun x ↦ (ModuleCat.epi_iff_surjective _).mp (inferInstanceAs (Epi ((P x).map v)))) (by
      intro x
      refine ⟨Multiplicative k,inferInstance,?_,?_,⟨affineLevelCoordinates (k := k) r x a⟩⟩
      · exact Eq.mp (congrArg (fun m : ℕ ↦ Nonempty ((P x).obj ((T).obj ⟨1⟩) ≃+ (Multiplicative k → ZMod m))) (pow_one 2)) ⟨affineLevelCoordinates (k := k) r x 1⟩
      · exact Eq.mp (congrArg (fun m : ℕ ↦ Nonempty ((P x).obj ((T).obj ⟨a+1⟩) ≃+ (Multiplicative k → ZMod m))) (pow_succ 2 a)) ⟨affineLevelCoordinates (k := k) r x (a+1)⟩)
  exact ⟨i,w,ex⟩

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom EtaleBaseChange ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "P" => MvPolynomial.map (chartMap (Z)) (E.freeVariablePolynomial h l)
local notation "T" => fourierIntegralLevelDiagram (k := k) (P)
local notation "C" => freeSpaceLineModel (Alg k) (R) f
local notation "Λ" => Integral k
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] [NeZero (2 : Alg k)]

/-- The top compact sheaf on the whole closed incidence chart reduces
surjectively along each actual transition of the integral tower. -/
theorem closedIncidence_topTransition_epi (a : ℕ) :
    letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    Epi (((T) ⋙ chartCompactHigherImage (C) (Λ) (2*f)).map (homOfLE a.le_succ).op) := by
  let : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  let j := extensionByZero (C).j (Λ)
  obtain ⟨i,w,seq⟩ := affineLevelDiagram_successor_shortExact (k := k) (P) a
  let S := ShortComplex.mk i ((T).map (homOfLE a.le_succ).op) w
  have ex := Deligne.smallExtensionByZero_shortExact (C).j (Λ) S seq
  obtain ⟨δ,_,exactness⟩ := Stacks.Cohomology.RightDerivedDelta.exists_delta_exact_composableArrows₅ ex (push (C).p (Λ))
  have van := (((T) ⋙ chartCompactHigherImage (C) (Λ) (2*f+1)).isZero_iff.mp
    (E.closedIncidence_integralDiagram_off h l D (2*f+1) (by omega))) ⟨1⟩
  exact ((exactness (2*f)).exact 1).epi_f (van.eq_of_tgt _ _)

end DimensionGrowth.Endpoint
