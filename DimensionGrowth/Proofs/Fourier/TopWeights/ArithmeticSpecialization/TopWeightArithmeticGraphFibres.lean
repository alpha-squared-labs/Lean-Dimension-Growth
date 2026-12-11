/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticSelectorDescent
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformGraphSelectorCells
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteChartStalkModel

/-! Arithmetic descent of the chosen graph selector with its original
parameter and fibre coordinates. The whole tree specializes correctly at
every geometric parameter on the designated principal open. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 650000

/-- Substitute only the parameter coordinates in a polynomial on the
joint affine space over its arithmetic field of definition. -/
@[expose] def jointParameterEvaluation {K R : Type} [CommRing K] [CommRing R] [Algebra K R] {p : ℕ} (m : ℕ)
    (z : Vec R p) : Poly K (p+m) →+* Poly R m :=
  (MvPolynomial.map (aeval z : Poly K p →ₐ[K] R).toRingHom).comp (jointAsFibre K p m)

private theorem quotientJointEvaluation {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p m : ℕ}
    (J : Ideal (Poly Ω p)) (z : Vec Ω p) (ρ : (Poly Ω p ⧸ J) →+* Ω)
    (eq : ρ.comp (Ideal.Quotient.mk J) = eval z) :
    let v := (MvPolynomial.map (σ:=Fin m) (Ideal.Quotient.mk J)).comp (jointAsFibre Ω p m)
    (MvPolynomial.map ρ).comp (v.comp (MvPolynomial.map (algebraMap K Ω))) =
      jointParameterEvaluation (K:=K) m z := by
  intro v
  have co (t : Poly Ω p) : ρ (Ideal.Quotient.mk J t) = eval z t := DFunLike.congr_fun eq t
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [v,jointParameterEvaluation,jointAsFibre,co]
  · intro i
    cases i using Fin.addCases with
    | left i => simp [v,jointParameterEvaluation,jointAsFibre,co]
    | right i => simp [v,jointParameterEvaluation,jointAsFibre,-Fin.natAdd_eq_addNat]

variable {k : Type} [Field k] [Fintype k] {p n F : ℕ} (A : Phase k p n) (s : IntegralPatternFormat F)
    (θ : IntegralPatternRing (p+n+2) F s →+* Alg k) (Q : PrimeSpectrum (Poly (Alg k) p)) (D : Poly (Alg k) p)
    (T : OpenClosedCut (Spec (.of (Poly (Poly (Alg k) p ⧸ Q.asIdeal) (n+2)))))
local notation "Ω" => Alg k
local notation "S" => FiniteParameterChart.points Q.asIdeal D
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

/-- The joint tree matches the chosen relative selector on the entire
geometric parameter component, as well as after each point evaluation. -/
theorem pointedGraphSelector_arithmeticModel (tree : ComponentGraphSelector A s θ Q D T) (z : (S)) :
    ∃ K : IntermediateField k Ω, FiniteDimensional k K ∧ Finite K ∧
      ∃ (I : Ideal (Poly K p)) (g : Poly K p) (a : Localization.Away (Ideal.Quotient.mk I g) →ₐ[K] K)
        (T₀ : OpenClosedCut (Spec (.of (Poly K (p+(n+2)))))),
        I.map (MvPolynomial.map (algebraMap K Ω)) = Q.asIdeal ∧ MvPolynomial.map (algebraMap K Ω) g = D ∧
        extendVec (algebraMap K Ω) (principalPolynomialPointsEquiv I g a).val = z.val ∧
        T₀.pull (sp (((MvPolynomial.map (σ:=Fin (n+2)) (Ideal.Quotient.mk Q.asIdeal)).comp
          (jointAsFibre Ω p (n+2))).comp (MvPolynomial.map (algebraMap K Ω)))) = T ∧
        ∀ w : (S), T₀.pull (sp (jointParameterEvaluation (K:=K) (n+2) w.val)) =
          canonicalSupportCut Ω (graph (A.domain w.val) (A.value w.val) (A.unit w.val)) ((n+2)+1) := by
  let J := Q.asIdeal
  let q := Ideal.Quotient.mk J
  let v := (MvPolynomial.map (σ:=Fin (n+2)) q).comp (jointAsFibre Ω p (n+2))
  have surj : Function.Surjective v := (MvPolynomial.map_surjective q Ideal.Quotient.mk_surjective).comp
    (fun f ↦ ⟨fibreAsJoint Ω p (n+2) f,DFunLike.congr_fun (jointAsFibre_fibreAsJoint Ω p (n+2)) f⟩)
  obtain ⟨K,fd,fin,I,g,a,T₀,idealEq,cut,coord,model⟩ :=
    pointedPrincipalParameter_descent_withCut J D z.val z.property.1 z.property.2 v surj T
  refine ⟨K,fd,fin,I,g,a,T₀,idealEq,cut,coord,model,fun w ↦ ?_⟩
  let ρ := Ideal.Quotient.lift J (eval w.val) w.property.1
  have eq : ρ.comp q = eval w.val := Ideal.Quotient.lift_comp_mk ..
  have comp : componentSelectorFibreMap (n+2) ρ ≫ (sp (v.comp (MvPolynomial.map (algebraMap K Ω)))) =
      sp (jointParameterEvaluation (K:=K) (n+2) w.val) := by
    rw [componentSelectorFibreMap,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (quotientJointEvaluation J w.val ρ eq))
  rw [←comp,←OpenClosedCut.pull_comp,model]
  exact tree.2 w.val ρ eq w.property.2

/-- A single arithmetic tree on the joint affine space recovers every
node of the canonical selector of the signed graph of each original
geometric fibre. The ideal of the parameter component and the marked
point are defined over this same finite field. -/
theorem pointedGraphSelector_arithmeticFibres (tree : ComponentGraphSelector A s θ Q D T) (z : (S)) :
    ∃ K : IntermediateField k Ω, FiniteDimensional k K ∧ Finite K ∧
      ∃ (I : Ideal (Poly K p)) (g : Poly K p) (a : Localization.Away (Ideal.Quotient.mk I g) →ₐ[K] K)
        (T₀ : OpenClosedCut (Spec (.of (Poly K (p+(n+2)))))),
        I.map (MvPolynomial.map (algebraMap K Ω)) = Q.asIdeal ∧ MvPolynomial.map (algebraMap K Ω) g = D ∧
        extendVec (algebraMap K Ω) (principalPolynomialPointsEquiv I g a).val = z.val ∧
        ∀ w : (S), T₀.pull (sp (jointParameterEvaluation (K:=K) (n+2) w.val)) =
          canonicalSupportCut Ω (graph (A.domain w.val) (A.value w.val) (A.unit w.val)) ((n+2)+1) := by
  obtain ⟨K,fd,fin,I,g,a,T₀,idealEq,cut,coord,_,fibres⟩ :=
    pointedGraphSelector_arithmeticModel A s θ Q D T tree z
  exact ⟨K,fd,fin,I,g,a,T₀,idealEq,cut,coord,fibres⟩

end DimensionGrowth.Deligne
