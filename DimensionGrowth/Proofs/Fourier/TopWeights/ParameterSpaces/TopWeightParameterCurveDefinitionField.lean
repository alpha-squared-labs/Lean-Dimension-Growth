/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPointedPrincipalChart
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialSaturation
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialSaturation

/-! Descend a finite-type affine algebra, finitely many marked
functions, and two geometric points to one finite extension. -/
public noncomputable section
open MvPolynomial Algebra.TensorProduct
open scoped TensorProduct Classical
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 850000
variable {k : Type} [Field k] [Fintype k]
local notation "Ω" => Alg k

/-- The scheme, a finite list of functions (in particular the coordinates
of a morphism), and two marked points have one field of definition.
The comparison on functions and on point evaluations uses the same
base-change isomorphism. -/
theorem parameterCurveAlgebra_commonDefinitionField (A : Type) [CommRing A] [Algebra Ω A] [Algebra.FiniteType Ω A]
    (x y : A →ₐ[Ω] Ω) {m : ℕ} (v : Fin m → A) (extra : Finset Ω) :
    ∃ K : IntermediateField k Ω, FiniteDimensional k K ∧ Finite K ∧ (∀ c ∈ extra, c∈K) ∧
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
        (e : Ω ⊗[K] B ≃ₐ[Ω] A) (v₀ : Fin m → B) (x₀ y₀ : B →ₐ[K] K),
        (∀ j, e (1 ⊗ₜ[K] v₀ j) = v j) ∧
        (∀ b, x (e (1 ⊗ₜ[K] b)) = algebraMap K Ω (x₀ b)) ∧
        ∀ b, y (e (1 ⊗ₜ[K] b)) = algebraMap K Ω (y₀ b) := by
  classical
  obtain ⟨n,π,onto⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType Ω A)
  choose polys reps using fun j ↦ onto (v j)
  let J := RingHom.ker π.toRingHom
  let coords (s : A →ₐ[Ω] Ω) (i : Fin n) := s (π (X i))
  have val (s : A →ₐ[Ω] Ω) (p : Poly Ω n) : eval (coords s) p = s (π p) := by
    have same : aeval (coords s) = s.comp π := by ext i; simp [coords]
    exact DFunLike.congr_fun same p
  have on (s : A →ₐ[Ω] Ω) : coords s ∈ zeroLocus Ω J := fun p hp ↦ (val s p).trans (by
    change π p=0 at hp
    rw [hp,map_zero])
  let cs := Finset.univ.biUnion fun i ↦ (polys i).coeffs
  let fieldData := ((extra ∪ cs) ∪ Finset.univ.image (coords x)) ∪ Finset.univ.image (coords y)
  obtain ⟨K,fd,fin,inside,I,_,idealEq,_,_⟩ := Deligne.pointedPrincipalParameter_descent_withCoefficients
    (k:=k) fieldData J 1 (coords x) (on x) (by simp)
  let φ := MvPolynomial.map (σ:=Fin n) (algebraMap K Ω)
  have lift (j : Fin m) : ∃ g, φ g=polys j := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    refine ⟨⟨c,inside c ?_⟩,rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hc⟩)))
  choose P hP using lift
  let B := MvPolynomial (Fin n) K ⧸ I
  let : CommRing B := inferInstanceAs (CommRing (MvPolynomial (Fin n) K ⧸ I))
  let : Algebra K B := inferInstanceAs (Algebra K (MvPolynomial (Fin n) K ⧸ I))
  let : Module K B := Algebra.toModule
  let : Algebra.FiniteType K B := inferInstanceAs (Algebra.FiniteType K (MvPolynomial (Fin n) K ⧸ I))
  let e := (BettiPhaseGraph.polyQuotientFibre I Ω).trans
    ((Ideal.quotientEquivAlgOfEq Ω idealEq).trans (Ideal.quotientKerAlgEquivOfSurjective onto))
  have atClass (q : Poly K n) : e (1 ⊗ₜ[K] Ideal.Quotient.mk I q)=π (φ q) := by
    simp only [e,AlgEquiv.trans_apply,BettiPhaseGraph.polyQuotientFibre_class,Ideal.quotientEquivAlgOfEq_mk]
    exact Ideal.quotientKerAlgEquivOfSurjective_mk onto (φ q)
  have point (s : A →ₐ[Ω] Ω) (known : ∀ i, coords s i∈K) :
      ∃ s₀ : B →ₐ[K] K, ∀ b, s (e (1 ⊗ₜ[K] b))=algebraMap K Ω (s₀ b) := by
    let w : Vec K n := fun i ↦ ⟨coords s i,known i⟩
    have evalEq (q : Poly K n) : algebraMap K Ω (aeval w q)=eval (coords s) (φ q) :=
      MvPolynomial.map_eval (algebraMap K Ω) w q
    have van (q) (hq : q∈I) : aeval w q=0 := (algebraMap K Ω).injective
      ((evalEq q).trans ((on s _ (idealEq ▸ Ideal.mem_map_of_mem φ hq)).trans (map_zero _).symm))
    let s₀ := Ideal.Quotient.liftₐ I (aeval w) van
    refine ⟨s₀,?_⟩
    rintro b
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I) b
    exact (congrArg s (atClass q)).trans ((val s (φ q)).symm.trans (evalEq q).symm)
  obtain ⟨x₀,hx⟩ := point x (fun i ↦ inside _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))))
  obtain ⟨y₀,hy⟩ := point y (fun i ↦ inside _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  refine ⟨K,fd,fin,fun c hc ↦ inside c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hc))),
    B,inferInstance,inferInstance,inferInstance,e,fun j ↦ Ideal.Quotient.mk I (P j),x₀,y₀,?_,hx,hy⟩
  exact fun j ↦ (atClass (P j)).trans ((congrArg π (hP j)).trans (reps j))

end DimensionGrowth
