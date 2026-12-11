/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantNoncyclicGeometry
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantPowerMinors
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Uniform complexity of the invertible-displacement noncyclic tests
and their finite-intersection support in the original coordinates. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

theorem determinantFrame_invertibleComplexity (n : ℕ) :
    ∀ (k : Type) [Field k] (H : Vec k n →ₗ[k] Mat k 3), complexity {z | (H z).det≠0} (n+3+1) := by
  intro k _ H
  let P := (determinantLinearMatrix H).det
  let chart : Chart k n := ⟨[],[P]⟩
  have degree : P.totalDegree≤3 := by
    simpa only [Fintype.card_fin,Nat.mul_one] using
      (totalDegree_det_le (M:=determinantLinearMatrix H) (determinantLinearMatrix_degree H))
  have budget : chart.bounded 3 := by simp [chart,Chart.bounded,degree]
  have eq : {z | (H z).det≠0}=chart.carrier := by
    ext z
    have val : eval z P=(H z).det := ((eval z).map_det _).trans (congrArg Matrix.det (determinantLinearMatrix_eval H z))
    simp [chart,Chart.carrier,val]
  exact eq ▸ Chart.complexity_carrier budget

theorem determinantNoncyclic_productComplexity (n : ℕ) :
    ∃ b, ∀ (k : Type) [Field k] (A H : Vec k n →ₗ[k] Mat k 3) (C₀ : Mat k 3), complexity
      {z | let J := (A z+C₀)*H z; ¬LinearIndependent k (![1,J,J^2] : Fin 3 → Mat k 3)} b := by
  obtain ⟨b,complex⟩ := determinantNoncyclic_complexity n 2
  refine ⟨b,?_⟩
  intro k _ A H D
  let P := determinantLinearMatrix A+D.map (C : k →+* Poly k n)
  let Q := determinantLinearMatrix H
  have degP (i j) : (P i j).totalDegree≤1 := by
    apply (totalDegree_add ..).trans (max_le (determinantLinearMatrix_degree A i j) ?_)
    simp [Matrix.map_apply]
  have valP (z : Vec k n) : P.map (eval z)=A z+D := by
    ext i j
    change eval z (determinantLinearMatrix A i j+C (D i j))=A z i j+D i j
    rw [map_add,eval_C]
    exact congrArg (·+D i j) (congrFun (congrFun (determinantLinearMatrix_eval A z) i) j)
  have val (z : Vec k n) : (P*Q).map (eval z)=(A z+D)*H z :=
    (determinantFrame_matrixProduct P Q z).trans (by rw [valP,show Q.map (eval z)=H z from determinantLinearMatrix_eval H z])
  simpa only [val] using complex k (P*Q) (determinantFrame_productDegree P Q degP (determinantLinearMatrix_degree H))

theorem determinantNoncyclic_finiteGeometry :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (V : Vec k 8 →ₗ[k] Mat k 3) (L : Mat k 3 →ₗ[k] Vec k 8),
      ∃ S : Set (Vec k (8+8)), complexity S b ∧ codimAtLeast S 2 ∧
        ∀ (h : Vec k 8) (A : Mat k 3), (V h).det≠0 →
          ¬LinearIndependent k (![1,A*V h,(A*V h)^2] : Fin 3 → Mat k 3) → Fin.append h (L A)∈S := by
  obtain ⟨d,cyclic⟩ := determinantNoncyclic_productComplexity (9+8)
  let c := (9+8)+3+1
  obtain ⟨b,project⟩ := determinantFrame_linearImage (9+8) (8+8) (c+d+c*d)
  refine ⟨b,?_⟩
  intro k _ _ V L
  let K := ternaryMatrixFrame k
  let first : Vec k (9+8) →ₗ[k] Vec k 9 := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 8)
  let last : Vec k (9+8) →ₗ[k] Vec k 8 := LinearMap.pi fun i ↦ LinearMap.proj (i.natAdd 9)
  let A := K.toLinearMap.comp first
  let H := V.comp last
  let J := (splitEndpointCoordinates k 8 8).symm.toLinearMap.comp (last.prod (L.comp A))
  let X := {z : Vec k (9+8) | (H z).det≠0 ∧
    ¬LinearIndependent k (![1,A z*H z,(A z*H z)^2] : Fin 3 → Mat k 3)}
  have cx : complexity X (c+d+c*d) :=
    (determinantFrame_invertibleComplexity (9+8) k H).inter (by simpa only [add_zero] using cyclic k A H 0)
  have aeq (a : Vec k 9) (h : Vec k 8) : A (Fin.append a h)=K a := congrArg K (funext fun i ↦ Fin.append_left a h i)
  have heq (a : Vec k 9) (h : Vec k 8) : H (Fin.append a h)=V h := congrArg V (funext fun i ↦ Fin.append_right a h i)
  have dim : dimAtMost X 14 := by
    apply incidence_dimension_over_tail (d:=8) (e:=6) X ⟨_,cx⟩ Set.univ
      (dimAtMost_of_affineDim_le _ (affineDim_univ 8).le) (fun _ _ ↦ Set.mem_univ _)
    intro h
    apply dimAtMost_subset _ (determinantNoncyclic_image_dimension (K.symm.toLinearMap.comp (LinearMap.mulRight k (V h)⁻¹)))
    intro a mem
    have invert : (V h).det≠0 := (heq a h) ▸ mem.1
    have dep := mem.2
    change ¬LinearIndependent k (![1,A (Fin.append a h)*H (Fin.append a h),_] : Fin 3 → Mat k 3) at dep
    rw [aeq,heq] at dep
    refine ⟨K a*V h,dep,?_⟩
    change K.symm (K a*V h*(V h)⁻¹)=a
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr invert),mul_one,K.symm_apply_apply]
  have image := project k X J cx
  refine ⟨J '' X,image.1,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (image.2 14 dim)⟩,?_⟩
  intro h B invert dep
  let a := K.symm B
  have ab : A (Fin.append a h)=B := (aeq a h).trans (K.apply_symm_apply B)
  refine ⟨Fin.append a h,?_,?_⟩
  · change (H (Fin.append a h)).det≠0 ∧ _
    simp only [ab,heq]
    exact ⟨invert,dep⟩
  · change Fin.append (last (Fin.append a h)) (L (A (Fin.append a h)))=_
    rw [ab,show last (Fin.append a h)=h from funext fun i ↦ Fin.append_right a h i]

end DimensionGrowth
