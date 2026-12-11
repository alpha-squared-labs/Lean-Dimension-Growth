/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.SmoothReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockHessianGeometry
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilPlanes

/-! Select quantitative smooth reduction for the original integral cubic
model. In residue characteristic larger than three, smoothness retains
the full effective rank, with no second choice of coordinates. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Specializing the same universal coefficient tuple gives the original
polynomial in every coefficient ring. -/
theorem smoothCubic_originalFamily {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) (deg : F.totalDegree≤3) :
    let t := fun i : Fin (FlagParameters n) ↦ F.coeff ((Fintype.equivFin (flagCubicExponents n)).symm i).val
    map (aeval t : Poly ℤ (FlagParameters n) →ₐ[ℤ] R).toRingHom (flagCubicModel (n:=n) X)=F := by
  intro t
  let D := flagCubicExponents n
  have covered : F.support⊆D := by
    intro d hd
    simpa only [D,flagCubicExponents,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Finsupp.degree_eq_sum,
      Finsupp.sum_fintype d (fun _ a ↦ a) (fun _ ↦ rfl)] using (le_totalDegree hd).trans deg
  simp only [flagCubicModel,map_sum,map_monomial,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X,t,Equiv.symm_apply_apply]
  rw [show (∑ i : D,monomial i.val (F.coeff i.val))=∑ i∈D,monomial i (F.coeff i) from
    Finset.sum_coe_sort D (fun i ↦ monomial i (F.coeff i))]
  exact ((F.as_sum).trans (Finset.sum_subset covered fun i _ out ↦ by simp [notMem_support_iff.mp out])).symm

theorem smoothCubic_integralGoodPrime (good : Claim.goodReduction) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (A η : ℝ) (hA : 1≤A) (hη : 0<η) :
    ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ X ≥ B^η, ∀ (F : Poly (𝓞 K) n), F.totalDegree≤3 →
      (∀ d,integralWidth (F.coeff d:K) (B^A)) →
      singularCone (geometric (map (algebraMap (𝓞 K) K) F))⊆{0} →
      ∃ q : PrimeSpectrum (𝓞 K), q.asIdeal∈primeDyad K X ∧ q.asIdeal.absNorm.Prime ∧
        ∀ (l : Type) [Field l] [IsAlgClosed l] (ρ : 𝓞 K →+* l), RingHom.ker ρ=q.asIdeal →
          singularCone (map ρ F)⊆{0} := by
  obtain ⟨B₀,primes⟩ := smoothFamily_goodPrime good K (flagCubicModel (n:=n) X) A η hA hη
  refine ⟨B₀,?_⟩
  intro B hB X hX F deg width smooth
  let t := fun i : Fin (FlagParameters n) ↦ F.coeff ((Fintype.equivFin (flagCubicExponents n)).symm i).val
  have keep := primes B hB X hX t (fun i ↦ width _)
  have eq : map (aeval t : _ →ₐ[ℤ] (𝓞 K)).toRingHom (flagCubicModel (n:=n) MvPolynomial.X)=F :=
    smoothCubic_originalFamily F deg
  change (singularCone (geometric (map (algebraMap (𝓞 K) K) _))⊆{0} → _) at keep
  rw [eq] at keep
  exact keep smooth

theorem smoothCubic_fullEffective {k : Type} [Field k] {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    (two : (2:k)≠0) (three : (3:k)≠0) (smooth : singularCone (geometric F)⊆{0}) : effective F=n := by
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have ker : D.ker=⊥ := eq_bot_iff.mpr (by
    intro h hh
    have zero : hessian F h=0 := by
      rw [←cubicHessianMap_apply hom]
      change quadricHessian k n (D h)=0
      rw [show D h=0 from hh,map_zero]
    have sing : h∈singularCone F := (cubicHessian_diagonal_iff hom two three h).mp (by rw [zero,Matrix.zero_mulVec])
    exact singularCone_baseField smooth sing)
  have ranks : effective F+finrank k D.ker=n := (vertex_kernel_rank F).2
  have dim : finrank k D.ker=0 := Submodule.finrank_eq_zero.mpr ker
  omega

theorem smoothCubic_nonzero {k : Type} [Field k] {n : ℕ} [Nonempty (Fin n)] {F : Poly k n}
    (smooth : singularCone (geometric F)⊆{0}) : F≠0 := by
  rintro rfl
  let i : Fin n := Classical.choice inferInstance
  let x : Vec (Alg k) n := Pi.single i 1
  have van : x=0 := smooth (show x∈singularCone (geometric (0:Poly k n)) by simp [geometric,singularCone])
  exact one_ne_zero (by simpa only [x,Pi.single_eq_same,Pi.zero_apply] using congrFun van i)

theorem freezeEmptyBlock {k : Type} [Field k] {n : ℕ} (F : Poly k n) :
    freezeTrailing (m:=n) (0:Vec k 0) F=F := by
  induction F using MvPolynomial.induction_on with
  | C => simp [freezeTrailing]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,hf]
    congr 1
    change eval₂ C (Fin.append X (fun _ : Fin 0 ↦ C (0:k))) (X i)=X i
    rw [eval₂_X]
    exact Fin.append_left X (fun _ : Fin 0 ↦ C (0:k)) i

end DimensionGrowth
