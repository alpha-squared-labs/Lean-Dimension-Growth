/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexReductionMatrix
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.GoodReductionCertificate

/-! A bounded certificate in the original integral coefficients keeps
the rank of the matrix of equations for the section vertex. -/

public noncomputable section
open Matrix Module NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem matrix_reductionTests {R : Type} [CommRing R] {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) :
    ∃ T : Finset R, ∀ (k l : Type) [Field k] [Field l] (φ : R →+* k) (ψ : R →+* l),
      (∀ z∈T, φ z≠0 → ψ z≠0) → (M.map φ).rank ≤ (M.map ψ).rank := by
  let tests (r : Fin (n+1)) := Finset.univ.image (fun pq : (Fin r.val ↪ Fin m) × (Fin r.val ↪ Fin n) ↦
    (M.submatrix pq.1 pq.2).det)
  refine ⟨Finset.univ.biUnion tests,?_⟩
  intro k l _ _ φ ψ keep
  let r : Fin (n+1) := ⟨(M.map φ).rank,Nat.lt_succ_of_le (M.map φ).rank_le_width⟩
  obtain ⟨p,q,minor⟩ := (flagFrame_rank_iff_minor (M.map φ) r).mp le_rfl
  let A := M.submatrix p q
  have inside : A.det∈Finset.univ.biUnion tests := Finset.mem_biUnion.mpr
    ⟨r,Finset.mem_univ _,Finset.mem_image.mpr ⟨(p,q),Finset.mem_univ _,rfl⟩⟩
  apply (flagFrame_rank_iff_minor _ _).mpr
  refine ⟨p,q,?_⟩
  have nz : φ A.det≠0 := (φ.map_det A).trans_ne minor
  exact (ψ.map_det A).symm.trans_ne (keep _ inside nz)

/-- For every pivot of the original hyperplane the rank of its vertex
matrix cannot fall on reduction outside one norm-bounded certificate.
The coefficient width is measured before choosing the hyperplane pivot. -/
theorem sectionVertex_rankCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ e : ℕ, ∀ (F : Poly (𝓞 K) n) (a : Vec (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ d∈F.support, integralWidth (F.coeff d:K) T) → (∀ j, integralWidth (a j:K) T) →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ) ≤ T^e ∧
        ∀ (k : Type) [Field k] (φ : 𝓞 K →+* k), φ z≠0 → ∀ i,
          ((vertexReductionMatrix F a i).map (algebraMap (𝓞 K) K)).rank ≤
            ((vertexReductionMatrix F a i).map φ).rank := by
  let E := AffineTerms n 3
  let e := Fintype.equivFin E
  let p := Fintype.card E
  let P := affineFromCoefficients (fun j : E ↦ (X ((e j).castAdd n) : Poly ℤ (p+n)))
  let b (j : Fin n) : Poly ℤ (p+n) := X (j.natAdd p)
  choose S ranks using fun i : Fin n ↦ matrix_reductionTests (vertexReductionMatrix P b i)
  obtain ⟨d,certificate⟩ := tests_normProduct K (Finset.univ.biUnion S)
  refine ⟨d,?_⟩
  intro F a T big hom coeff norm
  let t := Fin.append (fun j : Fin p ↦ F.coeff (e.symm j).val) a
  let θ := (aeval t : Poly ℤ (p+n) →ₐ[ℤ] 𝓞 K).toRingHom
  have polynomial : MvPolynomial.map θ P=F := by
    rw [show P=_ from rfl,map_affineFromCoefficients]
    simpa [t,θ,Function.comp_def] using affineFromCoefficients_recover F hom.totalDegree_le
  have coord : θ ∘ b=a := by ext j; simp [θ,b,t]
  have model (i : Fin n) : (vertexReductionMatrix P b i).map θ=vertexReductionMatrix F a i := by
    rw [vertexReductionMatrix_map,polynomial,coord]
  have small (i : Fin (p+n)) : integralWidth (t i:K) T := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [t,Fin.append_left]
      by_cases h : (e.symm j).val∈F.support
      · exact coeff _ h
      rw [notMem_support_iff.mp h]
      change integralWidth (0:K) T
      exact ⟨isIntegral_zero,fun v ↦ by simp [finrank_pos.ne',(by linarith : 0 ≤ T)]⟩
    · simpa only [t,Fin.append_right] using norm j
  obtain ⟨z,nz,sz,keep⟩ := certificate T t big small
  refine ⟨z,nz,sz,?_⟩
  intro k _ φ retained i
  let ι := algebraMap (𝓞 K) K
  have same (s) (hs : s∈S i) (nonzero : (ι.comp θ) s≠0) : (φ.comp θ) s≠0 := by
    intro zero
    have eq := (keep (RingHom.ker φ) retained s (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hs⟩)).mp zero
    exact nonzero ((congrArg ι eq).trans ι.map_zero)
  have rank := ranks i K k (ι.comp θ) (φ.comp θ) same
  change (((vertexReductionMatrix P b i).map θ).map ι).rank ≤ (((vertexReductionMatrix P b i).map θ).map φ).rank at rank
  rwa [model] at rank

end DimensionGrowth
