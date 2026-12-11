/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointProductHeight
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointOrbitEquation
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import all DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionCentre
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois

/-! Height in the original cubic of the complete exceptional endpoint
divisor, including the quadratic orbit over the fixed number field. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The projective height of the normalized ground equation is polynomial
in that of the fully effective cubic, uniformly in its geometric flag,
its splitting field and the choice of a common nonzero pivot. -/
theorem quadricEndpointOrbit_height (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C E : ℝ, 0<C ∧ 0<E ∧ ∀ {F : Poly K n}, F.IsHomogeneous 3 → F ≠ 0 → effective F = n →
      singularCodim F 3 → quadricSpan F →
      ∀ {A S H : Submodule (Alg K) (Vec (Alg K) n)}, normalFlag (geometric F) A S H 4 →
        finrank (Alg K) S + 3 = n → finrank (Alg K) A = 3 →
      ∀ J : Submodule (Alg K) (Vec (Alg K) n),
        (∀ a ∈ A, ∀ x ∈ J, eval x (polar (geometric F) a) = 0) →
        let T := Set.range (fun σ : Alg K ≃ₐ[K] Alg K ↦ geometricPlaneAction n σ J)
        T.ncard ≤ 2 → ∀ (D : Poly K n) (w : Fin T.ncard → Vec (Alg K) n)
        (e : Fin T.ncard ≃ T) (i : Fin n), (∀ b, w b i = 1) →
        (∀ b x, x ∈ (e b).val ↔ w b ⬝ᵥ x = 0) → geometric D = ∏ b, linForm (w b) →
        coeffHeight D ≤ C * coeffHeight F ^ E := by
  choose B f pos exp bound using fun j : Fin 3 ↦ EndpointFactorFrame.groundProduct_height K n j.val j.isLt.le
  have upper {g : Fin 3 → ℝ} (hg : ∀ j, 0 < g j) (j : Fin 3) : g j ≤ ∑ l,g l :=
    Finset.single_le_sum (s:=Finset.univ) (fun l _ ↦ (hg l).le) (Finset.mem_univ j)
  refine ⟨∑ j,B j,∑ j,f j,Finset.sum_pos (fun j _ ↦ pos j) Finset.univ_nonempty,
    Finset.sum_pos (fun j _ ↦ exp j) Finset.univ_nonempty,?_⟩
  intro F hom nz full cod quad A S H flag width three J factor T two D w e i pivot kernels product
  let d : Fin 3 := ⟨T.ncard,by omega⟩
  have size : finrank (Alg K) S = 7 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,dim⟩ := flag
    omega
  have hd : D.IsHomogeneous T.ncard := by
    apply IsHomogeneous.of_map (algebraMap K (Alg K)).injective
    change (geometric D).IsHomogeneous _
    rw [product]
    simpa using IsHomogeneous.prod Finset.univ (fun b ↦ linForm (w b)) (fun _ ↦ 1) (fun b _ ↦ linForm_hom _)
  have each (b : Fin T.ncard) : ∃ V U N : Submodule (Alg K) (Vec (Alg K) n),
      normalFlag (geometric F) V U N 4 ∧ finrank (Alg K) U = 7 ∧
        ∀ a ∈ V, ∀ x : Vec (Alg K) n, w b ⬝ᵥ x = 0 → eval x (polar (geometric F) a) = 0 := by
    obtain ⟨σ,rep⟩ := (e b).property
    refine ⟨_,_,_,normalFlag_conjugate σ F flag,(geometricPlaneAction_finrank σ S).trans size,?_⟩
    rintro _ ⟨a,ha,rfl⟩ x hx
    change geometricPlaneAction n σ J = (e b).val at rep
    have xmem : x ∈ geometricPlaneAction n σ J := by rw [rep];exact (kernels b x).mpr hx
    obtain ⟨v,hv,rfl⟩ := xmem
    exact (conjugatePolar_eval σ F a v).trans ((congrArg σ (factor a ha v hv)).trans σ.map_zero)
  have raw := bound d F D hom nz full cod quad (by omega) hd i w pivot product each
  exact raw.trans (mul_le_mul (upper pos d)
    (Real.rpow_le_rpow_of_exponent_le (Height.one_le_mulHeight _) (upper exp d))
    (Real.rpow_nonneg (Height.mulHeight_pos _).le _) ((pos d).le.trans (upper pos d)))

end DimensionGrowth
