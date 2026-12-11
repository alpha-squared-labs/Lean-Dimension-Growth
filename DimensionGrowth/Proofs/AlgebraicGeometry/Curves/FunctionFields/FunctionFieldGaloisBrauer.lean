/-
The simple-module coboundary argument is adapted from TauCeti 76161b5b,
Algebra/CrossedProduct/Injectivity, copyright (c) 2026 The Tau Ceti
contributors, under the Apache 2.0 license.
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldBrauer
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldCrossedProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The cohomological relative Brauer group of an arbitrary finite Galois
extension of a geometric function field. Splitting the actual crossed product
provides a simple module which is one dimensional over the splitting field. -/

@[expose] public noncomputable section

open groupCohomology
namespace DimensionGrowth.FunctionFieldTsen

open CrossedProduct in
private theorem coboundary_of_module {K L V : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [AddCommGroup V] [Module K V] (c : TwoCocycle K L)
    (ρ : CrossedProduct c →ₐ[K] Module.End K V)
    (hV : Module.finrank K V = Module.finrank K L) :
    IsMulCoboundary₂ (fun p ↦ c.toFun p.1 p.2) := by
  classical
  have hpos : 0 < Module.finrank K V := hV ▸ Module.finrank_pos
  have : FiniteDimensional K V := Module.finite_of_finrank_pos hpos
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  -- `ψ` is the action of `L ⊆ CrossedProduct c` on `V`, and `φ x = ι(x) · v` the orbit map of `v`
  let ψ : L →ₐ[K] Module.End K V := ρ.comp (inc c)
  let φ : L →ₗ[K] V := LinearMap.applyₗ v ∘ₗ ψ.toLinearMap
  have hφ (x : L) : φ x = ρ (inc c x) v := by simp [φ, ψ]
  -- the action of a product, and of `ι(x)` in the coordinate `φ`
  have hρ (a b : CrossedProduct c) (w : V) : ρ (a * b) w = ρ a (ρ b w) := by simp
  have hψφ (x y : L) : ρ (inc c x) (φ y) = φ (x * y) := by simp [hφ]
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun x hx ↦ by_contra fun hx0 ↦ hv ?_
    simpa [hx, hx0, hφ] using (hψφ x⁻¹ x).symm
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hV.symm).1 hinj
  -- `u_σ · v = ι(b₀(σ)) · v`, and `u_σ` acts `σ`-semilinearly
  choose b₀ hb₀ using fun σ : L ≃ₐ[K] L ↦ hsurj (ρ (basis c σ) v)
  have hu (σ : L ≃ₐ[K] L) (x : L) : ρ (basis c σ) (φ x) = φ (σ x * b₀ σ) := by
    rw [hφ x, ← hρ, basis_mul_inc, hρ, ← hb₀, hψφ]
  have hb₀ne (σ : L ≃ₐ[K] L) : b₀ σ ≠ 0 := by
    intro h0
    -- `u_{σ⁻¹} · u_σ · v = 0`, but `u_{σ⁻¹} · u_σ` is a unit of `L`
    have h : ρ (basis c σ⁻¹ * basis c σ) v = 0 := by
      rw [hρ, ← hb₀, h0, map_zero, map_zero]
    rw [basis_mul_basis, inv_mul_cancel, basis_one, ← map_mul, ← hφ, ← map_zero φ] at h
    exact mul_ne_zero (c.toFun σ⁻¹ σ).ne_zero (c.toFun 1 1).ne_zero (hinj h)
  let b : (L ≃ₐ[K] L) → Lˣ := fun σ ↦ Units.mk0 (b₀ σ) (hb₀ne σ)
  refine ⟨b, fun σ τ ↦ Units.ext ?_⟩
  -- expand `u_σ · u_τ · v = c(σ, τ) · u_{στ} · v` in the coordinate `φ`
  have key : c.toFun σ τ * b₀ (σ * τ) = σ (b₀ τ) * b₀ σ := by
    refine hinj ?_
    rw [← hψφ, hb₀, ← hρ, ← basis_mul_basis, hρ, ← hb₀, hu]
  simp only [Units.val_mul, Units.val_div_eq_div_val, AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0, b]
  change σ (b₀ τ) / b₀ (σ * τ) * b₀ σ = (c.toFun σ τ : L)
  rw [div_mul_eq_mul_div, ← key, mul_div_cancel_right₀ _ (hb₀ne _)]

/-- Every multiplicative unit-valued Galois two-cocycle over a finite
Galois extension of K is a coboundary. -/
theorem finiteGalois_coboundary (k K L : Type*) [Field k] [IsAlgClosed k] [Field K]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (f : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ)
    (hf : IsMulCocycle₂ f) : IsMulCoboundary₂ f := by
  let c : TwoCocycle K L := ⟨fun σ τ ↦ f (σ, τ), hf⟩
  let : Algebra.IsInvariant K L (L ≃ₐ[K] L) :=
    ⟨fun a ha ↦ (InfiniteGalois.mem_range_algebraMap_iff_fixed a).mpr ha⟩
  obtain ⟨n, hn, dim, ⟨e⟩⟩ := finiteExtension_matrix_algebra k K (CrossedProduct c)
  apply coboundary_of_module c ((Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).toAlgHom.comp e.toAlgHom)
  rw [Module.finrank_fin_fun]
  rw [CrossedProduct.finrank_eq_finrank_sq] at dim
  exact Nat.pow_left_injective two_ne_zero dim.symm

/-- The group H²(Gal(L/K),Lˣ) itself vanishes for every finite Galois extension. -/
theorem finiteGalois_units_H2 (k K L : Type) [Field k] [IsAlgClosed k] [Field K]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Subsingleton (groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) 2) := by
  apply subsingleton_of_forall_eq 0
  intro a
  induction a using H2_induction_on with
  | _ z =>
    apply (H2π_eq_zero_iff z).mpr
    exact (coboundariesOfIsMulCoboundary₂ (finiteGalois_coboundary k K L _
      (isMulCocycle₂_of_mem_cocycles₂ _ z.property))).property

end DimensionGrowth.FunctionFieldTsen
