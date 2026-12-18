/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.LinearDivisors
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeHeights
import Mathlib.Tactic

/-! Project to independent rows of an arbitrary embedding. All Plücker
coordinates after the projection are among the original minors. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {K : Type} [Field K] [NumberField K] {m n : ℕ}

omit [NumberField K] in
theorem selectEmbeddingRows (L : Vec K m →ₗ[K] Vec K n) (inj : Function.Injective L) :
    ∃ (p : Fin m → Fin n) (e : Vec K m ≃ₗ[K] Vec K m), ∀ x i, e x i = L x (p i) := by
  let M := LinearMap.toMatrix' L
  have eq : M.mulVecLin = L := LinearMap.mulVecLin_toMatrix' L
  have im : Function.Injective M.mulVecLin := eq.symm ▸ inj
  obtain ⟨p,hp⟩ := exists_row_minor M (Matrix.mulVec_injective_iff.mp im)
  let T := M.submatrix p id
  let e := T.toLinearEquiv' (T.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hp))
  refine ⟨p,e,fun x i ↦ ?_⟩
  exact congrFun (DFunLike.congr_fun eq x) (p i)

theorem compareEmbeddedHeights (L : Vec K m →ₗ[K] Vec K n) (inj : Function.Injective L) :
    ∃ e : Vec K m ≃ₗ[K] Vec K m, ∀ U : Submodule K (Vec K m),
      planeHeight (U.map e.toLinearMap) ≤ planeHeight (U.map L) := by
  obtain ⟨p,e,eq⟩ := selectEmbeddingRows L inj
  refine ⟨e,fun U ↦ ?_⟩
  let b := finBasis K U
  let r := finrank K U
  let u := b.map (Submodule.equivMapOfInjective e.toLinearMap e.injective U)
  let w := b.map (Submodule.equivMapOfInjective L inj U)
  rw [planeHeight_eq_minors _ u,planeHeight_eq_minors _ w]
  let y (c : Fin r → Fin n) := (Matrix.of fun i j ↦ (w i : Vec K n) (c j)).det
  let f (c : Fin r → Fin m) := p ∘ c
  have equal : (fun c : Fin r → Fin m ↦ (Matrix.of fun i j ↦ (u i : Vec K m) (c j)).det)
      = y ∘ f := by
    funext c
    apply congrArg Matrix.det
    ext i j
    change e (b i : Vec K m) (c j) = L (b i : Vec K m) (p (c j))
    exact eq _ _
  rw [equal]
  exact Height.mulHeight_comp_le f y

theorem embeddedDivisorCount (K : Type) [Field K] [NumberField K] (d δ : ℕ) (hd : 2 ≤ δ) :
    ∃ H > (0:ℝ), ∀ (n : ℕ) (L : Vec K (d+3) →ₗ[K] Vec K n), Function.Injective L →
      ∀ F : Poly K (d+3), geoForm δ F → ∀ R ≥ (1:ℝ),
      CardBound {U ∈ linearDivisors F | planeHeight (U.map L) ≤ R} (H*R^(2/(δ:ℝ))) := by
  obtain ⟨H,hH,count⟩ := Result.sharpLinearDivisors K d δ hd
  refine ⟨H,hH,?_⟩
  intro n L inj F geo R hr
  obtain ⟨e,h⟩ := compareEmbeddedHeights L inj
  let G := linearPullback e.symm.toLinearMap F
  have values (x) : eval x F = eval (e x) G := by
    dsimp only [G]
    rw [eval_linearPullback,LinearEquiv.coe_toLinearMap,e.symm_apply_apply]
  have good : geoForm δ G := surjectiveQuotient_geoForm e.toLinearMap e.surjective geo values
  let A := {U ∈ linearDivisors F | planeHeight (U.map L) ≤ R}
  let f (U : Submodule K (Vec K (d+3))) := U.map e.toLinearMap
  have fi : Function.Injective f := Submodule.map_injective_of_injective e.injective
  have sub : f '' A ⊆ {U ∈ linearDivisors G | planeHeight U ≤ R} := by
    rintro _ ⟨U,⟨⟨dim,van⟩,small⟩,rfl⟩
    refine ⟨⟨(Submodule.equivMapOfInjective e.toLinearMap e.injective U).finrank_eq.symm.trans dim,
      ?_⟩,(h U).trans small⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (values x).symm.trans (van _ hx)
  have estimate := (count G good R hr).subset sub
  refine ⟨Set.Finite.of_finite_image estimate.1 fi.injOn,?_⟩
  simpa only [Set.ncard_image_of_injective _ fi] using estimate.2

end DimensionGrowth
