/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPullbackCoefficientRoots

/-! Equality of Frobenius radii can be checked at a single closed point
above a specified point after changing the finite ground field. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Matrix Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

variable {k L : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]
    {X C : Scheme.{0}} [ConnectedSpace X] [ConnectedSpace C] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (c : C ⟶ Spec (.of L)) [LocallyOfFiniteType c] (g : C ⟶ X)
    (x : GeometricPoint X) (y : GeometricPoint C)
    (P : finiteEtaleFiberFunctor (y.map g) ≅ finiteEtaleFiberFunctor x)
local notation "φ" => (etaleFundamentalGroupMulEquiv P).toMonoidHom.comp (etaleFundamentalGroupMap g y).toMonoidHom

/-- For any real half-weight, purity of all coefficient roots at the
upstairs point is equivalent to purity of all roots at its image.
The map need not preserve residue degrees. -/
theorem coefficientRootRadius_pullback_iff {E : Type} [Field E] {r : ℕ}
    (σ : EtaleFundamentalGroup X x →* GL (Fin r) E) (θ : E →+* ℂ)
    (u : closedPoints C) (closed : g u.val ∈ closedPoints X) (w : ℝ) :
    (∀ z, (((σ.comp (φ)) (geometricFrobeniusFamily c y u)).val.charpoly.map θ).IsRoot z →
      ‖z‖ = ((Fintype.card L : ℝ)^w)^residueDegree c u.val) ↔
    (∀ z, ((σ (geometricFrobeniusFamily f x ⟨g u.val,closed⟩)).val.charpoly.map θ).IsRoot z →
      ‖z‖ = ((Fintype.card k : ℝ)^w)^residueDegree f (g u.val)) := by
  have := finite_residueField c u.val u.property
  have ne := residueFieldMapDegree_ne_zero g u
  have nn : (0:ℝ) ≤ Fintype.card k := Nat.cast_nonneg _
  have card : (Fintype.card L : ℝ) = (Fintype.card k : ℝ) ^ Module.finrank k L := by
    exact_mod_cast (Module.card_eq_pow_finrank (K:=k) (V:=L))
  have radius : ((Fintype.card L : ℝ)^w)^residueDegree c u.val =
      (((Fintype.card k : ℝ)^w)^residueDegree f (g u.val))^residueFieldMapDegree g u := by
    rw [card,← Real.rpow_natCast_mul nn,mul_comm _ w,Real.rpow_mul_natCast nn,← pow_mul,← pow_mul,
      residueDegree_pullback_mul f c g u closed]
  constructor
  · intro upstairs z hz
    apply (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (Real.rpow_nonneg nn _) _) ne).mp
    rw [← norm_pow,upstairs _ (coefficientRoot_pullback_pow f c g x y P σ θ u closed z hz),radius]
  · intro downstairs z hz
    rw [coefficientCharpoly_pullback_pow f c g x y P σ u closed,← Matrix.charpoly_mulVecLin,Matrix.mulVecLin_pow] at hz
    obtain ⟨z₀,root,rfl⟩ := exists_isRoot_charpoly_map_pow_eq θ _ ne hz
    rw [Matrix.charpoly_mulVecLin] at root
    rw [norm_pow,downstairs _ root,radius]

end DimensionGrowth
